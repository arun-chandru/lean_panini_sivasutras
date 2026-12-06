"""Reproduce the preregistered empirical diagram checks with Python's standard library."""
import argparse
import ast
import bz2
import hashlib
import itertools
import json
import re
import struct
import urllib.request
from functools import lru_cache
from html.parser import HTMLParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INPUT = ROOT / "sources" / "doctoral-diagram-inputs.json"
SPEC = ROOT / "DoctoralDiagramDataSpec.lean"
OUT = ROOT / "verification" / "doctoral-diagram-replay.json"

def sha(data):
    return hashlib.sha256(data).hexdigest()

class Tables(HTMLParser):
    def __init__(self):
        super().__init__()
        self.tables, self.table, self.row, self.cell = [], None, None, None
    def handle_starttag(self, tag, attrs):
        if tag == "table":
            self.table = []
        elif self.table is not None and tag == "tr":
            self.row = []
        elif self.row is not None and tag in ("td","th"):
            self.cell = []
    def handle_data(self, text):
        if self.cell is not None:
            self.cell.append(text)
    def handle_endtag(self, tag):
        if tag in ("td","th") and self.cell is not None:
            self.row.append("".join(self.cell).strip())
            self.cell = None
        elif tag == "tr" and self.row is not None:
            self.table.append(self.row)
            self.row = None
        elif tag == "table" and self.table is not None:
            self.tables.append(self.table)
            self.table = None

def fetch(data):
    base = f"https://raw.githubusercontent.com/cran/fcaR/{data['revision']}/"
    files = {}
    for path, checksum in data["sha256"].items():
        with urllib.request.urlopen(base+path,timeout=45) as response:
            blob = response.read()
        if sha(blob) != checksum:
            raise ValueError("Source digest drift: "+path)
        files[path] = blob
    planet,water=data["planets"],data["water"]
    # The pinned matrix is a bzip2-compressed XDR2 REALSXP of 63 doubles in
    # column-major R order. Check the dimension and both ordered name vectors.
    payload = bz2.decompress(files["data/planets.rda"])
    marker = b"planets"+struct.pack(">II",0x20e,63)
    assert payload.startswith(b"RDX2\nX\n") and payload.count(marker)==1
    offset = payload.index(marker)+len(marker)
    doubles = struct.unpack_from(">63d",payload,offset)
    assert all(value in (0.0,1.0) for value in doubles)
    assert [ "".join(str(int(doubles[j*9+i])) for j in range(7)) for i in range(9)] == planet["bits"]
    trailer = payload[offset+63*8:]
    assert b"dim"+struct.pack(">IIII",13,2,9,7) in trailer
    def name_vector(names):
        return struct.pack(">II",16,len(names))+b"".join(struct.pack(">II",0x40009,len(n.encode()))+n.encode() for n in names)
    assert name_vector(planet["labels"])+name_vector(planet["columns"]) in trailer
    parser = Tables()
    parser.feed(files["inst/doc/concept_lattice.html"].decode())
    expected = [[""]+planet["columns"]]+[[label,*row] for label,row in zip(planet["labels"],planet["bits"])]
    assert expected in parser.tables, "Rendered R tutorial differs"
    lines = files["inst/contexts/lives_in_water.cxt"].decode().splitlines()
    assert lines[:5]==["B","","8","9",""]
    assert lines[5:13]==water["labels"] and lines[13:22]==water["columns"]
    assert [r.replace("X","1").replace(".","0") for r in lines[22:]]==water["bits"]
    return True

def read_lean(name, dataset):
    text = SPEC.read_text(encoding="utf-8")
    raw = re.search(r"def "+name+r"Extents : List \(List Nat\) := (\[[^\n]+\])",text).group(1)
    sets = ast.literal_eval(raw)
    for s in sets:
        assert s == sorted(set(s)) and all(0<=x<len(dataset["labels"]) for x in s)
    reconstructed=["".join("1" if i in s else "0" for s in sets) for i in range(len(dataset["labels"]))]
    assert reconstructed==dataset["bits"]
    trial=reconstructed.copy()
    trial[0]=str(1-int(trial[0][0]))+trial[0][1:]
    assert trial!=dataset["bits"]
    return [sum(1<<i for i in s) for s in sets]

def valid(word, masks):
    actual=set()
    for lo in range(len(word)):
        mask=0
        for j in range(lo,len(word)):
            mask |= 1<<word[j]
            actual.add(mask)
    return all(m in actual for m in masks)

def witness(masks, budget):
    # For an unfinished row the live mask records its current contiguous
    # suffix. Completing it freezes that row. No future word can add a
    # missing member that is absent from both the suffix and unused letters.
    @lru_cache(maxsize=None)
    def walk(remaining,state):
        possible=sum(1<<i for i,n in enumerate(remaining) if n)
        if any(want & ~(possible | run) for want,run in zip(masks,state)):
            return None
        if not possible:
            return () if tuple(masks)==state else None
        for i,n in enumerate(remaining):
            if not n: continue
            bit=1<<i
            suffix=tuple(want if run==want else (run|bit if want&bit else 0)
                         for want,run in zip(masks,state))
            count=list(remaining);count[i]-=1
            tail=walk(tuple(count),suffix)
            if tail is not None: return (i,)+tail
        return None
    result=walk(tuple(budget),(0,)*len(masks))
    walk.cache_clear()
    if result is not None:
        assert valid(result,masks)
    return result

def replay(name,dataset,masks):
    labels=dataset["labels"]; n=len(labels)
    unique_words=sum(valid(w,masks) for w in itertools.permutations(range(n)))
    result=[]
    examined=[]
    for extra in range(3):
        checked=0
        for copies in itertools.combinations_with_replacement(range(n),extra):
            checked+=1
            counts=[1+copies.count(i) for i in range(n)]
            w=witness(masks,counts)
            if w is not None:
                result.append({"repeated":[labels[x] for x in copies],"witness":[labels[x] for x in w]})
        examined.append(checked)
        if result: break
    assert bool(unique_words)==(len(examined)==1)
    if name=="planets":
        assert len(examined)==1
    else:
        assert [r["repeated"] for r in result]==[["frog","dog"],["water weeds","reed"]]
    return {"distinct_signatures":len(set(dataset["bits"])),
            "cells":len(labels)*len(masks),"complete_one_copy_words":unique_words,
            "minimum_positions":n+len(examined)-1,"budget_vectors_tested_by_extra_count":examined,
            "all_attaining_repeat_multisets_with_one_witness_each":result}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--fetch",action="store_true",help="also verify pinned CRAN mirror objects and rendered table")
    ap.add_argument("--write",action="store_true",help="save the deterministic receipt")
    args=ap.parse_args()
    data=json.loads(INPUT.read_text(encoding="utf-8"))
    if args.fetch: fetch(data)
    answer={"revision":data["revision"],"source_files":data["sha256"],"input_sha256":sha(INPUT.read_bytes()),
            "lean_table_sha256":sha(SPEC.read_bytes()),"script_sha256":sha(Path(__file__).read_bytes()),
            "registration_sha256":sha((ROOT/"sources/doctoral-diagram-registration.md").read_bytes()),
            "contexts":{name:replay(name,data[name],read_lean(name[:-1] if name=="planets" else name,data[name])) for name in ("planets","water")}}
    result=json.dumps(answer,ensure_ascii=False,indent=2)+"\n"
    if args.write: OUT.write_bytes(result.encode())
    elif result.encode()!=OUT.read_bytes(): raise ValueError("Saved receipt differs")
    print(json.dumps({n:{k:v for k,v in c.items() if k in ("minimum_positions","distinct_signatures","complete_one_copy_words")} for n,c in answer["contexts"].items()}))
    if args.fetch: print("Three pinned public files passed byte and table checks")

if __name__=="__main__":
    main()
