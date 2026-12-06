"""Independently replay complete named terminal schedules from the two dataset transcriptions."""
import argparse
import csv
import hashlib
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "sources"
RECEIPT = ROOT / "verification" / "doctoral-marker-crosscheck.json"
INPUTS = ["sanskrit_sources.json", "sanskrit_concordance.csv", "printed-labels.tsv",
          "printed-memberships.json", "sound-columns.tsv"]
DROP = {"jhaL", "shaL", "raL", "vaL"}


def load_table(filename, separator):
    with (SRC / filename).open(encoding="utf-8-sig", newline="") as stream:
        return list(csv.DictReader(stream, delimiter=separator))


def specify(label, sutra):
    raw = label.rstrip("₁₂")
    initial, glyph = raw[:-1], raw[-1]
    if initial[-1] == "a" and initial != "a":
        initial = initial[:-1]  # inherent vowel of a consonant name
    later = glyph == "Ṇ" and (initial in ("i", "y") or
                              (initial == "a" and sutra == "1.1.69"))
    return initial, glyph, later


def flatten(lines):
    assert all(line["sounds"] for line in lines) and len(lines) == 14
    word, markers = [], []
    for line in lines:
        word.extend(x[:-1] if line["line"]>=5 and x.endswith("a") else x for x in line["sounds"])
        markers.append((line["marker"], len(word)))
    assert [i for i, (x, _) in enumerate(markers) if x == "Ṇ"] == [0, 5]
    assert len({x for x,_ in markers}) == 13
    return word, markers


def decode(word, markers, address):
    initial, glyph, later = address
    positions = [end for name, end in markers if name == glyph]
    end = positions[1 if later else 0]
    start = word.index(initial)
    assert start < end
    return set(word[start:end]), [start+1, end]


def differences(rows, expected):
    ds = []
    for key, got in rows.items():
        for sound in sorted(expected[key] ^ got):
            ds.append({"key":key, "sound":sound, "expected":sound in expected[key],
                       "decoded":sound in got})
    return ds


def all_rows(word, markers, addresses):
    results = {k:decode(word, markers, a) for k,a in addresses.items()}
    return {k:v[0] for k,v in results.items()}, {k:v[1] for k,v in results.items()}


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()


def assess():
    assert __debug__
    src = json.loads((SRC/INPUTS[0]).read_text("utf-8"))
    cards = load_table(INPUTS[1],",")
    labels = load_table(INPUTS[2],"\t")
    pdata = json.loads((SRC/INPUTS[3]).read_text("utf-8"))
    sound_order = [r["iast"] for r in load_table(INPUTS[4],"\t")]
    universe = set(sound_order)
    assert len(cards)==len(labels)==len(pdata)==41 and len(universe)==42
    targets={"source":{}, "figure":{}}
    names={"source":{}, "figure":{}}
    for card,label,figure in zip(cards,labels,pdata, strict=True):
        k=figure["key"]
        assert int(card["row_id"])==int(label["row"])==figure["row"]
        assert label["roman"]==figure["label"] and label["devanagari"]==figure["devanagari"]
        targets["source"][k]=set(card["members"].split())
        targets["figure"][k]=set(figure["sounds"])
        assert targets["source"][k] <= universe and targets["figure"][k] <= universe
        names["source"][k]=specify(card["spelling"],card["sutra"])
        names["figure"][k]=specify(label["roman"],card["sutra"])
        assert names["source"][k][:2] == (card["initial"],card["marker"])
    word,ends = flatten(src["table"])
    original_rows, original_spans=all_rows(word,ends,names["source"])
    assert original_rows == targets["source"] and set(word)==universe and word.count("h")==2
    assert all(original_spans[pdata[int(c["row_id"])-1]["key"]]==[int(c["begin"]),int(c["end"])] for c in cards)
    figure_hist, _=all_rows(word,ends,names["figure"])
    histdiff=differences(figure_hist,targets["figure"])
    assert histdiff==[{"key":"row18","sound":"ṅ","expected":True,"decoded":False}]
    table={}
    choices={}
    eligible=targets["source"]["haL"]-{"h"}
    assert len(eligible)==32
    for profile in ("source","figure"):
        prefix=word[:-1]
        if profile=="figure":
            a,b=prefix.index("ṅ"),prefix.index("ṇ")
            assert b==a+1
            prefix[a],prefix[b]=prefix[b],prefix[a]
        candidate=prefix+["s"]
        assert len(candidate)==43 and set(candidate)==universe and candidate.count("h")==1
        rows,spans=all_rows(candidate,ends,names[profile])
        delta=differences(rows,targets[profile])
        assert all(d["expected"] and not d["decoded"] and d["sound"]=="h" for d in delta)
        assert {d["key"] for d in delta}==DROP and len(delta)==4
        table[profile]={"word":candidate, "changed_cells":delta,"all_41_spans_1_based_inclusive":spans}
        survived=[]
        for final in sound_order:
            w=prefix+[final]
            actual,_=all_rows(w,ends,names[profile])
            lost={k for k in actual if actual[k]!=targets[profile][k]}
            if w.count("h")==1 and lost<=DROP:
                survived.append(final)
        assert set(survived)==eligible and len(survived)==32
        choices[profile]=survived
    mixed=differences(all_rows(table["source"]["word"],ends,names["source"])[0],targets["figure"])
    assert {row["key"] for row in mixed}==DROP|{"row28"} and len(mixed)==9
    # Replay the geometry's finite omission screen independently of any kernel procedure.
    left=("aT","aNSecond","aM","iN"); right=("jhaL","shaL")
    edges=[{a,b} for a,b in itertools.product(left,right)]
    edges += [{"aT","raL","haSh"},{"iN","vaL","haSh"},{"raL","haL"}]
    for profile in targets:
        t=targets[profile]; ini=names[profile]
        for a,b in itertools.product(left,right):
            assert "h" in t[a]&t[b] and ini[a][0] not in t[b] and ini[b][0] not in t[a]
        for a,b in (("aT","raL"),("iN","vaL")):
            assert "h" in t[a]&t[b] and ini[a][0] not in t[b] and "s" in t[b]-t[a]-t["haSh"]
            assert "y" in t["haSh"]-t[b] and ini["haSh"][0]=="h"
        assert "h" in t["raL"] and "y" in t["haL"]-t["raL"]
        assert ini["raL"][1]==ini["haL"][1]=="L"
    hitting=set.union(*edges)
    mincost=next(n for n in range(len(hitting)+1)
                 if any(all(set(sub)&edge for edge in edges) for sub in itertools.combinations(hitting,n)))
    assert mincost==4 and all(DROP&e for e in edges)
    return {"source_input_sha256":{n:sha(SRC/n) for n in INPUTS},
            "columns":len(universe),"rows":len(cards),"cells_per_matrix":len(cards)*len(universe),
            "end_boundaries_1_based_inclusive":ends,"historical_source_disagreements":[],
            "historical_figure_disagreements":histdiff,"witnesses":table,
            "minimum_size_of_hitting_set_for_necessary_obstructions":mincost,
            "mixed_witness_changed_cells":mixed,"feasible_final_choices_by_profile":choices}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    parser.add_argument("--source-dir",type=Path,help="Optional directory containing the pinned Sanskrit witnesses and petersen_dissertation.pdf")
    args=parser.parse_args()
    if args.source_dir:
        manifest=json.loads((SRC/"sanskrit_sources.json").read_text("utf-8"))
        for item in manifest["sources"]:
            assert sha(args.source_dir/item["file"])==item["sha256"],item["file"]
        assert sha(args.source_dir/"petersen_dissertation.pdf")=="32106c3d075620147854e3b3a184cea98e93bf544ae9a699e985758a4d3f2cbd"
    expected=(json.dumps(assess(),indent=2,ensure_ascii=False)+"\n").encode("utf-8")
    if args.write:
        RECEIPT.write_bytes(expected)
    else:
        assert RECEIPT.read_bytes()==expected
    print("PASS: complete marker schedules, source/figure witnesses, mixed control, 84 terminal variants.")

if __name__=="__main__":
    main()
