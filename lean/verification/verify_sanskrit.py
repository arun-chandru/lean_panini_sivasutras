"""Verify the printed Sanskrit register, its bidirectional links and the public source readings.

From the release root run python verification/verify_sanskrit.py.
Supply --tex FILE for the standalone editable edition, --source-dir DIR for pinned copies, or --fetch DIR to download them.
Use --check-verses for an additional live check of the four named GRETIL verse surfaces.
"""
import argparse
import hashlib
import html
import json
import re
import unicodedata
import urllib.request
from pathlib import Path

def require(ok, message):
    if not ok:
        raise ValueError(message)

def clean(value):
    return html.unescape(re.sub(r"<[^>]+>", "", value)).strip()

def norm_surface(value):
    return " ".join(unicodedata.normalize("NFC", value).replace("’", "'").split())

def sha(data):
    return hashlib.sha256(data).hexdigest()

def fetch(url):
    with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent":"Sanskrit evidence verifier/1"}), timeout=60) as response:
        return response.read()

def check():
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument("--source-dir", type=Path)
    group.add_argument("--fetch", type=Path, metavar="DIR")
    parser.add_argument("--check-verses",action="store_true")
    parser.add_argument("--tex",type=Path,help="standalone TeX edition; required when the modular book directory is absent")
    args=parser.parse_args()
    here=Path(__file__).resolve().parent
    evidence=json.loads((here/"sanskrit_evidence.json").read_text("utf8"))
    book=here.parent/"book"
    if args.tex:
        whole=args.tex.read_text("utf-8-sig")
        def unit(name):
            begin="% BEGIN "+name+"\n"
            end="% END "+name+"\n"
            require(whole.count(begin)==1 and whole.count(end)==1,"missing or duplicate source marker: "+name)
            return whole.split(begin,1)[1].split(end,1)[0]
        register=unit("appendices/rule_register.tex")
        concordance=unit("appendices/concordance.tex")
        verses=unit("appendices/evidence.tex")
        citation_units=[whole.split("% BEGIN references/bibliography.tex",1)[0]]
    else:
        require(book.is_dir(),"Pass --tex FILE with your standalone thesis TeX file.")
        register=(book/"appendices/rule_register.tex").read_text("utf8")
        concordance=(book/"appendices/concordance.tex").read_text("utf8")
        verses=(book/"appendices/evidence.tex").read_text("utf8")
        citation_units=[tex.read_text("utf8") for tex in [book/"Sound_Rule_and_Proof.tex",*book.glob("chapters/*.tex"),*book.glob("appendices/*.tex")]]
    pattern=r'\\hypertarget\{rule-([\d.]+)\}\{\\textbf\{A\.[\d.]+\}\}\\quad \\dev\{([^}]+)\}\\par\\nopagebreak\n\\noindent\\emph\{([^}]+)\}'
    entries=re.findall(pattern,register)
    records=evidence["rules"]
    require(entries==[(r["id"],r["devanagari"],r["iast_printed"]) for r in records],"printed Sanskrit or Roman transcription changed")
    ids={r["id"] for r in records}
    require(len(entries)==len(ids)==evidence["count"]["registered_rules"],"duplicate or missing rule")
    citations=set()
    for text in citation_units:
        citations.update(re.findall(r"(?<![\d])([1-8]\.[1-4]\.\d{1,3})(?!\d)",text))
    require(not citations-ids, "unregistered rule numbers: "+str(sorted(citations-ids)))
    link_pairs=re.findall(r'\\hypertarget\{reading-(\d+)\}.*?\\hfill\\hyperlink\{rule-([\d.]+)\}',concordance)
    expected=sorted([(i,r["id"]) for r in records for i in r["concordance_rows"]])
    require([(int(i),r) for i,r in link_pairs]==expected, "concordance to register links")
    require([i for i,_ in expected]==list(range(1,42)),"concordance reading coverage")
    for chunk,r in zip(register.split(r"\hypertarget{rule-")[1:],records):
        require(list(map(int,re.findall(r"\\hyperlink\{reading-(\d+)\}",chunk)))==r["concordance_rows"],"return links "+r["id"])
        require(sha(r["devanagari"].encode())==r["base_utf8_sha256"],"line digest "+r["id"])
    for sample in evidence["gita_verses"]:
        for field in ["verse_surface","segmentation"]:
            require(sample[field] in verses, "printed verse evidence "+sample["verse"])
    print(f"Book: {len(entries)} Devanagari/IAST entries; 41 links in both directions; four located Gita readings.")
    source_dir=args.source_dir or args.fetch
    if source_dir:
        if args.fetch:
            source_dir.mkdir(exist_ok=True,parents=True)
        for name,meta in evidence["public_sources"].items():
            path=source_dir/name
            if args.fetch and not path.is_file():
                data=fetch(meta["url"])
                require(sha(data)==meta["sha256"],"download differs from edition pin: "+name)
                path.write_bytes(data)
            require(sha(path.read_bytes())==meta["sha256"],"source digest "+name)
        edition=json.loads((source_dir/"mulasrotah.json").read_text("utf8"))["sutraDetails"]
        by_id={x["id"]:x["सूत्रम्"] for x in edition}
        osmania=(source_dir/"kasika.htm").read_text("utf-8-sig").splitlines()
        extracted=(source_dir/"sutras-gretil.htm").read_text("utf-8-sig").splitlines()
        for r in records:
            rid=r["id"]
            require(r["devanagari"]==by_id[rid],"primary text "+rid)
            raw=osmania[r["osmania_gretil_line"]-1]
            hit=re.search(r"<b>(.*?)</b>",raw)
            part=clean(hit[1] if hit else raw.split("(*"+rid.replace(".",",",1)+")")[0])
            require(part==r["osmania_line_excerpt"],"GRETIL comparison "+rid)
            index=r["osmania_extracted_sutrapatha_line"]
            key="PS_"+rid.replace(".",",",1)+" ||"
            if index:
                require(key in extracted[index-1],"extracted sūtrapāṭha "+rid)
            else:
                require(not any(key in line for line in extracted),"unexpected numbered extraction "+rid)
        print(f"Public source pins: {len(evidence['public_sources'])}; every printed rule matches the base and every Osmania locator was reproduced.")
    if args.check_verses:
        for sample in evidence["gita_verses"]:
            source=fetch(sample["url"]).decode("utf-8-sig")
            require(norm_surface(sample["verse_surface"]) in norm_surface(clean(source)),"verse surface "+sample["verse"])
        print("Four verse surfaces present on the cited GRETIL pages; see the record for judgements and verse numbers.")

if __name__=="__main__":
    check()
