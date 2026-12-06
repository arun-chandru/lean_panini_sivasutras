"""Offline verification of the Sanskrit concordance, source locators and stock matrix.

Pass --fetch to retrieve missing, digest-checked source bytes into the provided source directory.
Dependencies: Python >= 3.9 and pdfplumber; source text is never included in output.
"""
import argparse
import csv
import hashlib
import html
import json
import re
import unicodedata
import urllib.request
from pathlib import Path

import pdfplumber

BASE = Path(__file__).resolve().parent
PROJECT = BASE.parent


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def clean(line):
    return unicodedata.normalize("NFC", html.unescape(re.sub(r"<[^>]+>", "", line))).strip()


def load_source_files(manifest, source_dir, fetch):
    paths = {}
    for item in manifest["sources"]:
        path = source_dir / item["file"]
        if not path.is_file() and fetch:
            source_dir.mkdir(parents=True, exist_ok=True)
            request = urllib.request.Request(item["url"], headers={"User-Agent": "Sanskrit source concordance/1"})
            with urllib.request.urlopen(request, timeout=60) as response:
                data = response.read()
            require(digest(data) == item["sha256"], "Download differs from pin: " + path.name)
            path.write_bytes(data)
        require(path.is_file(), "Missing pinned source input: " + str(path))
        require(digest(path.read_bytes()) == item["sha256"], "Source changed: " + path.name)
        paths[path.name] = path
    return paths


def selected_text(lines, selector):
    chosen = []
    for loc in selector.split(";"):
        start, stop = map(int, loc.split("-"))
        require(1 <= start <= stop <= len(lines), "Bad source span " + loc)
        chosen.extend(lines[start-1:stop])
    return "\n".join(chosen)


def sound_rows(manifest, pdf):
    """Extract published line numbers, sounds and first uppercase marker from Table A."""
    detected = []
    with pdfplumber.open(pdf) as doc:
        for text in doc.pages[3].extract_text().splitlines():
            found = re.match(r"^(\d+)\.\s+(.*)$", text.strip())
            if not found:
                continue
            bits = found[2].split()
            end = next(i for i, bit in enumerate(bits) if bit.isupper())
            detected.append({"line":int(found[1]),"sounds":bits[:end],"marker":bits[end]})
    require(detected == manifest["table"], "Haag Table A differs from declared transcription")
    by_segment, occurrences, ends = [], [], []
    for no, row in enumerate(detected, 1):
        require(row["line"] == no, "Unordered table row")
        decoded = [x[:-1] if no >= 5 and x.endswith("a") else x for x in row["sounds"]]
        by_segment.append(decoded)
        occurrences.extend(decoded)
        ends.append(len(occurrences))
    return by_segment, occurrences, ends


def numeric_id(sutra):
    return sutra.replace(".", ",", 1)


def check(root, fetch=False):
    manifest = json.loads((BASE / "sanskrit_sources.json").read_text("utf8"))
    source_dir = root
    paths = load_source_files(manifest, source_dir, fetch)
    _, seq, ends = sound_rows(manifest, paths["haag.pdf"])
    types = list(dict.fromkeys(seq))
    require(len(seq) == 43 and len(types) == 42 and [i+1 for i,x in enumerate(seq) if x=="h"]==[10,43], "Historical sound stock")
    lines = {file:[clean(line) for line in paths[file].read_text("utf-8-sig").splitlines()]
             for file in ["kasika.htm","sutras-gretil.htm","mahabhasya.htm"]}
    mu = {r["id"]:r["सूत्रम्"] for r in json.loads(paths["mulasrotah.json"].read_text("utf8"))["sutraDetails"]}
    with (BASE / "sanskrit_concordance.csv").open(encoding="utf8",newline="") as stream:
        rows = list(csv.DictReader(stream))
    require([int(r["row_id"]) for r in rows] == list(range(1,42)), "Expected 41 ordered rows")
    require(len({r["key"] for r in rows}) == 41, "Duplicate reading ID")
    counts = [0]*14
    hrows, ones = [], 0
    for r in rows:
        key,rule = r["key"],r["sutra"]
        tag = int(r["marker_row"])
        counts[tag-1] += 1
        require(r["marker"]==manifest["table"][tag-1]["marker"], key+" endpoint")
        # Each introduction range is anchored to its Śivasūtra in the pinned Osmania file.
        openings = [(139,145),(146,162),(163,165),(168,186),(187,208),(209,220),(221,230),(231,234),(235,239),(242,248),(249,253),(254,260),(261,268),(269,290)]
        left, right = openings[tag-1]
        require(left <= int(r["intro_raw_line"]) <= right, key+" marker passage")
        voc = {"a","i","u","ṛ","ḷ","e","o","ai","au"}
        spelling = r["initial"]+("" if r["initial"] in voc else "a")+r["marker"]
        sense = "₁" if tag == 1 else "₂"
        require(r["spelling"]==spelling and key==spelling+(sense if spelling=="aṆ" else ""),key+" spelling")
        if r["initial"] == "h":
            require(int(r["start_occurrence_number"]) == 1, key+" ordinary h sense")
        starts = [i for i,x in enumerate(seq) if x == r["initial"]]
        beg,end = starts[int(r["start_occurrence_number"])-1]+1,ends[tag-1]
        require((beg,end)==(int(r["begin"]),int(r["end"])),key+" position")
        alphabet = set(seq[beg-1:end])
        yes = [x for x in types if x in alphabet]
        no = [x for x in types if x not in alphabet]
        require(yes == r["members"].split() and no == r["nonmembers"].split(), key+" incidence")
        bitstring = "".join("1" if x in alphabet else "0" for x in types)
        require(digest(bitstring.encode())==r["row_sha256"],key+" row digest")
        ones += len(yes)
        if "h" in alphabet: hrows.append(key)
        k = lines["kasika.htm"]; ref = numeric_id(rule)
        intro = k[int(r["intro_raw_line"])-1]
        require("(*"+ref+")" in intro and digest(intro.encode())==r["intro_sha256"],key+" opening locator")
        main = k[int(r["kasika_rule_raw_line"])-1]
        require((("PS_"+ref+" ") in main or ("(*"+ref+")") in main) and digest(main.encode())==r["kasika_rule_sha256"],key+" sūtra")
        evidence = selected_text(k,r["kasika_evidence_raw_lines"])
        require(digest(evidence.encode())==r["kasika_evidence_sha256"], key+" commentary evidence")
        if r["gretil_extract_raw_line"]:
            sr = lines["sutras-gretil.htm"][int(r["gretil_extract_raw_line"])-1]
            require("PS_"+ref+" " in sr and digest(sr.encode())==r["gretil_extract_sha256"],key+" extract")
        else:
            require(not any("PS_"+ref+" " in l for l in lines["sutras-gretil.htm"]),key+" missing extract")
        deva = unicodedata.normalize("NFC",mu[rule])
        b, length = int(r["deva_start"]),int(r["deva_length"])
        require(digest(deva.encode())==r["deva_rule_sha256"] and digest(deva[b:b+length].encode())==r["deva_anchor_sha256"],key+" Devanagari")
    require(counts == [1,3,1,4,1,3,3,1,2,6,1,4,5,6], "Closing mnemonic tally")
    for item in manifest.get("other_evidence",[]):
        txt = selected_text(lines[item["file"]],item["lines"])
        require(digest(txt.encode())==item["sha256"],item["id"]+" evidence")
    return rows,ones,hrows


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--source-dir",type=Path,required=True,help="Local directory for the cited Sanskrit source files")
    p.add_argument("--fetch",action="store_true",help="Download missing pinned inputs")
    a = p.parse_args()
    result,ones,hrows = check(a.source_dir, a.fetch)
    print(f"{len(result)} readings; {len(hrows)} h-bearing; {ones} positive cells; {len(result)*42-ones} negative cells.")
    print("h-bearing:",", ".join(hrows))
