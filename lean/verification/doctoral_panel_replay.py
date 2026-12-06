"""Independent replay of the registered two-rule Sanskrit passage panel.

Run from any directory. The grammatical witness hashes are mandatory. Use
--online or --literary-cache DIR to require exact archived literary witnesses.
The archive may also be retrieved before an offline replay. --output writes
the reproducible receipt. This script imports no Lean or project replay code.
"""
import argparse
import csv
import hashlib
import html
import itertools
import json
import re
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "sources"
SLOTS = ("e", "o", "ai", "au")
SUBS = ("ay", "av", "āy", "āv")
PUBLISHED = ("cayanam", "lavanam", "cāyakaḥ", "lāvakaḥ")
INPUTS = (("c", "e", "nam"), ("l", "o", "nam"), ("c", "ai", "kaḥ"), ("l", "au", "kaḥ"))
IDENTITY = (0, 1, 2, 3)
BASE_URL = "https://gretil.sub.uni-goettingen.de/gretil/1_sanskr/2_epic/mbh/ext/"
LITERARY = {
    "bhg4c04u.htm": ("97b0e3e67fd004f0fc3f798f739986e622d0e6fec529f9a2c51855731fb0edcc",
                     "mayā te 'dya yogaḥ", "te tubhyam"),
    "bhg4c13u.htm": ("7703adf5d41caf9bb63910f391a227d14e1f41262f48381ffb4cbfa3251402a2",
                     "viddhy anādī ubhāv api", "prakṛtiṃ puruṣaṃ caiva"),
}
SUTRAS = {"1.1.50": "स्थानेऽन्तरतमः", "1.3.10": "यथासंख्यमनुदेशः समानाम्",
          "6.1.77": "इको यणचि", "6.1.78": "एचोऽयवायावः", "6.1.109": "एङः पदान्तादति",
          "6.1.125": "प्लुतप्रगृह्या अचि नित्यम्", "8.3.19": "लोपः शाकल्यस्य"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify_bytes(data, expected, name):
    digest = hashlib.sha256(data).hexdigest()
    require(digest == expected, f"{name}: unexpected digest {digest}")
    return digest


def passage(raw, marker):
    section = raw.split("_____START JKv_" + marker + ":")[1].split("________")[0]
    return [" ".join(html.unescape(re.sub("<[^>]*>", "", line)).strip(" /").split())
            for line in section.splitlines() if re.sub("<[^>]*>", "", line).strip()]


def verify_sources(source_dir, online, cache):
    kasika = (source_dir / "kasika.htm").read_bytes()
    kasika_hash = verify_bytes(kasika, "e78965557a6fad30157832af2533bae6e4219ac6a7b22d00dab834528a9ff353", "Kāśikā")
    text = kasika.decode("utf-8-sig")
    general = passage(text, "6,1.78")
    specific = passage(text, "6,1.109")
    require(tuple(general[1:5]) == PUBLISHED and "yathāsaṅkhyam" in general[0], "A.6.1.78")
    require(specific[1:3] == ["agne 'tra", "vāyo 'tra"] and
            "ayavādeśayor ayam apavādaḥ" in specific and "vāyavāyāhi" in specific[-1],
            "A.6.1.109")
    structured = (source_dir / "mulasrotah.json").read_bytes()
    s_hash = verify_bytes(structured, "70adcbc73070aa8948f04544952f31c60f27386a9075f7119ac4326a25849d44", "sūtra index")
    items = {s["id"]: s["सूत्रम्"] for s in json.loads(structured)["sutraDetails"]}
    require(all(items[k] == v for k, v in SUTRAS.items()), "Sanskrit rule readback")
    bhg = {}
    if online or cache:
        for name, (digest, verse, gloss) in LITERARY.items():
            if cache:
                data = (cache / name).read_bytes()
            else:
                request = urllib.request.Request(BASE_URL + name, headers={"User-Agent": "research-text-check/1.0"})
                with urllib.request.urlopen(request, timeout=35) as response:
                    data = response.read()
            bhg[name] = verify_bytes(data, digest, name)
            s = " ".join(data.decode("utf-8-sig").split())
            require(verse in s and gloss in s, name + " missing text locator")
    return {"kasika_sha256": kasika_hash, "rule_index_sha256": s_hash, "sutras_checked": sorted(SUTRAS),
            "kasika_windows": ["6.1.78", "6.1.109"], "literary_bytes_verified": bhg}


def lexicon():
    with (SOURCES / "sound-columns.tsv").open(encoding="utf-8", newline="") as f:
        sounds = tuple(x["iast"] for x in csv.DictReader(f, delimiter="\t"))
    with (SOURCES / "sanskrit_concordance.csv").open(encoding="utf-8", newline="") as f:
        editorial = {x["key"]: tuple(x["members"].split()) for x in csv.DictReader(f)}
    printed = {x["label"]: tuple(x["sounds"]) for x in json.loads((SOURCES / "printed-memberships.json").read_text(encoding="utf-8"))}
    require(len(sounds) == len(set(sounds)) == 42, "42 original sound types")
    for p in (editorial, printed):
        require(p["eC"] == SLOTS and p["eṄ"] == SLOTS[:2] and p["aC"] == sounds[:9], "source row transcription")
    return sounds, (editorial, printed)


def editorial_trace(profile, order, left, right, word_end, continuous):
    # The relational reading independently enables the rules then resolves overlap.
    general = continuous and left in profile["eC"] and ("a" if right == "ā" else right) in profile["aC"]
    exceptional = continuous and word_end and left in profile["eṄ"] and right == "a"
    if exceptional:
        require(general, "the special rule was not within the general context")
        return ("prior", left)
    if general:
        index = profile["eC"].index(left)
        return ("ordered", SUBS[order[index]] + right)
    return ("outside", left + right)


def expected_trace(order, left, right, final, continuous):
    if not continuous or left not in SLOTS or right not in ("a", "ā", "i", "u", "ṛ", "ḷ", "e", "o", "ai", "au"):
        return ("outside", left + right)
    if final and left in ("e", "o") and right == "a":
        return ("prior", left)
    return ("ordered", SUBS[order[SLOTS.index(left)]] + right)


def experiment():
    sounds, profiles = lexicon()
    orders = list(itertools.permutations(IDENTITY))
    observations = []
    total = 0
    for index, profile in enumerate(profiles):
        survivors = {mask: [] for mask in range(16)}
        for order in orders:
            for x, y, end, connected in itertools.product(sounds, (*sounds, "ā"), (False, True), (False, True)):
                actual = editorial_trace(profile, order, x, y, end, connected)
                require(actual == expected_trace(order, x, y, end, connected), "full window schedule")
                total += 1
            def emit(pre, x, y, end, tail):
                return pre + editorial_trace(profile, order, x, y, end, True)[1] + tail
            forms = [emit(pre, x, "a", False, tail) for pre, x, tail in INPUTS]
            require([a == b for a, b in zip(forms, PUBLISHED)] == [i == j for i, j in enumerate(order)],
                    "lexical forms must expose exactly the fixed coordinates")
            require(emit("agn","e","a",True,"tra") == "agnetra" and emit("vāy","o","a",True,"tra") == "vāyotra"
                    and emit("t","e","a",True,"dya") == "tedya", "blocked sandhi cases")
            require(editorial_trace(profile, order,"o","ā",True,True)[0] == "ordered"
                    and editorial_trace(profile,order,"o","t",True,True)[0] == "outside", "controls")
            if order == IDENTITY:
                require(emit("ubh", "au","a",True,"pi") == "ubhāvapi", "literary au")
                require(emit("vāy","o","ā",True,"yāhi") == "vāyavāyāhi", "long ā commentary control")
            for mask in survivors:
                if all(mask >> j & 1 == 0 or forms[j] == PUBLISHED[j] for j in IDENTITY):
                    survivors[mask].append(order)
        counts = {str(mask):len(values) for mask,values in survivors.items()}
        require(all(counts[str(mask)] == (24,6,2,1,1)[mask.bit_count()] for mask in range(16)), "exact order counts")
        observations.append({"edition": ("editorial", "printed")[index], "mask_to_surviving_orders": counts})
    # Counterfactuals change a single decision or input feature in a registered case.
    p = profiles[0]
    require(editorial_trace(p,(1,0,2,3),"e","a",False,True) != expected_trace(IDENTITY,"e","a",False,True), "swapped order survived")
    for wrong, right in [(("o","a",True,True),("o","ā",True,True)),
                         (("e","a",True,True),("e","a",False,True)),
                         (("o","a",True,True),("o","a",True,False))]:
        require(editorial_trace(p,IDENTITY,*wrong)[0] != expected_trace(IDENTITY,*right)[0], "context mutation survived")
    return {"windows_tested_across_both_editions_and_24_orders":total,
            "forms":list(PUBLISHED), "counts_by_mask":observations,
            "mutations_detected":["swap e/o assignments","erase length","erase internal boundary","erase discontinuity"],
            "literary_normalized_surfaces":["tedya","ubhāvapi"],
            "order_counts_by_number_of_diagnostic_observations":[24,6,2,1,1]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, required=True, help="Directory with kasika.htm and mulasrotah.json")
    parser.add_argument("--online", action="store_true")
    parser.add_argument("--literary-cache", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = {"sources":verify_sources(args.source_dir,args.online,args.literary_cache), "panel":experiment()}
    body = json.dumps(result,ensure_ascii=False,sort_keys=True,indent=2) + "\n"
    if args.output:
        args.output.write_bytes(body.encode())
    else:
        print(body, end="")


if __name__ == "__main__":
    main()
