"""Classify the 37 by 4 pair-preservation experiments on two registered tables.

Print a deterministic receipt; no network or nonstandard Python packages.
For each pair the code verifies either a concrete 14-line word or the
incidence premises of one of two all-length interval arguments.
"""
import csv
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "sources"
FILES = ["sanskrit_sources.json", "sanskrit_concordance.csv", "printed-memberships.json",
         "printed-labels.tsv", "sound-columns.tsv"]
LATE = ("jhaL", "shaL", "raL", "vaL")


def check(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def table(name, delimiter):
    with (SOURCES / name).open(encoding="utf-8-sig", newline="") as stream:
        return list(csv.DictReader(stream, delimiter=delimiter))


def profiles():
    source = json.loads((SOURCES / FILES[0]).read_text(encoding="utf-8-sig"))
    cards = table(FILES[1], ",")
    figure = json.loads((SOURCES / FILES[2]).read_text(encoding="utf-8-sig"))
    labels = table(FILES[3], "\t")
    alphabet = [x["iast"] for x in table(FILES[4], "\t")]
    word, boundaries, glyphs = [], [], []
    for line in source["table"]:
        word.extend(s[:-1] if line["line"] >= 5 and s.endswith("a") else s
                    for s in line["sounds"])
        boundaries.append(len(word))
        glyphs.append(line["marker"])
    check(len(alphabet) == len(set(alphabet)) == 42 and len(word) == 43,
          "Inventory cardinality")
    check(len(set(word)) == 42 and set(word) == set(alphabet) and word.count("h") == 2,
          "Historical inventory")
    result = {"source": {}, "figure": {}}
    for c, f, label in zip(cards, figure, labels, strict=True):
        check(int(c["row_id"]) == f["row"] == int(label["row"]) and
              f["label"] == label["roman"], "Key or printed label mismatch")
        for name, spelling, target in [("source", c["spelling"], c["members"].split()),
                                       ("figure", label["roman"], f["sounds"])]:
            bare = spelling.rstrip("₁₂")
            initial = bare[:-1]
            if len(initial) > 1 and initial.endswith("a"):
                initial = initial[:-1]
            terminal = bare[-1]
            later = terminal == "Ṇ" and (initial in ("i", "y") or c["sutra"] == "1.1.69")
            ends = [i for i, g in enumerate(glyphs) if g == terminal]
            end = ends[int(later)]
            if name == "source":
                check((initial, end + 1) == (c["initial"], int(c["marker_row"])),
                      "Source address mismatch")
            result[name][f["key"]] = (initial, end, set(target))
    return word, boundaries, set(alphabet), result


def constructions(word, literal):
    base = list(word)
    if literal:
        i, j = base.index("ṅ"), base.index("ṇ")
        base[i], base[j] = base[j], base[i]
    late = list(base)
    late[late.index("h")] = "y"
    yield "last_h", late
    for anchor in ("r", "jh"):
        shifted = base[:-1]
        shifted.remove("h")
        shifted.insert(shifted.index(anchor) + 1, "h")
        shifted.append("s")
        yield "after_" + anchor, shifted


def decode(word, ends, data):
    accepted = set()
    for key, (initial, end, members) in data.items():
        first = word.index(initial)
        finish = ends[end]
        if first < finish and set(word[first:finish]) == members:
            accepted.add(key)
    return accepted


def obstruction(first, late):
    a, _, A = first
    b, q, B = late
    if a == "h" and q == 13 and "h" in B and "y" in A and "y" not in B:
        # The final suffix covers the only h and therefore every later y
        # required in the row starting at that h.
        return "h-initial row and final suffix"
    if "h" in A and "h" in B and a not in B and b not in A:
        # Whichever prescribed start occurs later is inside the other block.
        return "mutually excluded initials"
    return None


def assess():
    base, ends, alphabet, readings = profiles()
    check(len(ends) == 14 and ends[-1] == 43 and
          all(a < b for a, b in zip([0] + ends, ends)), "Lawful fourteen-line schedule")
    result = {}
    for profile, rows in readings.items():
        check(len(rows) == 41 and all(rows[q][1] == 13 for q in LATE), "Late-L keys")
        witnesses = {}
        for name, word in constructions(base, profile == "figure"):
            check(set(word) == alphabet and word.count("h") == 1 and len(word) == ends[-1],
                  "Incomplete or unlawful positive word")
            witnesses[name] = decode(word, ends, rows)
        positive, negative = {}, {}
        for key in rows:
            if key in LATE:
                continue
            for late in LATE:
                pair = key + "/" + late
                reason = obstruction(rows[key], rows[late])
                layouts = [name for name, successes in witnesses.items()
                           if key in successes and late in successes]
                check(bool(layouts) != bool(reason), "Unclassified or contradictory pair " + pair)
                if reason:
                    negative[pair] = reason
                else:
                    positive[pair] = layouts[0]
        universal = [key for key in rows if key not in LATE and
                     all(key + "/" + q in negative for q in LATE)]
        counts = {reason: list(negative.values()).count(reason) for reason in set(negative.values())}
        check(len(positive) == 131 and len(negative) == 17 and set(universal) == {"haL", "haSh"},
              "Unexpected classification")
        result[profile] = {"possible": len(positive), "impossible": len(negative),
                           "obstructions_by_kind": counts, "incompatible_with_all_four": universal,
                           "negative_pairs": negative, "positive_witness_for_pair": positive}
    check(result["source"] == result["figure"], "Different pair classifications or chosen witnesses")
    return {"scope": "One of 37 outside keys and one late-L key required, all other keys optional; "
                     "all 42 types present, exactly one h, first-occurrence starts, 14 nonempty ordered lines.",
            "source_sha256": {name: hashlib.sha256((SOURCES / name).read_bytes()).hexdigest()
                              for name in FILES},
            "end_boundaries": ends, "profiles": result}


if __name__ == "__main__":
    print(json.dumps(assess(), indent=2, ensure_ascii=False, sort_keys=True))

