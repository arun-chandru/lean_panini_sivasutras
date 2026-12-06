"""Data/finite checks for the paper small-model and quartet audit. Python standard library."""
import csv
from itertools import combinations, product
import json
from pathlib import Path

SRC = Path(__file__).resolve().parents[1] / "sources"
GLYPHS = ["Ṇ","K","Ṅ","C","Ṭ","Ṇ","M","Ñ","Ṣ","Ś","V","Y","R","L"]
DAMAGED = {"jhaL", "shaL", "raL", "vaL"}
LEFT = ("aT", "aNSecond", "aM", "iN")
RIGHT = ("jhaL", "shaL")


def data(profile):
    profiles = {
        "source": ("source", "source"),
        "figure": ("figure", "figure"),
        "hybrid": ("source", "figure"),
        "reverse": ("figure", "source"),
    }
    names_from, memberships_from = profiles[profile]
    with (SRC / "sanskrit_concordance.csv").open(encoding="utf-8-sig", newline="") as fh:
        cards = list(csv.DictReader(fh))
    with (SRC / "printed-labels.tsv").open(encoding="utf-8-sig", newline="") as fh:
        labels = list(csv.DictReader(fh, delimiter="\t"))
    figure = json.loads((SRC / "printed-memberships.json").read_text(encoding="utf-8-sig"))
    result = {}
    for c, p, label in zip(cards, figure, labels, strict=True):
        assert label["roman"] == p["label"] and int(label["row"]) == p["row"] == int(c["row_id"])
        spelling = (label["roman"] if names_from == "figure" else c["spelling"]).rstrip("₁₂")
        initial = spelling[:-1]
        if initial != "a" and initial.endswith("a"):
            initial = initial[:-1]
        marker = spelling[-1]
        if marker == "Ṇ":
            slot = 6 if initial in {"i", "y"} or c["sutra"] == "1.1.69" else 1
        else:
            slot = GLYPHS.index(marker) + 1
        if names_from == "source":
            assert (slot, initial) == (int(c["marker_row"]), c["initial"])
        members = set(c["members"].split()) if memberships_from == "source" else set(p["sounds"])
        result[p["key"]] = (slot, initial, members)
    assert len(result) == 41
    return result


def cover(edges):
    """Build a vertex cover; verify each original edge meets it, independent of optimality."""
    neighbors = {i: {j for a, j in edges if a == i} for i, _ in edges}
    owner = {}

    def augment(initial, visited):
        for end in sorted(neighbors[initial] - visited):
            visited.add(end)
            if end not in owner or augment(owner[end], visited):
                owner[end] = initial
                return True
        return False

    for initial in sorted(neighbors):
        augment(initial, set())
    reached_left = set(neighbors) - set(owner.values())
    reached_right = set()
    pending = list(reached_left)
    while pending:
        start = pending.pop()
        for end in neighbors[start] - reached_right:
            if owner.get(end) == start:
                continue
            reached_right.add(end)
            if end in owner and owner[end] not in reached_left:
                reached_left.add(owner[end])
                pending.append(owner[end])
    left = set(neighbors) - reached_left
    assert all(i in left or j in reached_right for i, j in edges)
    assert len(left) + len(reached_right) == len(owner)
    return len(left) + len(reached_right)


def examine(profile):
    rows = data(profile)
    sets = [set.union(set(), *(members for j, _, members in rows.values() if j == slot))
            for slot in range(1, 15)]
    sounds = set.union(*sets)
    assert len(sounds) == 42
    sums = []
    for s in sounds - {"h"}:
        edges = {(i, slot) for slot, i, mem in rows.values() if s in mem and s != i}
        sums.append(cover(edges))
    necessary = [{a,b} for a,b in product(LEFT, RIGHT)]
    necessary += [{"aT","raL","haSh"}, {"iN","vaL","haSh"}, {"raL","haL"}]
    critical = set.union(*necessary)
    assert len(critical) == 10
    assert not any(all(set(c) & e for e in necessary) for c in combinations(critical, 3))
    first = [set(c) for c in combinations(sorted(critical), 4) if all(set(c)&e for e in necessary)]
    slot_v, init_v, v = rows["vaL"]
    slot_a, _, a = rows["aT"]
    slot_y, init_y, y = rows["yaR"]
    assert (slot_v,init_v,slot_a,slot_y,init_y)==(14,"v",5,13,"y")
    assert "h" in v and "y" not in v and "h" in a and "h" not in y
    last = [d for d in first if d & {"vaL","aT","yaR"}]
    assert len(first) == 4 and last == [DAMAGED]
    return list(map(len,sets)), sum(sums), [sorted(x) for x in first]


def stress():
    """All labelled 2-line layouts over a,b,h of lengths 3..6 with all three and one h.
    Use all subsets of the valid address rows, with memberships recomputed from each layout."""
    layouts = 0
    selections = 0
    for n in range(3,7):
        for w in product("abh",repeat=n):
            if set(w) != set("abh") or w.count("h") != 1:
                continue
            for cut in range(1,n):
                ends = [cut,n]
                rows = [(i,e,set(w[w.index(i):e])) for i in "abh" for e in ends if w.index(i)<e]
                for mask in range(1<<len(rows)):
                    selected = [r for j,r in enumerate(rows) if mask&(1<<j)]
                    keep = {w.index(i) for i in "abh"} | {0,cut}
                    for _,e,mem in selected:
                        for s in mem:
                            keep.add(max(j for j in range(e) if w[j]==s))
                    nxt = tuple(w[j] for j in sorted(keep))
                    assert set(nxt)==set(w) and nxt.count("h")==1
                    newcut = sum(j<cut for j in keep)
                    assert 0<newcut<len(nxt)
                    for i,e,mem in selected:
                        newend = sum(j<e for j in keep)
                        assert nxt.index(i)<newend and set(nxt[nxt.index(i):newend])==mem
                    selections += 1
                layouts += 1
    return layouts,selections


def mixed_witnesses():
    """Read both exact five-omission witnesses using historical sound/marker lines."""
    from doctoral_markers import flatten
    inventory = json.loads((SRC / "sanskrit_sources.json").read_text(encoding="utf-8"))
    base, ends = flatten(inventory["table"])
    assert base[-1] == "h" and ends[8:10] == [("Ṣ",24),("Ś",29)]
    base[-1] = "s"
    rows = data("hybrid")
    assert sum("h" in members for slot,_,members in rows.values() if slot<14)==6
    narrow = {"b","d","g","j","ḍ"}
    values = []
    for added in ("row28","jhaRetroS"):
        w = list(base)
        boundaries = [e for _,e in ends]
        if added == "jhaRetroS":
            # Keep the old prefix through d together in line 9. Line 10 remains nonempty.
            w.insert(29,"d")
            boundaries = [29 if i==8 else end+int(i>=9) for i,end in enumerate(boundaries)]
        assert set(w)==set(base) and w.count("h")==1
        assert boundaries[-1]==len(w) and all(a<b for a,b in zip([0]+boundaries,boundaries))
        delta = {}
        for k,(slot,initial,truth) in rows.items():
            start = w.index(initial)
            end = boundaries[slot-1]
            assert start < end
            read = set(w[start:end])
            if truth!=read:
                delta[k] = (truth-read, read-truth)
        assert set(delta)==DAMAGED|{added}
        assert all(delta[k]==({"h"},set()) for k in DAMAGED)
        assert delta[added]==((narrow,set()) if added=="row28" else (set(),narrow))
        values.append((len(w),added,boundaries))
    return values


if __name__ == "__main__":
    assert __debug__, "Run without python -O."
    for name, expected_sum, expected_extra in (("source",219,145),("figure",219,145),("hybrid",224,150),("reverse",219,145)):
        sizes, extra, candidates = examine(name)
        assert sum(sizes) == expected_sum and extra == expected_extra
        print(name, sizes, sum(sizes), "cover size",extra, "bound", 42+13+extra)
        if name=="source":
            print("critical coverings",candidates)
    print("toy layouts and obligation-subsets",*stress())
    print("exact mixed witnesses", mixed_witnesses())
