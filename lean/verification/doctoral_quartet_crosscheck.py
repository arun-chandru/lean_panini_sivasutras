"""Source-data challenge for uniqueness in the all-fourteen-marker model.

Reconstructs necessary row conflicts from both transcriptions. Checks every quartet
of the 41 names. Does not enumerate words or impose a length cutoff on a layout.
"""
import argparse
import csv
import hashlib
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "sources"


def check(value, explanation):
    if not value:
        raise ValueError(explanation)


def table(name, delimiter):
    with (SRC/name).open(encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f, delimiter=delimiter))


def verify(kasika):
    source = table("sanskrit_concordance.csv", ",")
    figlabels = table("printed-labels.tsv", "\t")
    figure = json.loads((SRC/"printed-memberships.json").read_bytes())
    terminals = [l["marker"] for l in json.loads((SRC/"sanskrit_sources.json").read_bytes())["table"]]
    check(len(terminals) == 14 and terminals[4] == "Ṭ" and terminals[-2:] == ["R","L"], "terminal order")
    manuscript = kasika.read_bytes()
    check(hashlib.sha256(manuscript).hexdigest() ==
          "e78965557a6fad30157832af2533bae6e4219ac6a7b22d00dab834528a9ff353", "Kāśikā edition")
    raw = manuscript.decode("utf-8-sig")
    check("<b>yaro 'nunāsike 'nunāsiko vā</b>  || PS_8,4.45 ||" in raw, "yar anchor")
    check("<b>anusvārasya yayi parasavarṇaḥ</b>  || PS_8,4.58 ||" in raw, "yay anchor")

    wanted = {"jhaL","shaL","raL","vaL"}
    first = ("aT","aNSecond","aM","iN")
    second = ("jhaL","shaL")
    edges = [{a,b} for a,b in itertools.product(first,second)]
    edges.extend([{"aT","raL","haSh"},{"iN","vaL","haSh"},{"raL","haL"}])
    out = {}
    for edition in ("editorial","printed"):
        rows = {}
        for card,label,fig in zip(source,figlabels,figure, strict=True):
            check(card["row_id"] == label["row"] == str(fig["row"]),"row identity")
            key=fig["key"]
            if edition=="editorial":
                rows[key]=(card["initial"],int(card["marker_row"]),set(card["members"].split()),card["spelling"])
            else:
                name=label["roman"].rstrip("₁₂")
                check(label["roman"]==fig["label"] and label["devanagari"]==fig["devanagari"],"label/cells")
                initial=name[:-1]
                if initial!="a" and initial.endswith("a"):
                    initial=initial[:-1]
                final=(6 if key in ("aNSecond","iN","yaN") else 1) if name[-1]=="Ṇ" else terminals.index(name[-1])+1
                rows[key]=(initial,final,set(fig["sounds"]),label["roman"])
        check(len(rows)==41,"inventory")
        for a,b in itertools.product(first, second):
            check("h" in rows[a][2]&rows[b][2] and rows[a][0] not in rows[b][2] and
                  rows[b][0] not in rows[a][2],"crossed initial exclusion")
        for a,b in (("aT","raL"),("iN","vaL")):
            check("h" in rows[a][2]&rows[b][2] and rows[a][0] not in rows[b][2] and
                  "s" in rows[b][2]-rows[a][2]-rows["haSh"][2] and
                  "y" in rows["haSh"][2]-rows[b][2] and rows["haSh"][0]=="h","trapped-h premise")
        check("h" in rows["raL"][2] and "y" in rows["haL"][2]-rows["raL"][2] and
              rows["haL"][0]=="h" and rows["raL"][1]==rows["haL"][1]==14,"shared L")
        # In any lawful layout every instance of a sound excluded from final vaL
        # precedes its start. If early aṬ contains the sole h, a later-ending
        # h-free row starting with that excluded sound cannot be represented.
        check(rows["vaL"][1]==14 and "h" in rows["vaL"][2] and "h" in rows["aT"][2],"suffix/early premises")
        guards = {k for k,(initial,end,members,_) in rows.items()
                  if initial not in rows["vaL"][2] and end>=rows["aT"][1] and "h" not in members}
        check(guards=={"yaR","yaY","yaN","yaPalN","yaM"}, "all possible guards for vaL and aṬ")
        check(rows["yaR"][2]-rows["yaY"][2]=={"ś","ṣ","s"} and
              rows["yaY"][2]<=rows["yaR"][2], "yar/yay comparison")
        base_survivors=[]
        n=0
        for four in itertools.combinations(rows,4):
            n+=1
            omitted=set(four)
            if all(omitted&e for e in edges):
                base_survivors.append(omitted)
        check(n==101270 and len(base_survivors)==4, "eleven-conflict all-quartet screen")
        per_guard={}
        for guard in sorted(guards):
            final_edge={"vaL","aT",guard}
            viable=[x for x in base_survivors if final_edge & x]
            check(viable==[wanted], f"single additional edge {guard}")
            per_guard[rows[guard][3]]={"endpoint":rows[guard][1],"retained_quartet":sorted(viable[0])}
        out[edition]={"all_quartets":n,"after_eleven_conflicts":sorted(sorted(x) for x in base_survivors),
                      "single_additional_conflict_results":per_guard,
                      "yar_surface_name":rows["yaR"][3],"yay_surface_name":rows["yaY"][3]}
    return {"scope":"Necessary all-length conflicts; attainment uses separately checked 43-position witnesses.",
            "editions":out,"kasika_sha256":hashlib.sha256(manuscript).hexdigest(),
            "input_sha256":{n:hashlib.sha256((SRC/n).read_bytes()).hexdigest() for n in
                            ("sanskrit_concordance.csv","printed-labels.tsv","printed-memberships.json","sanskrit_sources.json")}}


if __name__=="__main__":
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument("--output",type=Path)
    args.add_argument("--kasika",required=True,type=Path,help="GRETIL electronic Kāśikā HTML, checked against the registered digest")
    options=args.parse_args()
    target=options.output
    value=json.dumps(verify(options.kasika),ensure_ascii=False,indent=2,sort_keys=True)+"\n"
    if target:
        target.write_bytes(value.encode())
    else:
        print(value,end="")
