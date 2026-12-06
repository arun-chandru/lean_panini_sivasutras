"""Check Patel's two aggregate strata against the signed vocabulary, then enumerate orders.

Requires pypdf, or pdftotext on the PATH. No third-party document is redistributed.
Use --online to fetch the publisher-hosted dissertation in memory.
"""
import argparse
import hashlib
import io
import itertools
import json
import re
import shutil
import subprocess
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
URL = "https://sanskrit.uohyd.ac.in/faculty/amba/PUBLICATIONS/Student_Thesis/Preeti_PhD.pdf"
SHA256 = "c3dc6b5adbea99860a3a7fad1b963b9074a977315aeb002d47741c8e18d6bc99"
SLOTS = ("e", "o", "ai", "au")
SUBS = ("ay", "av", "āy", "āv")


def check(condition, message):
    if not condition:
        raise ValueError(message)


def pages(data):
    try:
        from pypdf import PdfReader
    except ImportError:
        tool = shutil.which("pdftotext")
        if not tool:
            raise RuntimeError("Reading the primary PDF requires pypdf or pdftotext.")
        result = subprocess.run([tool,"-layout","-f","159","-l","159","-","-"],
                                input=data, capture_output=True, check=True)
        return result.stdout.decode("utf-8")
    return PdfReader(io.BytesIO(data)).pages[158].extract_text()


def run(data):
    check(hashlib.sha256(data).hexdigest() == SHA256, "Patel PDF digest differs")
    page = pages(data)
    compressed = re.sub(r"\s+", "", page)
    exception = re.search(r"InBhG,(\d+)instanceswerefoundbutonlyinonecombinationi\.e\.efollowedbyshorta", compressed)
    check(exception is not None, "short-a exception prose could not be read")
    check("Table7.6" in compressed and "Table7.6:Yāntavānta" in compressed, "Table 7.6 boundaries")
    leading = compressed.split("Table7.6.", 1)[1].split("Table7.6:",1)[0]
    visible = re.findall(r"au\+([aiu])āv(\d+)", leading)
    check(visible == [("a","6"),("i","1"),("u","1")], "visible sandhi quantities changed")
    check(int(exception[1]) == 55, "pūrvarūpa quantity changed")
    # Each tuple contains the left sound, right sound and locally attested output.
    observations = [("e","a","e")] * int(exception[1])
    for right,n in visible:
        observations.extend([("au", right, "āv"+right)] * int(n))
    compatible = []
    for outputs in itertools.permutations(SUBS):
        chosen = dict(zip(SLOTS,outputs))
        def emit(left, right):
            return left if left in ("e","o") and right == "a" else chosen[left] + right
        if all(emit(left,right) == expected for left,right,expected in observations):
            compatible.append(list(outputs))
    check(len(observations) == 63 and len(compatible) == 6, "number of consistent orders")
    check(all(table[-1] == "āv" for table in compatible), "wrong visible coordinate")
    return {"scope":"pūrvarūpa prose and Table 7.6, excluding adjacent Table 7.7",
            "source": URL,"source_sha256": SHA256,"pdf_page_1based":159,
            "short_a_exception_tokens":int(exception[1]),
            "au_visible_by_following_vowel":{x:int(n) for x,n in visible},
            "reported_tokens":len(observations),"total_bijections":24,
            "surviving_bijections":compatible,"table_input_order":list(SLOTS)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    choice=p.add_mutually_exclusive_group(required=True)
    choice.add_argument("--online",action="store_true")
    choice.add_argument("--pdf",type=Path,help="The published Patel dissertation PDF")
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    if a.online:
        request=urllib.request.Request(URL,headers={"User-Agent":"research-text-check/1.0"})
        with urllib.request.urlopen(request,timeout=45) as response:
            data=response.read()
    else:
        data=a.pdf.read_bytes()
    output=(json.dumps(run(data),indent=2,ensure_ascii=False,sort_keys=True)+"\n").encode()
    if a.output:
        a.output.write_bytes(output)
    else:
        print(output.decode(),end="")


if __name__ == "__main__":
    main()
