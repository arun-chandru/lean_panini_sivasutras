# Verifying the results

The [work](r_arun_chandru_Lean_Formalisation_of_the_Sound_Classes_in_Panini_Sivasutras.pdf) poses a question about every finite arrangement of sounds. The finite endpoint searches in Chapter 6 answer a different, explicitly bounded problem. Each can be reproduced independently. The commands below assume Python 3.11 or later and start in the extracted repository. On systems where Python is named `python3`, substitute that command throughout.

| Question | Evidence | How to inspect it |
|---|---|---|
| What must the proposed inventory preserve? | The independently written four-name [reader specification](lean/ReaderSpec.lean) and the [source definition](lean/DoctoralQuartetSpec.lean). | Compare the two names-and-membership profiles with the [concordance](lean/sources/sanskrit_concordance.csv) and the [figure transcription](lean/sources/printed-memberships.json). Lean checks the mathematical consequences of those inputs. |
| Does a proof of each registered statement type-check? | 61 modules, 43 registered targets, two central examples checked against the independent reader statement. | Use the native replay below. The [register](lean/target-register.json) gives each exact name and type. |
| Could a verifier silently accept a changed theorem or an unproved claim? | For 29 core statements, an independently specified challenge was tested with the official Comparator in seven positive or negative cases. Six checker configurations accepted the proof export for these 29 statements and a second export covering twelve statements on starts, mixed readings, endings and retained data. The two pair classifications have native Lean evidence. | Read the [source audit](lean/verification/doctoral-release.json) and the [verification companion](supplement/Proof_Artifact_Verification.zip). All 43 results occur in the full native replay. |
| Can the Chapter 6 enumerations be reproduced without Lean? | Original scripts, three inputs and two expected JSON records. | Run the quick command. It deletes the expected output in a temporary extraction before every calculation and compares every regenerated field apart from the date and time of the run. |

The [machine-readable verification summary](verification/summary.json) lists the results and points to the corresponding records. The [bibliography audit](verification/References.tsv) records the source and scope checked for each numbered entry. The [identifier index](supplement/Printed_Identifiers.tsv) resolves a different set of references, including theorem names, filenames, Sanskrit passage locators and links in the manuscript.

To check the numbering without a TeX installation, run `python verification/order_citations.py Lean_Formalisation_of_the_Sound_Classes.tex`. To audit the rendered PDF, install `pypdf` and `pdfplumber`, then run the command below. The small text file contains the citation and bibliography records extracted from the TeX build. The script compares all visible numbers and their PDF hyperlink destinations with the source. The [rendered citation report](verification/citation-order.json) records the published result.

```text
python -B verification/audit_pdf_citations.py Lean_Formalisation_of_the_Sound_Classes.tex Lean_Formalisation_of_the_Sound_Classes.pdf verification/citation-labels.txt
```

## Native Lean replay

Install the exact Lean 4.36.0 toolchain. With elan installed, use `elan toolchain install leanprover/lean4:v4.36.0`. The launcher reads the pin in [lean/lean-toolchain](lean/lean-toolchain) when resolving an elan installation. An independently installed compiler can be selected with `--lean` and its executable path. The release has no external mathlib dependency. [Lean 4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0) · [elan](https://github.com/leanprover/elan)

```text
python reproduce.py lean --build-dir ../shivasutra-proof-build
```

Use a new output directory. The build compiles the sources in import order, checks all theorem types and records their axiom dependencies. The allowed foundational axioms are propositional extensionality, classical choice and quotient soundness. The independently specified challenge intentionally contains proof placeholders. It is a separate input to the statement comparison and is excluded from the 61-module solution build. The browsable `lean/` directory and the [source ZIP](supplement/Proof_Artifact.zip) contain the same files.

The recorded native run used a conservative per-process memory profile. A group with more memory can run the same source, type and axiom checks with selectable limits. From inside `lean/`, run `python replay_portable.py --build-dir ../../shivasutra-proof-large`. Its `--resident-mib` and `--lean-mib` options let you set explicit ceilings. The [source README](lean/README.md) describes both profiles.

## Independent checkers

Extract the [verification companion](supplement/Proof_Artifact_Verification.zip) using the command below. Its inventory command verifies the source correspondence, checks the archive’s proof inputs and distinguishes the 29-target proof export, its separate statement challenge, the twelve-target export and the two-target diagnostic subset.

```text
python -m zipfile -e supplement/Proof_Artifact_Verification.zip ../shivasutra-checkers
python ../shivasutra-checkers/check.py inventory --source-zip supplement/Proof_Artifact.zip
```

To run the six configurations on the 29- and twelve-target proof exports, pass the **real bin directory of Lean 4.36.0** to the checker runner. For example, with elan on Linux or macOS:

```sh
BIN="$(cd lean && lean --print-prefix)/bin"
python ../shivasutra-checkers/check.py replay --bin "$BIN" --out ../shivasutra-checker-run
```

On Windows PowerShell:

```powershell
Push-Location lean
$leanBin = Join-Path (lean --print-prefix) bin
Pop-Location
python ../shivasutra-checkers/check.py replay --bin "$leanBin" --out ../shivasutra-checker-run
```

The configurations are `leanchecker`, its paranoid mode, `nanoda_bin`, `lean4lean`, `con-leche` and `con-ron`. The companion README describes what each receives, the single-worker commands and which evidence each replay supplies. Checking an exported proof and comparing its statement to an independent specification answer different questions.

## Endpoint searches and byte integrity

```text
python reproduce.py quick
python reproduce.py check
```

The first run should report minima **43 and 61** after examining **113,400** endpoint orders. The second computation inside the same quick run examines **30** nonempty proper subfamilies per reading and identifies **aŚ, jhaL, yaY** as the unique three-class core with those minima. The separate `check` command verifies all distributed files against [SHA256SUMS](SHA256SUMS). A digest detects changed bytes; the Lean kernel and finite recomputations verify the claims associated with those bytes.

## Textual evidence and typesetting

For direct checks against the cited editions, including the Sanskrit passages and the rules printed in the thesis, see the [source-replay instructions](verification/sanskrit/README.md). The full third-party editions are obtained from their public providers when needed.

To typeset the [single-file TeX edition](r_arun_chandru_Lean_Formalisation_of_the_Sound_Classes_in_Panini_Sivasutras.tex), put a copy in a new directory and run `tectonic r_arun_chandru_Lean_Formalisation_of_the_Sound_Classes_in_Panini_Sivasutras.tex` there. The file also supports XeLaTeX with repeated passes for cross-references. Install a supported Devanāgarī font (Noto Serif Devanagari is one option) and allow Tectonic to obtain its TeX resources on the first run. Different installed fonts can change pagination. The distributed PDF is the checked 150-page reading edition. 