# Lean proofs for the Śivasūtra study

The main theorem asks which four of the 41 indexed sound classes must be released if the ordinary sound *h* occurs exactly once. A layout may have any finite length, must contain all 42 ordinary sound types and must have fourteen nonempty lines in the prescribed marker order. On each of the two matched readings, the unique optimal omission set is *jhaL, śaL, raL, vaL*.

For a short route through the proof, read [the definition of a fitting layout](DoctoralMarkerSpec.lean), [the statement of the quartet question](DoctoralQuartetSpec.lean), and [its two proofs](DoctoralQuartet.lean). The names of those proofs are `Panini.Project3.AllMarkers.sourceQuartet` and `Panini.Project3.AllMarkers.figureQuartet`. The [declaration register](REGISTER.md) describes all 43 public results. The [machine-readable register](target-register.json) records their Lean types.

## Reproduce the native proofs

Unpack the source archive into a directory of its own, or enter the repository’s `lean` directory. Install Python 3.11 or later and [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0). With both already installed, the replay works offline. It uses Python’s standard library and the libraries shipped with Lean. Run this command in the directory containing this README.

```sh
python -B -X utf8 replay.py --build-dir ../lean-public-build
```

The output directory must be new. To select a particular compiler when several versions are installed, add `--lean /path/to/lean` followed by the remaining arguments as usual, or use the corresponding path to `lean.exe` on Windows. The script checks the compiler’s version and source revision before compilation. It runs one Lean process at a time and monitors the child’s resident memory with an 850 MiB guard. An interrupted run leaves its per-module logs and progress record in the output directory. For a clean repeat, select a new output directory.

On a computer where you want different memory limits, run the portable entry point. It uses the same proof, type and axiom checks. By default it leaves memory allocation to Lean and the operating system and does not trim the Windows working set. Optional positive limits are expressed in MiB. This example allows a 2 GiB resident set and passes a 4 GiB allocator allowance to Lean. The actual options used are written to the receipt. The [portable resource-policy check](evidence/portable-policy-validation.json) recompiled the 43-target reader module and tested a deliberately changed proof against this build.

```sh
python -B -X utf8 replay_portable.py --build-dir ../lean-portable-build --resident-mib 2048 --lean-mib 4096
```

The program checks the input files listed in [manifest.json](manifest.json) and places only the fresh build directory on the project import path. After compiling 61 modules, it reaches [ReaderChecks.lean](ReaderChecks.lean). The first two examples there require the principal theorems to have the independently written [reader statement](ReaderSpec.lean). The next 43 examples give explicit propositions for all registered theorems and print the axioms on which each depends. The checker requires the complete registered roster. The permitted axiom names are `propext`, `Classical.choice` and `Quot.sound`; each theorem’s individual dependencies appear in the receipt.

A successful run writes `replay-receipt.json` into your build directory. The [public edition's recorded native run](evidence/native-source-replay.json) gives the source and object identities, accepted statements, axiom lists, timings and measured peak resident memory. Compiled objects and executable identities can depend on the platform. The source checksums in [manifest.json](manifest.json) identify the common inputs. [contents.sha256](contents.sha256) inventories the complete distribution apart from that checksum list itself. Run `python -B verify_contents.py` to verify those files without compiling Lean.

## Read the verification history

| Evidence | Scope |
|---|---|
| [Frozen release audit](verification/doctoral-release.json) and [paired type controls](verification/doctoral-type-audit.json) | The earlier 29-target release was checked by Lean, the official Comparator and six external checker configurations. Seven Comparator cases and thirteen pairs of positive and altered native statements are recorded. |
| [Two-name results](evidence/late_l_pair_lean_receipt.json) | Two later theorems classify a retained outside key paired with a late-L key on each matched profile. Their original native check and the present native replay cover both. |
| [Public native replay](evidence/native-source-replay.json) | All 43 targets, including the twelve results on choosing starts, mixed data, arbitrary completable prefixes and agreement on retained data. |
| Verification companion archive, distributed alongside the proof archive | The preserved proof exports, checker implementations’ identities, instructions and receipts distinguish the frozen 29 and the twelve later results. One common export for the twelve was accepted by all six configurations. |

The native replay rebuilds the public edition. The historic external checkers operated on their recorded proof exports. Sixty sources match the earlier native source release byte for byte. Two documentation comments in [Spec.lean](Spec.lean) were updated; the [source correspondence record](evidence/public-source-correspondence.json) gives the exact prior and public identities and verifies the unchanged portions. The frozen solution’s 54 module identities, statement-only comparator policy and results remain available in the historical receipts. The frozen [challenge declarations](verification/challenge/DoctoralChallenge.lean) contain deliberate proof placeholders used to pose the question; they are separate from the 61 compiled solution modules.

## Check the transcriptions and finite calculations

[The source concordance](sources/sanskrit_concordance.csv) records the 41 indexed readings. [The printed names](sources/printed-labels.tsv) and [printed membership cells](sources/printed-memberships.json) preserve the figure as transcribed. [The extraction record](sources/edition-extraction.json) identifies Petersen’s figure, its PDF page and the comparison of 1,722 cells. The [public data replay record](evidence/public-data-replay.json) gives the program and table identities for these calculations. The separate Lean arguments establish the unrestricted claims about finite words.

The following standard-library commands run against the data supplied here. The first compares the 14-marker schedules, the second tests four profiles and small examples, the third enumerates retained pairs, and the fourth checks two published incidence tables.

```sh
python -B -X utf8 verification/doctoral_markers.py
python -B -X utf8 verification/doctoral_small_model.py
python -B -X utf8 verification/late_l_pair_audit.py
python -B -X utf8 verification/doctoral_diagram_replay.py
```

The [source record](sources/sanskrit_sources.json) identifies the original Sanskrit editions by public URL, filename and checksum. Keeping the original pages in your own directory lets you recheck quotations and figure extraction. Full editions are available from their respective publishers. For example, with the cited Kāśikā HTML saved as `kasika.htm`, use:

```sh
python -B -X utf8 verification/doctoral_quartet_crosscheck.py --kasika /path/to/kasika.htm
```

The remaining optional checks take explicit source paths.

| Program | Input and purpose |
|---|---|
| [sources/replay_sanskrit.py](sources/replay_sanskrit.py) | `--source-dir DIR --fetch` retrieves the five pinned source witnesses and checks the concordance. With a populated directory, omit `--fetch` to work offline. PDF reading requires the Python package `pdfplumber`. |
| [ops/build_edition.py](ops/build_edition.py) | Supply the cited Petersen dissertation PDF and `--output-dir NEW_DIR`. This reconstructs the cross positions, printed memberships and `Edition.lean` in a separate directory. The recorded extraction used `pdfplumber` 0.11.9. |
| [verification/verify_sanskrit.py](verification/verify_sanskrit.py) | `--tex FILE` accepts the standalone TeX edition of the thesis. `--source-dir DIR` adds the checks against original public source files. |
| [verification/doctoral_panel_replay.py](verification/doctoral_panel_replay.py) | `--source-dir DIR` reads `kasika.htm` and `mulasrotah.json`. Use `--literary-cache DIR` for the two pinned Bhagavadgītā pages or `--online` to fetch these literary witnesses. |
| [verification/doctoral_panel_patel_replay.py](verification/doctoral_panel_patel_replay.py) | Supply `--pdf FILE` for Patel’s dissertation or use `--online`. PDF reading uses `pypdf` or Poppler’s `pdftotext`. |


