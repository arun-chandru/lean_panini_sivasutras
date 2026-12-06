# Lean Formalisation of the Sound Classes in Pāṇini’s Śivasūtras

**R. Arun Chandru**, Indian Institute of Science · [arun.chandru@gmail.com](mailto:arun.chandru@gmail.com)

[PDF](r_arun_chandru_Lean_Formalisation_of_the_Sound_Classes_in_Panini_Sivasutras.pdf) · [Proof supplement (ZIP)](supplement/Proof_Artifact.zip) · [Verification companion (ZIP)](supplement/Proof_Artifact_Verification.zip) · [How to reproduce](VERIFICATION.md) · [Citation](CITATION.cff)

## Abstract

The sound *h* occurs twice in Pāṇini’s fourteen Śivasūtras. Could a different ordering preserve the same grammatical designations with a single *h*? We formalise 41 indexed readings over 42 sound types in Lean 4, using a Sanskrit-source reconstruction and a separate transcription of Petersen’s figure. On each matched transcription, a 43-position inventory preserves 37 readings. Lean proves that every optimum loses precisely *jhaL, śaL, raL* and *vaL*, even with unlimited repetitions of other sounds and even when each retained name may choose its own matching start. Under first-occurrence starts, the proof also characterises every possible final line of a completable thirteen-line prefix. A separate five-class interval problem gives exact minimum lengths of 43 with unrestricted *h* and 61 with one *h*. The thesis relates these mathematical results to grammatical examples and identifies which differences between transcriptions affect a derivation.

## Extended lay abstract

Pāṇini names the entire consonant class with two cues. The first tells the reader where to begin in a memorised sequence of sounds. The second tells the reader where to stop. Other pairs of cues pick out smaller groups. This is economical because the same sequence serves many rules. It also creates a puzzle. Why does it teach *h* twice?

Imagine editing the sequence. You must keep all 42 sound types and all fourteen lines, but you may move sounds and repeat any sound except *h*. One arrangement makes 37 of the 41 designations work with just one *h*. Finding it settles what is possible. The harder question is whether a cleverer arrangement could save a 38th designation, or save a different set of 37. There are infinitely many arrangements to consider. The Lean proof gives an argument covering all their finite lengths. The four names that always give way are the same four singled out in the ancient grammatical discussion.

There is still considerable freedom. Under the usual first-start reading, once the first thirteen lines admit a completion with those four losses, any nonempty sequence of the 32 consonants other than *h* can form the last line. The same proof therefore tells us both what the notation forces and where an editor has a choice. Readers can compare the Sanskrit evidence, inspect the statement independently of its proof and rerun the checks below.

## Read or reproduce

| Starting point | What to open |
|---|---|
| Follow one sound from the Sanskrit to the theorem | Thesis, chapter 9, pp. 86–92. Compare *śaL* with *śaR* in the [transcribed rows](lean/sources/sanskrit_concordance.csv). |
| Find a proof, passage or table named in the thesis | [Identifier index](supplement/Printed_Identifiers.tsv), [theorem register](lean/REGISTER.md) and [proof of the four omissions](lean/DoctoralQuartet.lean). |
| Examine independent checks and their scope | [Verification and reproduction](VERIFICATION.md). The PDF’s four supplement links resolve in the downloaded folder. |

From the repository root, run the following with Python 3.11 or later. The first command checks the release files and independently recomputes both Chapter 6 enumerations. It needs only the Python standard library.

```text
python reproduce.py quick
```

For the full native proof, install Lean 4.36.0 and run the following command with a new output directory. It checks 43 named theorem types after compiling 61 modules from source. Both commands work offline once their tools are installed. [Install Lean](https://lean-lang.org/install/)

```text
python reproduce.py lean --build-dir ../shivasutra-proof-build
```

The [reader specification](lean/ReaderSpec.lean) states the central question independently of its proof. The [editable file](r_arun_chandru_Lean_Formalisation_of_the_Sound_Classes_in_Panini_Sivasutras.tex) includes its tables, diagrams and bibliography. Cite the version you used. 