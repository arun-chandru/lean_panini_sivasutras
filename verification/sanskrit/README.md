# Reproduce the Sanskrit evidence

Run these commands from the directory containing the thesis TeX and the `lean/` folder. The [record of the public-source replay](public-source-replay.json) gives the tool versions, source addresses, inputs and results. The checks use Python and can run independently of Lean.

## Recover the source concordance and check the book

Use Python 3.11 or later. Install the PDF text extractor in the Python environment you will use. The public replay used Python 3.12.14 and pdfplumber 0.11.9.

```sh
python -m pip install pdfplumber==0.11.9
python -B -X utf8 lean/sources/replay_sanskrit.py --source-dir ../sanskrit-source-cache --fetch
python -B -X utf8 lean/verification/verify_sanskrit.py --tex Lean_Formalisation_of_the_Sound_Classes.tex --fetch ../sanskrit-source-cache --check-verses
```

Choose a local cache outside the release directory. The first command that uses the cache retrieves five published files. The register check reuses them and retrieves the sixth, the Patel dissertation. Both programs verify the edition digests of the files they use. A change at the hosting site can cause a download or edition check to fail. If you have a lawfully obtained copy of the specified edition, place it under the filename listed in the source record. Keep the original cache files and their pins when comparing editions. [Concordance source manifest](../../lean/sources/sanskrit_sources.json) · [Rule and verse evidence](../../lean/verification/sanskrit_evidence.json)

The concordance check reads the fourteen sound lines from Haag’s Table A and reconstructs membership from each recorded start and marker. It also checks links to the Kāśikā, the GRETIL sūtrapāṭha, the Mahābhāṣya and the Mūlasrotaḥ rule index. The expected result is 41 readings over 42 sound types, including 12 readings with *h*, 555 positive cells and 1,167 negative cells. The book check compares 65 Devanāgarī and IAST register entries, checks all 41 links in both directions, and locates the four recorded Gītā examples. With `--check-verses`, it also checks that each quoted surface occurs on its cited live GRETIL page after text normalization. The four live pages are checked for the cited wording on the day of the run. An interpretation of the cited passage remains a philological judgment.

To repeat the edition checks offline with a populated cache, run the concordance command without `--fetch`. For the book check, use `--source-dir ../sanskrit-source-cache` in place of `--fetch ../sanskrit-source-cache` and omit `--check-verses`. The four verse readings printed in the book are still compared with the local evidence record.

## Reconstruct the printed figure

Obtain Petersen’s dissertation from the university repository and save the cited PDF in the cache as `petersen_dissertation.pdf`. The figure is on printed page 65, page 73 of the PDF. The extraction checks the exact PDF edition. Choose a new output directory and run the following command with Python assertions enabled. [Dissertation PDF](https://docserv.uni-duesseldorf.de/servlets/DerivateServlet/Derivate-16535/petersen_dissertation.pdf) · [University repository record](https://docserv.uni-duesseldorf.de/servlets/DocumentServlet?id=15491)

```sh
python -B -X utf8 lean/ops/build_edition.py ../sanskrit-source-cache/petersen_dissertation.pdf --output-dir ../reconstructed-edition
```

The program reads the cross glyphs in Figure 3.4 and compares all 1,722 cell positions. The printed figure has 560 marked cells. The five additional marks are all in row 28. To verify the separate transcription of the printed row names, inspect the left margin of the figure and compare row 18 (*ṇaM*) and row 28 (*bhaŚ*) against the source readings (*ṅaM*, *bhaṢ*). The glyph-coordinate calculation tests the memberships. In the public replay, `Edition.lean`, `sources/printed-memberships.json`, `sources/printed-coordinates.json` and `sources/edition-extraction.json` under the new directory reproduced their released counterparts byte for byte. [Printed labels](../../lean/sources/printed-labels.tsv) · [Extraction record](../../lean/sources/edition-extraction.json)

## Check the two published Gītā groups

The register check verifies the edition of Patel’s dissertation. To read the counts from the dissertation itself, use the supplied panel checker. It accepts a cached copy using `--pdf ../sanskrit-source-cache/patel2018.pdf`, or reads the public PDF in memory using `--online`. The command below uses the latter route. It reads PDF page 159, covering the short-*a* prose and Table 7.6, and enumerates the 24 possible orders independently. The reported groups contain 55 and eight observations. Six orders fit them. The tested PDF reader was pypdf 6.21.4. [Panel checker](../../lean/verification/doctoral_panel_patel_replay.py)

```sh
python -m pip install pypdf==6.21.4
python -B -X utf8 lean/verification/doctoral_panel_patel_replay.py --online
```
