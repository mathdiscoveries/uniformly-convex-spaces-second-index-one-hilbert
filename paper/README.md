# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Exact rational verification of witnesses, sharpness bounds, and Bessel growth for `uniformly-convex-spaces-second-index-one-hilbert`. | Sections 1, 4, 7 | 1 s |
| `paper/figures/make_discovery_architecture.py` | Generate the discovery and proof architecture figure (300 DPI). | Section 1 | 2 s |
| `paper/figures/make_hero.py` | Generate the page-one graphic at 6.50 x 1.75 in and 300 DPI. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib, numpy.

These files belong to the edition 2026-12-30-v11 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `8e0554a0c4e62b6625f05633c7234fe40b530dbb0cd0f3dd8d20ae4dd124dad5`; of this copy: `30dbe9088ceb4eb417f1f482a3c381be217f338e98523111f425858ef08fbd89`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
- `figures/make_hero.py`: the words are those of the corrected paper; the code and the recorded output are the same. SHA-256 of the original: `82bcc2641451d22ec55e4d190c0f6c98ebb865fb0202bdadcef136e347176f88`; of this copy: `c0cf8f943c94c2bb6a0b97ca9f5514a0e567a1c6185a7be8006849115025f7c1`.
