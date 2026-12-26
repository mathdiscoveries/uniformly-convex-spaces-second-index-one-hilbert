# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Exact rational verification of witnesses, sharpness bounds, and Bessel growth for `uniformly-convex-spaces-second-index-one-hilbert`. | Sections 1, 4, 7 | 1 s |
| `paper/figures/make_discovery_architecture.py` | Generate the discovery and proof architecture figure (300 DPI). | Section 1 | 2 s |
| `paper/figures/make_hero.py` | Generate the Page-1 wide hero graphic at 1:1 print scale (6.50 x 1.75 in, 300 DPI). | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-21-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `8e0554a0c4e62b6625f05633c7234fe40b530dbb0cd0f3dd8d20ae4dd124dad5`; of this copy: `30dbe9088ceb4eb417f1f482a3c381be217f338e98523111f425858ef08fbd89`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
