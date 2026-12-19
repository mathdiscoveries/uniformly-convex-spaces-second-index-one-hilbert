# Uniformly convex or uniformly smooth real Banach spaces with second numerical index one are Hilbert

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/uniformly-convex-spaces-second-index-one-hilbert
- **Repository:** https://github.com/mathdiscoveries/uniformly-convex-spaces-second-index-one-hilbert
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **S. K. Kim, H. J. Lee, M. Martín, and J. Merí**, *"On a second numerical index for Banach spaces"* (`https://arxiv.org/abs/1604.06198`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). definitions of v, Z(X), n(X), n'(X) (pp. 1-2, including n'=n when Z={0}); Example 2.2 (n(l_inf^2) = 1, n(l_p^2) > 0); Theorem 3.3 (n'(H) = 1); Example 5.11 (dimension two); Corollary 6.4. Published/alternate record: https://doi.org/10.1017/prm.2018.75.
- **Miguel Martín, Javier Merí, and Ángel Rodríguez-Palacios**, *"Finite-dimensional Banach spaces with numerical index zero"* (`https://doi.org/10.1512/iumj.2004.53.2447`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). finite-dimensional spaces with n(X) = 0 and Corollary 2.7 (dim Z(X) <= d(d-1)/2 with equality exactly for Euclidean spaces).
- **Related predecessor formalization:** Adapts basic state, numerical-radius, and isometry lemmas from the earlier finite-dimensional KLMM Problem 10.5 Lean 4 library (`klmm105-lean`, revision `0590afe`; https://mathdiscoveries.org/results/finite-dim-spaces-with-index-zero-and-second-index-one), generalizing `Isometry.lean` from `[FiniteDimensional ℝ X]` to `[CompleteSpace X]` in `Iso.lean`.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel checks (`lake build`, `UniformlyConvexSpacesSecondIndexOneHilbert/Verify.lean`, and local specification comparisons recorded in `UniformlyConvexSpacesSecondIndexOneHilbert/receipt.json`) have been run; independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
