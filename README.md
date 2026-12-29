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
- **Jarno Talponen**, *"Convex-transitive characterizations of Hilbert spaces"* (`arXiv:0705.2526`) — Background prior-work reference surfaced in litsearch.
- **S. J. Dilworth and B. Randrianantoanina**, *"On an isomorphic Banach-Mazur rotation problem and maximal norms in Banach spaces"* (`arXiv:1310.7139`) — Background prior-work reference surfaced in litsearch. Published/alternate record: doi:10.1016/j.jfa.2014.11.021.
- **Sheldon Dantas, Sun Kwang Kim, Han Ju Lee, and Martin Mazzitelli**, *"On various types of density of numerical radius attaining operators"* (`arXiv:2010.00280`) — Background prior-work reference surfaced in litsearch.
- **Félix Cabello Sánchez, Valentin Ferenczi, and Beata Randrianantoanina** (2022), *"On Mazur rotations problem and its multidimensional versions"* (`arXiv:2012.08344`) — Background prior-work reference (2022) surfaced in bib, litsearch. Published/alternate record: doi:10.1007/s40863-021-00234-3.
- **Félix Cabello Sánchez** (2023), *"Wheeling around Mazur rotations problem"* (`arXiv:2109.01906`) — Background prior-work reference (2023) surfaced in bib, litsearch. Published/alternate record: doi:10.1090/tran/8829.
- **Félix Cabello Sánchez and Javier Cabello Sánchez**, *"Dynamics of the semigroup of contractive automorphisms of Banach spaces"* (`arXiv:2209.04652`) — Background prior-work reference surfaced in litsearch. Published/alternate record: doi:10.1016/j.jmaa.2023.127233.
- **Subhadip Pal, Saikat Roy, and Debmalya Sain**, *"A characterization of Banach spaces with numerical index one"* (`arXiv:2604.03690`) — Background prior-work reference surfaced in litsearch.
- **Julio Becerra Guerrero and Ángel Rodríguez-Palacios** (2002), *"Transitivity of the norm on Banach spaces"* (Extracta Math. 17 (2002), no. 1, 1-58) — Background prior-work reference (2002) surfaced in bib.
- **Haskell Rosenthal**, *"The Lie algebra of a Banach space"* (`doi:10.1007/bfb0074702`) — Background prior-work reference surfaced in litsearch.
- **Ivar Ekeland** (1974), *"On the variational principle"* (`doi:10.1016/0022-247x(74)90025-0`) — Ekeland.lean states and proves a form of Ekeland's variational principle without a bound on the distance from the starting point: for a lower semicontinuous real function f bounded below on a complete metric space, a point x0 and eps > 0, there is a point x with f(x) <= f(x0) such that f(x) < f(y) + eps dist(x, y) for every y != x (exists_ekeland_strict; exists_ekeland is the non-strict form). It is a step in the proof of claimA. The original article was not read.
- **Haskell Rosenthal** (1986), *"Functional Hilbertian sums"* (`doi:10.2140/pjm.1986.124.417`) — Background prior-work reference (1986) surfaced in bib, litsearch.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel checks (`lake build`, `UniformlyConvexSpacesSecondIndexOneHilbert/Verify.lean`, and local specification comparisons recorded in `UniformlyConvexSpacesSecondIndexOneHilbert/receipt.json`) have been run; independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
