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

- **S. K. Kim, H. J. Lee, M. Martín, and J. Merí** (2016), *"On a second numerical index for Banach spaces"* (`https://arxiv.org/abs/1604.06198`) (`arXiv:1604.06198v1`) — claimD formalizes the value n(l_inf^2) = 1 of Example 2.2 (n(l_inf^2) = 1, n(l_p^2) > 0 for 1 < p < infinity, p != 2; n(l_2^2) = 0), and n'(l_inf^2) = 1, which follows from it; the other values are outside claimD. Hilbert.lean separately proves n(l_2^2) = 0 for the real Euclidean plane modeled by ℂ (numericalIndex_complex). secondNumericalIndex_of_inner formalizes Theorem 3.3 (n'(H) = 1) for nonzero real Hilbert spaces H. secondNumericalIndex_dual formalizes Corollary 6.4 (n'(X*) = n'(X) for reflexive X) for real spaces, a step in the proof of claimB. The paper also poses Problem 10.5, which claimA and claimB answer for uniformly convex and for uniformly smooth real Banach spaces of dimension at least 2, supplies the definitions of v, Z(X), n(X), n'(X) (pp. 1-2, including n'=n when Z={0}), and settles dimension two (Example 5.11), which is context only. Published/alternate record: https://doi.org/10.1017/prm.2018.75.
- **Miguel Martín, Javier Merí, and Ángel Rodríguez-Palacios** (2004), *"Finite-dimensional Banach spaces with numerical index zero"* (`https://doi.org/10.1512/iumj.2004.53.2447`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). finite-dimensional spaces with n(X) = 0 and Corollary 2.7 (dim Z(X) <= d(d-1)/2 with equality exactly for Euclidean spaces).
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
- **Related predecessor formalization:** Adapts basic state, numerical-radius, and isometry lemmas from the earlier finite-dimensional KLMM Problem 10.5 Lean 4 library (`klmm105-lean`, revision `0590afe`; https://mathdiscoveries.org/results/finite-dim-spaces-with-index-zero-and-second-index-one), generalizing `Isometry.lean` from `[FiniteDimensional ℝ X]` to `[CompleteSpace X]` in `Iso.lean`.

## Notes on the Sealed Search Log

The sealed P3 search log of this finding (`prior-work/p3/searchlog.md`) is preserved untouched. Three points need clarification across four passages in the log:

- **Row C3 (line 97) and the Wojtyński summary (lines 169–171):** Both state as definite that the error in Wojtyński's 1974 proof was detected in Odyniec and Lewicki, *Minimal projections in Banach spaces* (LNM 1449, 1990), Note 1 on p. 152. Cabello Sánchez (arXiv:2109.01906, Section 4) says only that it "seems to have been detected" there; that note itself was not read.
- **Deduction 6 (lines 206–207):** Cabello Sánchez's Proposition 1.3 (arXiv:2109.01906) concerns isometries T of L_p(μ), 1 ≤ p < ∞, p ≠ 2, different from the identity: for those, ‖T − I‖ > √2. The identity has ‖I − I‖ = 0, so the log's paraphrase "isometries of L_p have norm(T - I) > sqrt 2" holds only for isometries other than the identity. The conclusion drawn there, that these nonseparable L_p spaces are not micro-transitive, is unaffected.
- **zbMATH line (line 292):** It says 9 of 21 zbMATH queries failed. The log's Searches table records 15 zbMATH queries (lines 61–71 and 85–88), of which 7 returned errors: HTTP 502 at lines 68, 71, 85, 86 and 88, and HTTP 404 (no match) at lines 63 and 66. The 18 zbMATH searches of the earlier log that this one carries forward (line 126) are counted separately.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel checks (`lake build`, `UniformlyConvexSpacesSecondIndexOneHilbert/Verify.lean`, and local specification comparisons recorded in `UniformlyConvexSpacesSecondIndexOneHilbert/receipt.json`) have been run; independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
