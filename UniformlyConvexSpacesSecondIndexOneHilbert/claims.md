# Lean-facing claims: uniformly convex or uniformly smooth real Banach spaces with second numerical index one are Hilbert

Target `UniformlyConvexSpacesSecondIndexOneHilbert`; frozen statements in
`UniformlyConvexSpacesSecondIndexOneHilbert/Spec.lean` (sha256
`81d34d9969a775ba27bc33756048f7658a73a37147654d5e63375d22b42850f3`, re-frozen at
`7bace6d` / lab `main` `8bbc607`), 4 theorems.

Scope ceiling: settles KLMM Problem 10.5 (Problem 9.5 in the 2017 revision,
arXiv:1604.06198) affirmatively inside the class of uniformly convex real Banach
spaces and inside the class of uniformly smooth real Banach spaces, any
dimension `>= 2`, without assuming `n(X) = 0`. Problem 10.5 in full generality
stays open. The `l_inf^2` boundary (D) appears whenever (A) is stated.

## Source

The informal statements are quoted verbatim, line breaks aside, from
`object/theorem.md` (sha256
`1c1a0403a1ca972f4e2e564ed21bb95b83061d1a776196d0290ffdbadf9056ae`).

## Claims with a Spec theorem

| claim_id | is_main | informal_statement (verbatim) | Spec theorem |
|---|---|---|---|
| C1 | true | "Let X be uniformly convex, dim X >= 2, n'(X) = 1. Then X is a Hilbert space. Neither smoothness of X nor n(X) = 0 is assumed." | `claimA` |
| C2 | true | "Let X be uniformly smooth, dim X >= 2, n'(X) = 1. Then X is a Hilbert space." | `claimB` |
| C3 | true | "Let X be uniformly convex and smooth and g a surjective linear isometry of X. If v(T) = dist(T, Z(X)) for both T = 3I + g - g^{-1} and T = 3I + g^{-1} - g, then g - g^{-1} is in Z(X)." | `claimC` |
| C4 | true | "In (A), uniform convexity cannot be deleted without adding n(X) = 0: X = l_inf^2 has n'(X) = 1 and is not a Hilbert space. **Cited** from KLMM Example 2.2 (n(l_inf^2) = 1, hence Z = 0 and n' = n = 1), not newly proved." | `claimD` |

Every Spec theorem name above is in the namespace
`UniformlyConvexSpacesSecondIndexOneHilbert`. All four claims are proved in
pure-kernel Lean 4 with zero external hypotheses (including Ekeland's variational
principle, Milman–Pettis, uniform smoothness ⟹ dual uniform convexity, KLMM
Corollary 6.4, and KLMM Example 2.2 for `ℓ∞²`).

### How the Spec reads each definition and open interpretation calls

- Real Banach spaces: all spaces carry `[NormedAddCommGroup X] [NormedSpace ℝ X]`,
  and claims (A), (B), (C) carry `[CompleteSpace X]` per the standing convention
  "All Banach spaces are real."
- `dim X >= 2`: formalized as `2 ≤ Module.rank ℝ X` (cardinal Hamel dimension,
  covering both finite dimensions `≥ 2` and all infinite dimensions).
- Uniform convexity: Mathlib's `UniformConvexSpace X` (sphere form); equivalence
  with `theorem.md`'s closed-ball midpoint form is proved in `ReadingCalls.lean`
  (`uniformConvexSpace_iff_ball`).
- Uniform smoothness: `UniformlySmooth X` is uniform Fréchet differentiability
  of the norm on the unit sphere (`∃ D : X → StrongDual ℝ X`, uniform `ε`–`δ`
  remainder bound); implication to the modulus-of-smoothness form is proved in
  `Sanity.lean` (`UniformlySmooth.modulus`).
- Smoothness: `Smooth X` is uniqueness of the supporting state functional at
  every unit vector.
- Hilbert space: `NormFromInnerProduct X` (`∃ B : LinearMap.BilinForm ℝ X`,
  symmetric, `∀ x, ‖x‖ ^ 2 = B x x`), paired with `[CompleteSpace X]`;
  equivalence with `Nonempty (InnerProductSpace ℝ X)` is proved via the
  parallelogram law and `InnerProductSpace.ofNorm` in `SpecEquiv.lean`.
- Claim (C) carries no dimension bound (matching `theorem.md`; trivial for
  `dim X ≤ 1`).
- Claim (D) states `numericalIndex (Fin 2 → ℝ) = 1 ∧ secondNumericalIndex (Fin 2 → ℝ) = 1 ∧ ¬ NormFromInnerProduct (Fin 2 → ℝ)`
  on Mathlib's sup-norm `Fin 2 → ℝ` (`ℓ∞²`), capturing both the colon clause and
  the parenthetical `n(ℓ∞²) = 1` needed for "without adding n(X) = 0".
