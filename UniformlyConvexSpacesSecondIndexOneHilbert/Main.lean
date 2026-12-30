/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformlyConvexSpacesSecondIndexOneHilbert.Defs
import UniformlyConvexSpacesSecondIndexOneHilbert.ClaimA
import UniformlyConvexSpacesSecondIndexOneHilbert.ClaimB
import UniformlyConvexSpacesSecondIndexOneHilbert.ClaimC
import UniformlyConvexSpacesSecondIndexOneHilbert.ClaimD

set_option autoImplicit false

/-! The four headline statements of `Challenge.lean`, proved in pure-kernel Lean 4.
Only `Defs` is publicly imported so the elaborated signatures of `claimA`–`claimD` see the exact
same Mathlib instance environment as `Challenge.lean`. -/

public section

namespace UniformlyConvexSpacesSecondIndexOneHilbert
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- (A) `X` complete and uniformly convex, `dim X ≥ 2` and `n'(X) = 1`: `X` is a Hilbert space. -/
theorem claimA [CompleteSpace X] [UniformConvexSpace X] (hdim : 2 ≤ Module.rank ℝ X)
    (h : secondNumericalIndex X = 1) : NormFromInnerProduct X :=
  claimA_holds hdim h

/-- (B) `X` complete and uniformly smooth, `dim X ≥ 2` and `n'(X) = 1`: `X` is a Hilbert space. -/
theorem claimB [CompleteSpace X] (hus : UniformlySmooth X) (hdim : 2 ≤ Module.rank ℝ X)
    (h : secondNumericalIndex X = 1) : NormFromInnerProduct X :=
  claimB_holds hus hdim h

/-- (C) `X` complete, uniformly convex and smooth, `g` a surjective linear isometry of `X`:
if `v = dist(·, Z(X))` at `3I + g - g⁻¹` and at `3I + g⁻¹ - g`, then `g - g⁻¹ ∈ Z(X)`. -/
theorem claimC [CompleteSpace X] [UniformConvexSpace X] (hs : Smooth X) (g : X ≃ₗᵢ[ℝ] X)
    (h : ∀ T ∈ ({(3 : ℝ) • ContinuousLinearMap.id ℝ X + ((g : X →L[ℝ] X) - g.symm),
      (3 : ℝ) • ContinuousLinearMap.id ℝ X + ((g.symm : X →L[ℝ] X) - g)} : Set (X →L[ℝ] X)),
      numericalRadius T = Metric.infDist T (skewHermitian X)) :
    (g : X →L[ℝ] X) - g.symm ∈ skewHermitian X :=
  claimC_holds hs g h

/-- (D) `ℓ∞²` (`Fin 2 → ℝ`, sup norm) has `n = n' = 1`; its norm is not from an inner product. -/
theorem claimD : numericalIndex (Fin 2 → ℝ) = 1 ∧ secondNumericalIndex (Fin 2 → ℝ) = 1 ∧
    ¬ NormFromInnerProduct (Fin 2 → ℝ) :=
  claimD_holds

end UniformlyConvexSpacesSecondIndexOneHilbert
