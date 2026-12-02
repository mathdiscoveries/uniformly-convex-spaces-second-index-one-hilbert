/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformlyConvexSpacesSecondIndexOneHilbert.Defs
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! The dual of a uniformly smooth real normed space is uniformly convex (no completeness is
needed). For unit `x`, `y` and small `τ`, uniform smoothness at `y` gives
`‖y + τ • x‖ + ‖y - τ • x‖ ≤ 2 + ε τ / 2`, the derivative terms cancelling. Testing unit
functionals `f`, `g` with `ε ≤ ‖f - g‖` on `y ± τ • x`, where `y` nearly norms `f + g` and `x`
nearly norms `f - g`, yields `‖f + g‖ ≤ 2 - ε τ / 2`. -/

public section

namespace UniformlyConvexSpacesSecondIndexOneHilbert

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A functional on a nontrivial real space is nearly normed by a unit vector. -/
theorem exists_norm_eq_one_lt_apply [Nontrivial X] (h : StrongDual ℝ X) {η : ℝ} (hη : 0 < η) :
    ∃ y : X, ‖y‖ = 1 ∧ ‖h‖ - η < h y := by
  obtain ⟨y, hy, hr⟩ : ∃ y : X, ‖y‖ = 1 ∧ ‖h‖ - η < |h y| := by
    rcases le_or_gt 0 (‖h‖ - η) with h0 | h0
    · lift ‖h‖ - η to NNReal using h0 with r hr
      have hlt : r < ‖h‖₊ := by
        rw [← NNReal.coe_lt_coe, coe_nnnorm, hr]
        linarith
      obtain ⟨y, hy, hry⟩ := h.exists_nnnorm_eq_one_lt_apply_of_lt_opNNNorm hlt
      refine ⟨y, by rw [← coe_nnnorm, hy, NNReal.coe_one], ?_⟩
      rw [← NNReal.coe_lt_coe, coe_nnnorm, Real.norm_eq_abs] at hry
      exact hry
    · obtain ⟨y, hy⟩ := exists_norm_eq X zero_le_one
      exact ⟨y, hy, h0.trans_le (abs_nonneg _)⟩
  rcases le_or_gt 0 (h y) with hs | hs
  · exact ⟨y, hy, by rwa [abs_of_nonneg hs] at hr⟩
  · refine ⟨-y, by rwa [norm_neg], ?_⟩
    rw [map_neg]
    rwa [abs_of_neg hs] at hr

/-- The dual of a uniformly smooth space is uniformly convex. -/
theorem uniformConvexSpace_dual_of_uniformlySmooth (h : UniformlySmooth X) :
    UniformConvexSpace (StrongDual ℝ X) := by
  obtain ⟨D, hD⟩ := h
  refine ⟨fun ε hε => ?_⟩
  obtain ⟨δ₀, hδ₀, hs⟩ := hD (ε / 4) (by positivity)
  set τ := min δ₀ 1
  have hτ : 0 < τ := lt_min hδ₀ one_pos
  have hτ1 : τ ≤ 1 := min_le_right _ _
  have hsum : ∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 → ‖y + τ • x‖ + ‖y - τ • x‖ ≤ 2 + ε / 2 * τ := by
    intro x y hx hy
    have hτx : ‖τ • x‖ = τ := by rw [norm_smul, hx, Real.norm_of_nonneg hτ.le, mul_one]
    have h1 := hs y (τ • x) hy (hτx.le.trans (min_le_left _ _))
    have h2 := hs y (-(τ • x)) hy (by rw [norm_neg]; exact hτx.le.trans (min_le_left _ _))
    rw [norm_neg, hτx, hy, map_neg, ← sub_eq_add_neg] at h2
    rw [hτx, hy] at h1
    have := (abs_le.1 h1).2
    have := (abs_le.1 h2).2
    linarith
  refine ⟨ε / 2 * τ, by positivity, fun f hf g hg hfg => ?_⟩
  have : Nontrivial X := by
    by_contra hX
    rw [not_nontrivial_iff_subsingleton] at hX
    have : f = 0 := ContinuousLinearMap.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, zero_apply]
    simp [this] at hf
  have bound : ∀ (k : StrongDual ℝ X), ‖k‖ = 1 → ∀ z, k z ≤ ‖z‖ := fun k hk z => by
    have := k.le_opNorm z
    rw [hk, one_mul, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨y, hy, hy'⟩ := exists_norm_eq_one_lt_apply (f + g) (half_pos hη)
  obtain ⟨x, hx, hx'⟩ := exists_norm_eq_one_lt_apply (f - g) (half_pos hη)
  have hexp : f (y + τ • x) + g (y - τ • x) = (f + g) y + τ * (f - g) x := by
    simp only [map_add, map_sub, map_smul, smul_eq_mul, add_apply,
      sub_apply]
    ring
  have h1 := bound f hf (y + τ • x)
  have h2 := bound g hg (y - τ • x)
  have h3 := hsum x y hx hy
  have h4 := mul_lt_mul_of_pos_left hx' hτ
  have h5 := mul_le_mul_of_nonneg_left hfg hτ.le
  have h6 : τ * (η / 2) ≤ η / 2 := mul_le_of_le_one_left (half_pos hη).le hτ1
  nlinarith

end UniformlyConvexSpacesSecondIndexOneHilbert
