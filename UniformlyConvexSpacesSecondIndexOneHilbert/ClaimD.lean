/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformlyConvexSpacesSecondIndexOneHilbert.Reformulations
public import Mathlib.Tactic.FinCases

/-! Claim D (KLMM Example 2.2): on `ℓ∞²`, here `Fin 2 → ℝ` with the sup norm, every operator
has `v(T) = ‖T‖`, so `n = n' = 1`, while the norm does not come from an inner product. The
states `(x, x i • proj i)` with `x = (1, 1)` and `x = (1, -1)` bound each row sum of `T` by
`v(T)`, and `(1, 0)`, `(0, 1)`, `(1, 1)`, `(1, -1)` violate the parallelogram law. -/

public section

namespace UniformlyConvexSpacesSecondIndexOneHilbert

/-- A vector of `ℓ∞²` whose coordinates have absolute value at most `1`, one of them `1`,
has norm `1`. -/
theorem linfty2_norm_eq_one {x : Fin 2 → ℝ} (hle : ∀ j, |x j| ≤ 1) {i : Fin 2}
    (hi : |x i| = 1) : ‖x‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact hle j
  · have h := norm_le_pi_norm x i
    rwa [Real.norm_eq_abs, hi] at h

/-- A coordinate functional of `ℓ∞²` has norm `1`. -/
theorem norm_proj_linfty2 (i : Fin 2) :
    ‖(ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ)‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_) ?_
  · rw [one_mul, ContinuousLinearMap.proj_apply]
    exact norm_le_pi_norm x i
  · have h := (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).le_opNorm (fun _ => 1)
    simp only [ContinuousLinearMap.proj_apply, pi_norm_const, norm_one, mul_one] at h
    exact h

/-- If every coordinate of `x` is `±1`, then `(x, x i • proj i)` is a state of `ℓ∞²`. -/
theorem isState_linfty2 {x : Fin 2 → ℝ} (hx : ∀ j, |x j| = 1) (i : Fin 2) :
    IsState x (x i • (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ)) := by
  refine ⟨linfty2_norm_eq_one (fun j => (hx j).le) (hx i), ?_, ?_⟩
  · rw [norm_smul, norm_proj_linfty2, mul_one, Real.norm_eq_abs, hx i]
  · rw [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, ← sq,
      ← sq_abs, hx i, one_pow]

/-- If every coordinate of `x` is `±1`, then each coordinate of `T x` is at most `v(T)`. -/
theorem abs_apply_le_numericalRadius_linfty2 (T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))
    {x : Fin 2 → ℝ} (hx : ∀ j, |x j| = 1) (i : Fin 2) : |T x i| ≤ numericalRadius T := by
  have h := le_numericalRadius T (isState_linfty2 hx i)
  rwa [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, abs_mul,
    hx i, one_mul] at h

/-- `|(p + q) / 2| + |(p - q) / 2| = max (|p|, |q|)`, used as an upper bound. -/
theorem abs_half_add_abs_half_sub_le {p q M : ℝ} (hp : |p| ≤ M) (hq : |q| ≤ M) :
    |(p + q) / 2| + |(p - q) / 2| ≤ M := by
  rw [abs_le] at hp hq
  rcases abs_cases ((p + q) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;>
    rcases abs_cases ((p - q) / 2) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h, h'] <;> linarith

/-- On `ℓ∞²`, `‖T‖ ≤ v(T)`: write `y = a • (1, 1) + b • (1, -1)` with `|a| + |b| = ‖y‖`. -/
theorem norm_le_numericalRadius_linfty2 (T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
    ‖T‖ ≤ numericalRadius T := by
  have hv := numericalRadius_nonneg T
  have hu : ∀ j, |(![1, 1] : Fin 2 → ℝ) j| = 1 := by
    intro j
    fin_cases j <;> simp
  have hw : ∀ j, |(![1, -1] : Fin 2 → ℝ) j| = 1 := by
    intro j
    fin_cases j <;> simp
  refine T.opNorm_le_bound hv fun y => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hv (norm_nonneg y))).2 fun i => ?_
  have hy : y = ((y 0 + y 1) / 2) • (![1, 1] : Fin 2 → ℝ) +
      ((y 0 - y 1) / 2) • (![1, -1] : Fin 2 → ℝ) := by
    funext j
    fin_cases j <;> simp <;> ring
  have hTy : T y = ((y 0 + y 1) / 2) • T ![1, 1] + ((y 0 - y 1) / 2) • T ![1, -1] := by
    rw [← map_smul, ← map_smul, ← map_add, ← hy]
  have h0 : |y 0| ≤ ‖y‖ := by
    have h := norm_le_pi_norm y 0
    rwa [Real.norm_eq_abs] at h
  have h1 : |y 1| ≤ ‖y‖ := by
    have h := norm_le_pi_norm y 1
    rwa [Real.norm_eq_abs] at h
  have hab := abs_half_add_abs_half_sub_le h0 h1
  rw [hTy, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Real.norm_eq_abs]
  calc |(y 0 + y 1) / 2 * T ![1, 1] i + (y 0 - y 1) / 2 * T ![1, -1] i|
      ≤ |(y 0 + y 1) / 2| * |T ![1, 1] i| + |(y 0 - y 1) / 2| * |T ![1, -1] i| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ |(y 0 + y 1) / 2| * numericalRadius T + |(y 0 - y 1) / 2| * numericalRadius T :=
        add_le_add
          (mul_le_mul_of_nonneg_left (abs_apply_le_numericalRadius_linfty2 T hu i)
            (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (abs_apply_le_numericalRadius_linfty2 T hw i)
            (abs_nonneg _))
    _ = (|(y 0 + y 1) / 2| + |(y 0 - y 1) / 2|) * numericalRadius T := by ring
    _ ≤ ‖y‖ * numericalRadius T := mul_le_mul_of_nonneg_right hab hv
    _ = numericalRadius T * ‖y‖ := mul_comm _ _

/-- On `ℓ∞²`, `v(T) = ‖T‖` for every operator `T`. -/
theorem numericalRadius_eq_norm_linfty2 (T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
    numericalRadius T = ‖T‖ :=
  le_antisymm (numericalRadius_le_norm T) (norm_le_numericalRadius_linfty2 T)

/-- On `ℓ∞²`, `Z(X) = {0}`. -/
theorem skewHermitian_linfty2 : skewHermitian (Fin 2 → ℝ) = {0} := by
  ext S
  rw [Set.mem_singleton_iff, ← norm_eq_zero]
  show numericalRadius S = 0 ↔ ‖S‖ = 0
  rw [numericalRadius_eq_norm_linfty2]

/-- On `ℓ∞²`, `v(T) = dist(T, Z(X))` for every operator `T`. -/
theorem numericalRadius_eq_infDist_linfty2 (T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
    numericalRadius T = Metric.infDist T (skewHermitian (Fin 2 → ℝ)) := by
  rw [skewHermitian_linfty2, Metric.infDist_singleton, dist_zero_right,
    numericalRadius_eq_norm_linfty2]

/-- `n(ℓ∞²) = 1`. -/
theorem numericalIndex_linfty2 : numericalIndex (Fin 2 → ℝ) = 1 := by
  have hs : {r : ℝ | ∃ T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ), ‖T‖ = 1 ∧ r = numericalRadius T} =
      {1} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, numericalRadius_eq_norm_linfty2]
    constructor
    · rintro ⟨T, hT, rfl⟩
      exact hT
    · rintro rfl
      exact ⟨ContinuousLinearMap.id ℝ _, ContinuousLinearMap.norm_id,
        ContinuousLinearMap.norm_id.symm⟩
  unfold numericalIndex
  rw [hs, csInf_singleton]

/-- `n'(ℓ∞²) = 1`. -/
theorem secondNumericalIndex_linfty2 : secondNumericalIndex (Fin 2 → ℝ) = 1 :=
  secondNumericalIndex_eq_one_iff.mpr numericalRadius_eq_infDist_linfty2

/-- The sup norm of `ℓ∞²` does not come from an inner product: `(1, 0)`, `(0, 1)`, `(1, 1)`
and `(1, -1)` all have norm `1`, against the parallelogram law. -/
theorem not_normFromInnerProduct_linfty2 : ¬ NormFromInnerProduct (Fin 2 → ℝ) := by
  rintro ⟨B, -, hn⟩
  have n1 : ∀ x : Fin 2 → ℝ, (∀ j, |x j| ≤ 1) → ∀ i, |x i| = 1 → B x x = 1 :=
    fun x hle i hi => by rw [← hn, linfty2_norm_eq_one hle hi, one_pow]
  have e0 := n1 ![1, 0] (by intro j; fin_cases j <;> simp) 0 (by simp)
  have e1 := n1 ![0, 1] (by intro j; fin_cases j <;> simp) 1 (by simp)
  have ep := n1 (![1, 0] + ![0, 1]) (by intro j; fin_cases j <;> simp) 0 (by simp)
  have em := n1 (![1, 0] - ![0, 1]) (by intro j; fin_cases j <;> simp) 0 (by simp)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at ep em
  linarith

/-- Claim D: `ℓ∞²` has `n = n' = 1` and its norm is not from an inner product. -/
theorem claimD_holds : numericalIndex (Fin 2 → ℝ) = 1 ∧ secondNumericalIndex (Fin 2 → ℝ) = 1 ∧
    ¬ NormFromInnerProduct (Fin 2 → ℝ) :=
  ⟨numericalIndex_linfty2, secondNumericalIndex_linfty2, not_normFromInnerProduct_linfty2⟩

end UniformlyConvexSpacesSecondIndexOneHilbert
