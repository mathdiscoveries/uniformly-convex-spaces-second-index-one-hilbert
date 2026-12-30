/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformlyConvexSpacesSecondIndexOneHilbert.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The isometries of `X`: the set `Iso(X) = {T | ‖T x‖ = ‖x‖ for all x}` of `L(X)` contains
the identity and is closed under composition and closed. For `S ∈ Z(X)` and complete `X` the
exponential `e^S` lies in `Iso(X)`, and is a surjective linear isometry with inverse `e^{-S}`.
Proof: a state `(z/‖z‖, f)` gives `f (S z) = 0`, so `‖z + S z‖ ≥ ‖z‖`; writing
`e^S = (e^{S/n})^n` with `‖e^{S/n} - 1 - S/n‖ ≤ ‖S‖² / n²` gives `‖e^S y‖ ≥ (1 - ‖S‖² / n) ‖y‖`
for every large `n`, and the same for `-S` gives the reverse. Copied, with the namespace
renamed and `[FiniteDimensional ℝ X]` replaced by `[CompleteSpace X]` (its only use was
completeness), from the finite-dimensional KLMM Problem 10.5 library (klmm105-lean 0590afe,
`Isometry.lean`). -/

@[expose] public section

namespace UniformlyConvexSpacesSecondIndexOneHilbert

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (X) in
/-- `Iso(X)`: the operators preserving the norm. -/
def isometries : Set (X →L[ℝ] X) := {T | ∀ x, ‖T x‖ = ‖x‖}

theorem one_mem_isometries : (1 : X →L[ℝ] X) ∈ isometries X := fun _ => rfl

theorem mul_mem_isometries {S T : X →L[ℝ] X} (hS : S ∈ isometries X)
    (hT : T ∈ isometries X) : S * T ∈ isometries X := fun x => by
  rw [ContinuousLinearMap.mul_apply, hS, hT]

theorem norm_le_one_of_mem_isometries {T : X →L[ℝ] X} (hT : T ∈ isometries X) : ‖T‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [hT, one_mul]

theorem isClosed_isometries : IsClosed (isometries X) := by
  have : isometries X = ⋂ x : X, {T : X →L[ℝ] X | ‖T x‖ = ‖x‖} := by
    ext T
    simp [isometries]
  rw [this]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_norm.comp (continuous_id.clm_apply continuous_const))
      continuous_const

/-- The second-order remainder of the exponential series. -/
theorem norm_exp_sub_one_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (x : 𝔸) (hx : ‖x‖ ≤ 1) : ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 := by
  have hA := (hasSum_nat_add_iff' 2).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x)
  have hR := (hasSum_nat_add_iff' 2).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖)
  have e1 : ∑ i ∈ Finset.range 2, ((Nat.factorial i : ℝ)⁻¹) • x ^ i = 1 + x := by
    simp [Finset.sum_range_succ]
  have e2 : ∑ i ∈ Finset.range 2, ((Nat.factorial i : ℝ)⁻¹) • ‖x‖ ^ i = 1 + ‖x‖ := by
    simp [Finset.sum_range_succ]
  rw [e1] at hA
  rw [e2] at hR
  have hb := hA.norm_le_of_bounded hR fun n => by
    rw [norm_smul, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' x (by omega)) (by positivity)
  rw [← Real.exp_eq_exp_ℝ] at hb
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := ‖x‖) (by rwa [abs_norm])
  rw [sub_sub]
  linarith [le_abs_self (Real.exp ‖x‖ - 1 - ‖x‖)]

/-- For `S ∈ Z(X)`, `‖z‖ ≤ ‖z + S z‖`: a state at `z` vanishes on `S z`. -/
theorem norm_le_norm_add_apply {S : X →L[ℝ] X} (hS : S ∈ skewHermitian X) (z : X) :
    ‖z‖ ≤ ‖z + S z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hp : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
  obtain ⟨f, hf, hfz⟩ := exists_dual_eq_one z hn
  have hst : IsState (‖z‖⁻¹ • z) f :=
    ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn], hf,
      by rw [map_smul, hfz, smul_eq_mul, inv_mul_cancel₀ hn]⟩
  have h0 : f (S z) = 0 := by
    have e := le_numericalRadius S hst
    rw [show numericalRadius S = 0 from hS, map_smul, map_smul, smul_eq_mul, abs_mul, abs_inv,
      abs_norm] at e
    exact abs_nonpos_iff.mp (le_of_mul_le_mul_left (by rw [mul_zero]; exact e) hp)
  calc ‖z‖ = f (z + S z) := by rw [map_add, h0, add_zero, hfz]
    _ ≤ |f (z + S z)| := le_abs_self _
    _ = ‖f (z + S z)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f‖ * ‖z + S z‖ := f.le_opNorm _
    _ = ‖z + S z‖ := by rw [hf, one_mul]

theorem norm_sub_norm_le_norm_add (a b : X) : ‖a‖ - ‖b‖ ≤ ‖a + b‖ := by
  have h := norm_add_le (a + b) (-b)
  rw [norm_neg, add_neg_cancel_right] at h
  linarith

/-- `‖e^S y‖ ≥ (1 - ‖S‖² / n) ‖y‖` for `S ∈ Z(X)` and every positive integer
`n ≥ ‖S‖`. -/
theorem norm_exp_apply_ge [CompleteSpace X] {S : X →L[ℝ] X} (hS : S ∈ skewHermitian X)
    (y : X) (n : ℕ) (hn : 0 < n) (hSn : ‖S‖ ≤ n) :
    (1 - ‖S‖ ^ 2 / n) * ‖y‖ ≤ ‖NormedSpace.exp S y‖ := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx : ‖(n : ℝ)⁻¹ • S‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_natCast]
    exact inv_mul_le_one_of_le₀ hSn hnR.le
  have hsq : ‖(n : ℝ)⁻¹ • S‖ ^ 2 = ‖S‖ ^ 2 / (n : ℝ) ^ 2 := by
    rw [norm_smul, norm_inv, Real.norm_natCast, mul_pow, inv_pow, div_eq_inv_mul]
  have hrem := (norm_exp_sub_one_sub_le _ hx).trans hsq.le
  have hq0 : 0 ≤ 1 - ‖S‖ ^ 2 / (n : ℝ) ^ 2 := by
    rw [sub_nonneg]
    exact div_le_one_of_le₀ (pow_le_pow_left₀ (norm_nonneg S) hSn 2) (by positivity)
  have hA : ∀ z : X, (1 - ‖S‖ ^ 2 / (n : ℝ) ^ 2) * ‖z‖ ≤
      ‖NormedSpace.exp ((n : ℝ)⁻¹ • S) z‖ := by
    intro z
    have h1 := norm_le_norm_add_apply (smul_mem_skewHermitian ((n : ℝ)⁻¹) hS) z
    have h2 : ‖(NormedSpace.exp ((n : ℝ)⁻¹ • S) - 1 - (n : ℝ)⁻¹ • S) z‖ ≤
        ‖S‖ ^ 2 / (n : ℝ) ^ 2 * ‖z‖ :=
      ((NormedSpace.exp ((n : ℝ)⁻¹ • S) - 1 - (n : ℝ)⁻¹ • S).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right hrem (norm_nonneg _))
    have e : NormedSpace.exp ((n : ℝ)⁻¹ • S) z = (z + ((n : ℝ)⁻¹ • S) z) +
        (NormedSpace.exp ((n : ℝ)⁻¹ • S) - 1 - (n : ℝ)⁻¹ • S) z := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.one_apply]
      abel
    have h3 := norm_sub_norm_le_norm_add (z + ((n : ℝ)⁻¹ • S) z)
      ((NormedSpace.exp ((n : ℝ)⁻¹ • S) - 1 - (n : ℝ)⁻¹ • S) z)
    rw [← e] at h3
    nlinarith
  have hpow : ∀ (k : ℕ) (z : X), (1 - ‖S‖ ^ 2 / (n : ℝ) ^ 2) ^ k * ‖z‖ ≤
      ‖(NormedSpace.exp ((n : ℝ)⁻¹ • S) ^ k) z‖ := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [pow_succ (1 - ‖S‖ ^ 2 / (n : ℝ) ^ 2) k,
        pow_succ (NormedSpace.exp ((n : ℝ)⁻¹ • S)) k, ContinuousLinearMap.mul_apply]
      calc (1 - ‖S‖ ^ 2 / (n : ℝ) ^ 2) ^ k * (1 - ‖S‖ ^ 2 / (n : ℝ) ^ 2) * ‖z‖
          = (1 - ‖S‖ ^ 2 / (n : ℝ) ^ 2) ^ k * ((1 - ‖S‖ ^ 2 / (n : ℝ) ^ 2) * ‖z‖) := by ring
        _ ≤ (1 - ‖S‖ ^ 2 / (n : ℝ) ^ 2) ^ k * ‖NormedSpace.exp ((n : ℝ)⁻¹ • S) z‖ :=
          mul_le_mul_of_nonneg_left (hA z) (pow_nonneg hq0 k)
        _ ≤ _ := ih _
  have hexp : NormedSpace.exp S = NormedSpace.exp ((n : ℝ)⁻¹ • S) ^ n := by
    let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ (X →L[ℝ] X)
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hnR.ne', one_smul]
  have hbern := one_add_mul_le_pow (a := -(‖S‖ ^ 2 / (n : ℝ) ^ 2)) (by linarith) n
  have hmul : (n : ℝ) * -(‖S‖ ^ 2 / (n : ℝ) ^ 2) = -(‖S‖ ^ 2 / n) := by
    field_simp
  rw [hmul, ← sub_eq_add_neg, ← sub_eq_add_neg] at hbern
  rw [hexp]
  exact (mul_le_mul_of_nonneg_right hbern (norm_nonneg y)).trans (hpow n y)

/-- For `S ∈ Z(X)`, `‖y‖ ≤ ‖e^S y‖`. -/
theorem norm_le_norm_exp_apply [CompleteSpace X] {S : X →L[ℝ] X}
    (hS : S ∈ skewHermitian X) (y : X) : ‖y‖ ≤ ‖NormedSpace.exp S y‖ := by
  by_contra hlt
  push_neg at hlt
  have hd : 0 < ‖y‖ - ‖NormedSpace.exp S y‖ := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt
    (max (max ‖S‖ 1) (‖S‖ ^ 2 * ‖y‖ / (‖y‖ - ‖NormedSpace.exp S y‖)))
  have h1 : (1 : ℝ) < n := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hn
  have hnR : (0 : ℝ) < n := zero_lt_one.trans h1
  have hS' : ‖S‖ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn.le
  have h3 : ‖S‖ ^ 2 * ‖y‖ / (‖y‖ - ‖NormedSpace.exp S y‖) < n :=
    lt_of_le_of_lt (le_max_right _ _) hn
  rw [div_lt_iff₀ hd] at h3
  have h4 := norm_exp_apply_ge hS y n (Nat.cast_pos.mp hnR) hS'
  have h5 : ‖S‖ ^ 2 / n * ‖y‖ < ‖y‖ - ‖NormedSpace.exp S y‖ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hnR]
    linarith
  nlinarith

/-- For `S ∈ Z(X)`, `e^S` is an isometry. -/
theorem exp_mem_isometries [CompleteSpace X] {S : X →L[ℝ] X}
    (hS : S ∈ skewHermitian X) : NormedSpace.exp S ∈ isometries X := fun y => by
  have hS' := smul_mem_skewHermitian (-1 : ℝ) hS
  rw [neg_one_smul] at hS'
  have h1 := norm_le_norm_exp_apply hS y
  have h2 := norm_le_norm_exp_apply hS' (NormedSpace.exp S y)
  have e : NormedSpace.exp (-S) * NormedSpace.exp S = 1 := by
    let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ (X →L[ℝ] X)
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl S)), neg_add_cancel,
      NormedSpace.exp_zero]
  rw [← ContinuousLinearMap.mul_apply, e, ContinuousLinearMap.one_apply] at h2
  exact le_antisymm h2 h1

theorem exp_neg_mul_exp [CompleteSpace X] (S : X →L[ℝ] X) :
    NormedSpace.exp (-S) * NormedSpace.exp S = 1 := by
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ (X →L[ℝ] X)
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl S)), neg_add_cancel,
    NormedSpace.exp_zero]

theorem exp_mul_exp_neg [CompleteSpace X] (S : X →L[ℝ] X) :
    NormedSpace.exp S * NormedSpace.exp (-S) = 1 := by
  simpa using exp_neg_mul_exp (-S)

/-- For `S ∈ Z(X)`, `e^S` as a surjective linear isometry, with inverse `e^{-S}`. -/
noncomputable def expIso [CompleteSpace X] {S : X →L[ℝ] X} (hS : S ∈ skewHermitian X) : X ≃ₗᵢ[ℝ] X where
  toFun y := (NormedSpace.exp S : X →L[ℝ] X) y
  invFun y := (NormedSpace.exp (-S) : X →L[ℝ] X) y
  map_add' := (NormedSpace.exp S).map_add
  map_smul' := (NormedSpace.exp S).map_smul
  left_inv y := by
    show ((NormedSpace.exp (-S) : X →L[ℝ] X) * NormedSpace.exp S) y = y
    rw [exp_neg_mul_exp]
    rfl
  right_inv y := by
    show ((NormedSpace.exp S : X →L[ℝ] X) * NormedSpace.exp (-S)) y = y
    rw [exp_mul_exp_neg]
    rfl
  norm_map' := exp_mem_isometries hS

@[simp] theorem expIso_apply [CompleteSpace X] {S : X →L[ℝ] X} (hS : S ∈ skewHermitian X)
    (y : X) : expIso hS y = NormedSpace.exp S y :=
  rfl

end UniformlyConvexSpacesSecondIndexOneHilbert
