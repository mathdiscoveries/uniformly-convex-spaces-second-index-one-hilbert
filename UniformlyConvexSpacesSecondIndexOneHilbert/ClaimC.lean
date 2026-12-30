/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformlyConvexSpacesSecondIndexOneHilbert.Basic
public import UniformlyConvexSpacesSecondIndexOneHilbert.Iso
public import UniformlyConvexSpacesSecondIndexOneHilbert.UCTools
public import UniformlyConvexSpacesSecondIndexOneHilbert.Bessel
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue

/-! Claim (C): for a surjective linear isometry `g` of a complete uniformly convex smooth
space, if `v = dist(·, Z(X))` at `3I + (g - g⁻¹)` and at `3I + (g⁻¹ - g)`, then
`g - g⁻¹ ∈ Z(X)`. The theorem assumes smoothness, but the proof does not use it.

For a unit `u` of `L(X)` whose integer powers are isometries put `A = u - u⁻¹`,
`T = 3I + A`, `q = v(T)` and `M = q - 3`, so that `f (A x) ≤ M` for every state. If there are no
states (in particular, when `X` is the zero space), the statewise bound `f (A x) ≤ 0` is vacuous
and `A ∈ Z(X)` is immediate. Otherwise, arguing by contradiction, suppose some state `(x₀, f₀)`
satisfies `f₀ (A x₀) > 0`; then `M > 0`, and when `v(T) = dist(T, Z(X))`, uniform convexity gives
for every `ε > 0` some `S ∈ Z(X)` and a unit vector `x` with `‖(A - M - S) (u^k x)‖ ≤ ε` for
every `k : ℤ` (`exists_orbit_near`). Bessel's expansion `e^{sA} = ∑ c_k(s) u^k` carries this to
`‖(L - S) e^{sL} x‖ ≤ e^{4s} ε` for `L = A - M`, and Duhamel's formula with the isometries `e^{rS}`
gives `‖e^{tL} x - e^{tS} x‖ ≤ t e^{4t} ε`. Hence `e^{tM} ≤ ‖e^{tA}‖` for every `t ≥ 0`, which
contradicts `M > 0` by the linear growth bound of `Bessel.lean`. Thus `M ≤ 0`, and applying both
signs gives `v(g - g⁻¹) = 0`. -/

public section

namespace UniformlyConvexSpacesSecondIndexOneHilbert

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ### Units whose powers are isometries -/

/-- Integer powers of a unit `u` with `u` and `u⁻¹` isometries are isometries. -/
theorem zpow_mem_isometries {u : (X →L[ℝ] X)ˣ} (hu : (u : X →L[ℝ] X) ∈ isometries X)
    (hu' : ((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) ∈ isometries X) (k : ℤ) :
    ((u ^ k : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) ∈ isometries X := by
  have hpow : ∀ v : (X →L[ℝ] X)ˣ, (v : X →L[ℝ] X) ∈ isometries X →
      ∀ n : ℕ, ((v ^ n : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) ∈ isometries X := by
    intro v hv n
    induction n with
    | zero => rw [pow_zero, Units.val_one]; exact one_mem_isometries
    | succ n ih => rw [pow_succ, Units.val_mul]; exact mul_mem_isometries ih hv
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow u hu n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hpow u⁻¹ hu' (n + 1)

/-- A state moved by a unit `w` with `w`, `w⁻¹` isometries: `(w x, f ∘ w⁻¹)`. -/
theorem isState_unit {w : (X →L[ℝ] X)ˣ} (hw : (w : X →L[ℝ] X) ∈ isometries X)
    (hw' : ((w⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) ∈ isometries X) {x : X}
    {f : StrongDual ℝ X} (h : IsState x f) :
    IsState ((w : X →L[ℝ] X) x) (f.comp ((w⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X)) := by
  have hinv : ((w⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) ((w : X →L[ℝ] X) x) = x := by
    rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
  have hval : (f.comp ((w⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X)) ((w : X →L[ℝ] X) x) = 1 := by
    rw [ContinuousLinearMap.comp_apply, hinv, h.2.2]
  have hy : ‖(w : X →L[ℝ] X) x‖ = 1 := by rw [hw x, h.1]
  refine ⟨hy, le_antisymm ?_ ?_, hval⟩
  · calc ‖f.comp ((w⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X)‖
        ≤ ‖f‖ * ‖((w⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 :=
        mul_le_mul h.2.1.le (norm_le_one_of_mem_isometries hw') (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have e := (f.comp ((w⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X)).le_opNorm ((w : X →L[ℝ] X) x)
    rwa [hval, hy, mul_one, norm_one] at e

/-- `u - u⁻¹` commutes with every integer power of `u`. -/
theorem commute_sub_inv_zpow (u : (X →L[ℝ] X)ˣ) (k : ℤ) :
    Commute ((u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X)) ((u ^ k : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) :=
  ((Commute.refl (u : X →L[ℝ] X)).sub_left
    (Commute.refl (u : X →L[ℝ] X)).units_inv_left).units_zpow_right k

/-! ### State values of `3I + A` -/

theorem state_apply_three_add (A : X →L[ℝ] X) {x : X} {f : StrongDual ℝ X}
    (h : IsState x f) :
    f (((3 : ℝ) • ContinuousLinearMap.id ℝ X + A) x) = 3 + f (A x) := by
  rw [add_apply, map_add, smul_apply, map_smul,
    ContinuousLinearMap.id_apply, h.2.2, smul_eq_mul, mul_one]

/-- `|f ((u - u⁻¹) x)| ≤ 2` at a state when `u` and `u⁻¹` are isometries. -/
theorem abs_state_apply_sub_inv_le {u : (X →L[ℝ] X)ˣ}
    (hu : ∀ k : ℤ, ((u ^ k : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) ∈ isometries X) {x : X}
    {f : StrongDual ℝ X} (h : IsState x f) : |f (((u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X)) x)| ≤ 2 := by
  have h1 : ‖(u : X →L[ℝ] X)‖ ≤ 1 := by
    have := norm_le_one_of_mem_isometries (hu 1)
    rwa [zpow_one] at this
  have h2 : ‖((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X)‖ ≤ 1 := by
    have := norm_le_one_of_mem_isometries (hu (-1))
    rwa [zpow_neg_one] at this
  refine (state_apply_le _ h).trans ?_
  calc ‖(u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X)‖ ≤
        ‖(u : X →L[ℝ] X)‖ + ‖((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X)‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith

/-! ### The uniform estimate along the orbit -/

/-- One step of the orbit estimate, for a unit `w` commuting with `A`. -/
theorem norm_orbit_step_le {A S : X →L[ℝ] X} (hS : S ∈ skewHermitian X) {q δ η ε : ℝ}
    (hq : 1 ≤ q) (hδ : 0 < δ) (hδη : 2 * δ ≤ η)
    (hTS : ‖(3 : ℝ) • ContinuousLinearMap.id ℝ X + A - S‖ < q + δ)
    (hclose : ∀ f : StrongDual ℝ X, ‖f‖ ≤ 1 → ∀ u v : X, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      1 - η < f u → 1 - η < f v → ‖u - v‖ < ε)
    {w : (X →L[ℝ] X)ˣ} (hw : (w : X →L[ℝ] X) ∈ isometries X)
    (hw' : ((w⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) ∈ isometries X)
    (hcomm : Commute A (w : X →L[ℝ] X)) {x : X} {f : StrongDual ℝ X} (hxf : IsState x f)
    (hfx : q - 3 - δ < f (A x)) :
    ‖(A - (q - 3) • (1 : X →L[ℝ] X) - S) ((w : X →L[ℝ] X) x)‖ ≤ (q + δ) * ε + δ := by
  set y : X := (w : X →L[ℝ] X) x with hy_def
  set h : StrongDual ℝ X := f.comp ((w⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) with hh_def
  have hst : IsState y h := isState_unit hw hw' hxf
  have hAy : h (A y) = f (A x) := by
    show f (((w⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) (A ((w : X →L[ℝ] X) x))) = f (A x)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, mul_assoc, hcomm.eq, ← mul_assoc,
      Units.inv_mul, one_mul]
  have hSy : h (S y) = 0 :=
    abs_nonpos_iff.mp ((le_numericalRadius S hst).trans_eq hS)
  have hqδ : 0 < q + δ := by linarith
  set v : X := (q + δ)⁻¹ • (((3 : ℝ) • ContinuousLinearMap.id ℝ X + A - S) y) with hv_def
  have hv1 : ‖v‖ ≤ 1 := by
    rw [hv_def, norm_smul, norm_inv, Real.norm_of_nonneg hqδ.le]
    have e := (((3 : ℝ) • ContinuousLinearMap.id ℝ X + A - S)).le_opNorm y
    rw [hst.1, mul_one] at e
    rw [inv_mul_le_iff₀ hqδ, mul_one]
    linarith
  have hhv : 1 - η < h v := by
    have e : h v = (q + δ)⁻¹ * (3 + f (A x)) := by
      rw [hv_def, map_smul, sub_apply, map_sub,
        state_apply_three_add A hst, hAy, hSy, sub_zero, smul_eq_mul]
    rw [e]
    have h1 : 1 - η ≤ (q + δ)⁻¹ * (q - δ) := by
      rw [le_inv_mul_iff₀ hqδ]
      nlinarith
    have h2 : (q + δ)⁻¹ * (q - δ) < (q + δ)⁻¹ * (3 + f (A x)) :=
      mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hqδ)
    linarith
  have hcl : ‖v - y‖ < ε :=
    hclose h hst.2.1.le v y hv1 hst.1.le hhv (by rw [hst.2.2]; linarith)
  have heq : (A - (q - 3) • (1 : X →L[ℝ] X) - S) y = (q + δ) • (v - y) + δ • y := by
    rw [hv_def, smul_sub, smul_smul, mul_inv_cancel₀ hqδ.ne', one_smul]
    simp only [sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      one_apply_eq_self]
    module
  rw [heq]
  calc ‖(q + δ) • (v - y) + δ • y‖ ≤ ‖(q + δ) • (v - y)‖ + ‖δ • y‖ := norm_add_le _ _
    _ = (q + δ) * ‖v - y‖ + δ * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hqδ.le, Real.norm_of_nonneg hδ.le]
    _ ≤ (q + δ) * ε + δ := by
        rw [hst.1, mul_one]
        linarith [mul_le_mul_of_nonneg_left hcl.le hqδ.le]

/-- **Uniform estimate.** If `v(T) = dist(T, Z(X))` for `T = 3I + (u - u⁻¹)` and `X` has a
state, then for every `ε > 0` there are `S ∈ Z(X)` and a unit vector `x` with
`‖(u - u⁻¹ - M - S) (u^k x)‖ ≤ ε` for every `k : ℤ`, where `M = v(T) - 3`. -/
theorem exists_orbit_near [UniformConvexSpace X] (u : (X →L[ℝ] X)ˣ)
    (hu : ∀ k : ℤ, ((u ^ k : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) ∈ isometries X)
    (h : numericalRadius ((3 : ℝ) • ContinuousLinearMap.id ℝ X + ((u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X))) =
      Metric.infDist ((3 : ℝ) • ContinuousLinearMap.id ℝ X + ((u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X)))
        (skewHermitian X))
    (hst : ∃ (x : X) (f : StrongDual ℝ X), IsState x f) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ∈ skewHermitian X, ∃ x : X, ‖x‖ = 1 ∧ ∀ k : ℤ,
      ‖((u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X) - (numericalRadius ((3 : ℝ) • ContinuousLinearMap.id ℝ X +
        ((u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X))) - 3) • (1 : X →L[ℝ] X) - S)
        (((u ^ k : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) x)‖ ≤ ε := by
  obtain ⟨x0, f0, h0⟩ := hst
  set A : X →L[ℝ] X := (u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X) with hA_def
  set T : X →L[ℝ] X := (3 : ℝ) • ContinuousLinearMap.id ℝ X + A with hT_def
  set q : ℝ := numericalRadius T with hq_def
  have hle : ∀ (x : X) (f : StrongDual ℝ X), IsState x f → f (A x) ≤ q - 3 := by
    intro x f hxf
    have e := le_numericalRadius T hxf
    rw [hT_def, state_apply_three_add A hxf] at e
    linarith [le_abs_self (3 + f (A x))]
  have hq1 : 1 ≤ q := by
    have e1 := hle x0 f0 h0
    have e2 := (abs_le.mp (abs_state_apply_sub_inv_le hu h0)).1
    linarith
  have hq5 : q ≤ 5 := by
    refine numericalRadius_le_of (by norm_num) fun x f hxf => ?_
    rw [state_apply_three_add A hxf]
    have e := abs_le.mp (abs_state_apply_sub_inv_le hu hxf)
    rw [abs_le]
    constructor <;> linarith [e.1, e.2]
  obtain ⟨η, hη, hclose⟩ := exists_close_of_apply_near_one (E := X) (show 0 < ε / 12 by positivity)
  set δ : ℝ := min (min (η / 2) (ε / 4)) 1 with hδ_def
  have hδ : 0 < δ := lt_min (lt_min (half_pos hη) (by positivity)) one_pos
  have hδη : 2 * δ ≤ η := by
    have : δ ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδε : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨S, hS, hTS⟩ := (Metric.infDist_lt_iff ⟨0, zero_mem_skewHermitian⟩).mp
    (show Metric.infDist T (skewHermitian X) < q + δ by rw [← h]; linarith)
  rw [dist_eq_norm] at hTS
  -- a state nearly attaining `M = q - 3`
  have hne : {r : ℝ | ∃ (x : X) (f : StrongDual ℝ X), IsState x f ∧ r = |f (T x)|}.Nonempty :=
    ⟨_, x0, f0, h0, rfl⟩
  obtain ⟨r, ⟨x, f, hxf, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne
    (show q - δ < numericalRadius T by linarith)
  have hfx : q - 3 - δ < f (A x) := by
    rw [state_apply_three_add A hxf] at hr
    have e := (abs_le.mp (abs_state_apply_sub_inv_le hu hxf)).1
    rw [abs_of_nonneg (by linarith)] at hr
    linarith
  refine ⟨S, hS, x, hxf.1, fun k => ?_⟩
  have hw' : (((u ^ k)⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) ∈ isometries X := by
    rw [← zpow_neg]; exact hu (-k)
  have e := norm_orbit_step_le hS hq1 hδ hδη hTS hclose (hu k) hw'
    (commute_sub_inv_zpow u k) hxf hfx
  refine e.trans ?_
  have hqδ : q + δ ≤ 6 := by linarith
  have : (q + δ) * (ε / 12) ≤ 6 * (ε / 12) :=
    mul_le_mul_of_nonneg_right hqδ (by positivity)
  linarith

/-! ### Exponentials -/

/-- `e^{s (A - M)} = e^{-s M} e^{s A}`. -/
theorem exp_smul_sub_smul_one [CompleteSpace X] (A : X →L[ℝ] X) (M s : ℝ) :
    NormedSpace.exp (s • (A - M • (1 : X →L[ℝ] X))) =
      Real.exp (-(s * M)) • NormedSpace.exp (s • A) := by
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ (X →L[ℝ] X)
  have hc : Commute (s • A) ((-(s * M)) • (1 : X →L[ℝ] X)) :=
    ((Commute.one_right A).smul_left s).smul_right _
  have e : s • (A - M • (1 : X →L[ℝ] X)) = s • A + (-(s * M)) • (1 : X →L[ℝ] X) := by
    rw [smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
  have e1 : NormedSpace.exp ((-(s * M)) • (1 : X →L[ℝ] X)) =
      Real.exp (-(s * M)) • (1 : X →L[ℝ] X) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ,
      NormedSpace.algebraMap_exp_comm]
  rw [e, NormedSpace.exp_add_of_commute hc, e1, mul_smul_comm, mul_one]

/-- Bessel's expansion carries a bound along the orbit to `e^{sA} x`:
`‖B (e^{s (u - u⁻¹)} x)‖ ≤ e^{4|s|} d` when `‖B (u^k x)‖ ≤ d` for every `k : ℤ`. -/
theorem norm_apply_exp_sub_inv_apply_le [CompleteSpace X] (u : (X →L[ℝ] X)ˣ)
    (B : X →L[ℝ] X) (x : X) {d : ℝ}
    (hd : ∀ k : ℤ, ‖B (((u ^ k : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) x)‖ ≤ d) (s : ℝ) :
    ‖B (NormedSpace.exp (s • ((u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X))) x)‖ ≤
      Real.exp (2 * |s|) * Real.exp (2 * |s|) * d := by
  have hsum := ((hasSum_besselCoeff_smul s u).mul_left B).mapL
    (ContinuousLinearMap.apply ℝ X x)
  have e := hsum.norm_le_of_bounded ((hasSum_besselMajorant s).mul_right d) fun k => by
    simp only [ContinuousLinearMap.apply_apply, mul_apply_eq_comp,
      smul_apply, map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_besselCoeff_le_majorant s k) (hd k) (norm_nonneg _)
      (besselMajorant_nonneg s k)
  simpa only [ContinuousLinearMap.apply_apply, mul_apply_eq_comp] using e

/-- **Duhamel's estimate.** For `S ∈ Z(X)`, if `‖(L - S) e^{sL} x‖ ≤ C` on `[0, t]`, then
`‖e^{tL} x - e^{tS} x‖ ≤ C t`: the derivative of `s ↦ e^{(t - s) S} e^{s L} x` is
`e^{(t - s) S} (L - S) e^{s L} x`, and `e^{(t - s) S}` is an isometry. -/
theorem norm_exp_apply_sub_exp_apply_le [CompleteSpace X] {L S : X →L[ℝ] X}
    (hS : S ∈ skewHermitian X) (x : X) {t C : ℝ} (ht : 0 ≤ t)
    (hC : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖(L - S) (NormedSpace.exp (s • L) x)‖ ≤ C) :
    ‖NormedSpace.exp (t • L) x - NormedSpace.exp (t • S) x‖ ≤ C * t := by
  set φ : ℝ → X := fun s => NormedSpace.exp ((t - s) • S) (NormedSpace.exp (s • L) x)
    with hφ
  have hderiv : ∀ s : ℝ, HasDerivAt φ
      (NormedSpace.exp ((t - s) • S) ((L - S) (NormedSpace.exp (s • L) x))) s := by
    intro s
    have hh : HasDerivAt (fun r : ℝ => t - r) (-1) s :=
      HasDerivAt.const_sub t (hasDerivAt_id' (x := s))
    have hg : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • S))
        (NormedSpace.exp ((t - s) • S) * S) ((fun r : ℝ => t - r) s) :=
      hasDerivAt_exp_smul_const S (t - s)
    have h1 : HasDerivAt (fun r : ℝ => NormedSpace.exp ((t - r) • S))
        ((-1 : ℝ) • (NormedSpace.exp ((t - s) • S) * S)) s :=
      HasDerivAt.scomp s hg hh
    have h2 : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • L) x)
        ((L * NormedSpace.exp (s • L)) x) s := by
      have := HasDerivAt.clm_apply (hasDerivAt_exp_smul_const' L s) (hasDerivAt_const s x)
      simpa only [map_zero, add_zero] using this
    convert HasDerivAt.clm_apply h1 h2 using 1
    simp only [mul_apply_eq_comp, sub_apply, map_sub, neg_smul, one_smul, neg_apply]
    abel
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) t,
      ‖NormedSpace.exp ((t - s) • S) ((L - S) (NormedSpace.exp (s • L) x))‖ ≤ C := by
    intro s hs
    rw [exp_mem_isometries (smul_mem_skewHermitian (t - s) hS)]
    exact hC s (Set.Ico_subset_Icc_self hs)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (a := 0) (b := t)
    (fun s _ => HasDerivAt.hasDerivWithinAt (hderiv s)) hbound t ⟨ht, le_rfl⟩
  simpa only [hφ, sub_self, zero_smul, NormedSpace.exp_zero, one_apply_eq_self,
    sub_zero] using hmv

/-- **Lower bound.** If the orbit estimate holds with `M ≥ 0`, then
`e^{tM} ≤ ‖e^{t (u - u⁻¹)}‖` for every `t ≥ 0`. -/
theorem exp_mul_le_norm_exp_of_orbit [CompleteSpace X] (u : (X →L[ℝ] X)ˣ) {M : ℝ}
    (hM : 0 ≤ M)
    (horb : ∀ ε > 0, ∃ S ∈ skewHermitian X, ∃ x : X, ‖x‖ = 1 ∧ ∀ k : ℤ,
      ‖((u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X) - M • (1 : X →L[ℝ] X) - S)
        (((u ^ k : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) x)‖ ≤ ε)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t * M) ≤ ‖NormedSpace.exp (t • ((u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X)))‖ := by
  set A : X →L[ℝ] X := (u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X) with hA_def
  set L : X →L[ℝ] X := A - M • (1 : X →L[ℝ] X) with hL_def
  set K : ℝ := Real.exp (2 * t) * Real.exp (2 * t) with hK_def
  have hK : 0 < K := by positivity
  have key : 1 ≤ Real.exp (-(t * M)) * ‖NormedSpace.exp (t • A)‖ := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hε' : 0 < ε / (K * t + 1) := by positivity
    obtain ⟨S, hS, x, hx, hk⟩ := horb (ε / (K * t + 1)) hε'
    have hC : ∀ s ∈ Set.Icc (0 : ℝ) t,
        ‖(L - S) (NormedSpace.exp (s • L) x)‖ ≤ K * (ε / (K * t + 1)) := by
      intro s hs
      rw [hL_def, exp_smul_sub_smul_one, smul_apply, map_smul, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 := norm_apply_exp_sub_inv_apply_le u (A - M • (1 : X →L[ℝ] X) - S) x hk s
      have h2 : Real.exp (-(s * M)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      have h3 : Real.exp (2 * |s|) * Real.exp (2 * |s|) ≤ K := by
        rw [abs_of_nonneg hs.1, hK_def]
        have : Real.exp (2 * s) ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith [hs.2])
        exact mul_le_mul this this (Real.exp_pos _).le (Real.exp_pos _).le
      calc Real.exp (-(s * M)) * ‖(A - M • (1 : X →L[ℝ] X) - S)
            (NormedSpace.exp (s • A) x)‖ ≤ 1 * (K * (ε / (K * t + 1))) :=
            mul_le_mul h2 (h1.trans (mul_le_mul_of_nonneg_right h3 hε'.le)) (norm_nonneg _)
              zero_le_one
        _ = K * (ε / (K * t + 1)) := one_mul _
    have hD := norm_exp_apply_sub_exp_apply_le hS x ht hC
    have hiso : ‖NormedSpace.exp (t • S) x‖ = 1 := by
      rw [exp_mem_isometries (smul_mem_skewHermitian t hS), hx]
    have hLx : ‖NormedSpace.exp (t • L) x‖ ≤
        Real.exp (-(t * M)) * ‖NormedSpace.exp (t • A)‖ := by
      rw [hL_def, exp_smul_sub_smul_one, smul_apply, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have e := (NormedSpace.exp (t • A)).le_opNorm x
      rwa [hx, mul_one] at e
    have htri := norm_sub_norm_le (NormedSpace.exp (t • S) x) (NormedSpace.exp (t • L) x)
    rw [norm_sub_rev, hiso] at htri
    have hsmall : K * (ε / (K * t + 1)) * t < ε := by
      have e : K * (ε / (K * t + 1)) * t = ε * (K * t / (K * t + 1)) := by ring
      rw [e]
      have : K * t / (K * t + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      nlinarith
    linarith
  calc Real.exp (t * M) = Real.exp (t * M) * 1 := (mul_one _).symm
    _ ≤ Real.exp (t * M) * (Real.exp (-(t * M)) * ‖NormedSpace.exp (t • A)‖) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = ‖NormedSpace.exp (t • A)‖ := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-! ### Claim (C) -/

/-- One sign of claim (C): if `v(T) = dist(T, Z(X))` for `T = 3I + (u - u⁻¹)`, every state
value of `u - u⁻¹` is at most `0`. -/
theorem state_apply_sub_inv_nonpos [CompleteSpace X] [UniformConvexSpace X]
    (u : (X →L[ℝ] X)ˣ)
    (hu : ∀ k : ℤ, ((u ^ k : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) ∈ isometries X)
    (h : numericalRadius ((3 : ℝ) • ContinuousLinearMap.id ℝ X + ((u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X))) =
      Metric.infDist ((3 : ℝ) • ContinuousLinearMap.id ℝ X + ((u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X)))
        (skewHermitian X))
    {x : X} {f : StrongDual ℝ X} (hxf : IsState x f) :
    f (((u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X)) x) ≤ 0 := by
  refine le_of_not_gt fun hpos => ?_
  set M : ℝ := numericalRadius ((3 : ℝ) • ContinuousLinearMap.id ℝ X +
    ((u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X))) - 3 with hM_def
  have hle : f (((u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X)) x) ≤ M := by
    have e := le_numericalRadius ((3 : ℝ) • ContinuousLinearMap.id ℝ X +
      ((u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X))) hxf
    rw [state_apply_three_add _ hxf] at e
    rw [hM_def]
    linarith [le_abs_self (3 + f (((u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X)) x))]
  have hM : 0 < M := lt_of_lt_of_le hpos hle
  have horb := fun ε (hε : ε > 0) => exists_orbit_near u hu h ⟨x, f, hxf⟩ hε
  have hexp : ∀ t : ℝ, 0 ≤ t →
      Real.exp (t * M) ≤ ‖NormedSpace.exp (t • ((u : X →L[ℝ] X) - (↑u⁻¹ : X →L[ℝ] X)))‖ :=
    fun t ht => exp_mul_le_norm_exp_of_orbit u hM.le horb ht
  have hu1 : ∀ k : ℤ, ‖((u ^ k : (X →L[ℝ] X)ˣ) : X →L[ℝ] X)‖ ≤ 1 :=
    fun k => norm_le_one_of_mem_isometries (hu k)
  exact not_forall_exp_mul_le_norm_exp u hu1 hM hexp

/-- **Claim (C).** For a surjective linear isometry `g` of a complete uniformly convex smooth
space `X`: if `v = dist(·, Z(X))` at `3I + g - g⁻¹` and at `3I + g⁻¹ - g`, then
`g - g⁻¹ ∈ Z(X)`. The proof does not use the smoothness hypothesis. -/
theorem claimC_holds [CompleteSpace X] [UniformConvexSpace X] (_hs : Smooth X) (g : X ≃ₗᵢ[ℝ] X)
    (h : ∀ T ∈ ({(3 : ℝ) • ContinuousLinearMap.id ℝ X + ((g : X →L[ℝ] X) - g.symm),
      (3 : ℝ) • ContinuousLinearMap.id ℝ X + ((g.symm : X →L[ℝ] X) - g)} : Set (X →L[ℝ] X)),
      numericalRadius T = Metric.infDist T (skewHermitian X)) :
    (g : X →L[ℝ] X) - g.symm ∈ skewHermitian X := by
  obtain ⟨u, hu1, hu2⟩ : ∃ u : (X →L[ℝ] X)ˣ, (u : X →L[ℝ] X) = (g : X →L[ℝ] X) ∧
      ((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) = (g.symm : X →L[ℝ] X) :=
    ⟨ContinuousLinearEquiv.toUnit g.toContinuousLinearEquiv, rfl, rfl⟩
  have hiso : (u : X →L[ℝ] X) ∈ isometries X := fun y => by
    rw [hu1]; exact g.norm_map y
  have hiso' : ((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) ∈ isometries X := fun y => by
    rw [hu2]; exact g.symm.norm_map y
  have hpow := zpow_mem_isometries hiso hiso'
  have hpow' : ∀ k : ℤ, (((u⁻¹ : (X →L[ℝ] X)ˣ) ^ k : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) ∈
      isometries X := fun k => by
    rw [inv_zpow']; exact hpow (-k)
  have h1 := h _ (Set.mem_insert _ _)
  have h2 := h _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [← hu1, ← hu2] at h1 h2
  have h2' : numericalRadius ((3 : ℝ) • ContinuousLinearMap.id ℝ X +
      (((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) - (((u⁻¹)⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X))) =
      Metric.infDist ((3 : ℝ) • ContinuousLinearMap.id ℝ X +
        (((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) - (((u⁻¹)⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X))) (skewHermitian X) := by
    rw [inv_inv]; exact h2
  show numericalRadius ((g : X →L[ℝ] X) - (g.symm : X →L[ℝ] X)) = 0
  rw [← hu1, ← hu2]
  refine le_antisymm (numericalRadius_le_of le_rfl fun x f hxf => ?_) (numericalRadius_nonneg _)
  have a := state_apply_sub_inv_nonpos u hpow h1 hxf
  have b := state_apply_sub_inv_nonpos u⁻¹ hpow' h2' hxf
  rw [inv_inv, sub_apply, map_sub] at b
  rw [sub_apply, map_sub] at a
  rw [sub_apply, map_sub, abs_le]
  constructor <;> linarith

end UniformlyConvexSpacesSecondIndexOneHilbert
