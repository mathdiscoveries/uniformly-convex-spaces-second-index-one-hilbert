/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformlyConvexSpacesSecondIndexOneHilbert.Basic
public import Mathlib.Analysis.InnerProductSpace.Convex

/-! Reading-call equivalences, planted-mutant checks, and real-line / `ℓ∞²` helpers used by
`Sanity.lean`:
- Mathlib's `UniformConvexSpace` agrees with the closed-ball form (`UniformlyConvexBall`).
- `2 ≤ Module.rank ℝ X` holds for every infinite-dimensional space (unlike `finrank`), and fails
  for `ℝ`.
- `((3 : ℝ) • id) x = x + x + x`.
- `ℓ∞²` (`Fin 2 → ℝ`, sup norm) is not uniformly convex, and three weakened mutants of the
  definitions (`UniformlyConvexMutant`, `SmoothMutant`, `UniformlySmoothMutant`) all accept it. -/

public section

namespace UniformlyConvexSpacesSecondIndexOneHilbert

/-! ### Real line helpers -/

theorem real_apply (T : ℝ →L[ℝ] ℝ) (x : ℝ) : T x = x * T 1 := by
  have e := T.map_smul x 1
  rwa [smul_eq_mul, smul_eq_mul, mul_one] at e

theorem norm_real (T : ℝ →L[ℝ] ℝ) : ‖T‖ = |T 1| := by
  refine le_antisymm (T.opNorm_le_bound (abs_nonneg _) fun y => ?_) ?_
  · rw [real_apply T y, norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs]
  · have e := T.le_opNorm 1
    rwa [norm_one, mul_one, Real.norm_eq_abs] at e

theorem real_eq_zero_iff (T : ℝ →L[ℝ] ℝ) : T = 0 ↔ T 1 = 0 := by
  constructor
  · rintro rfl
    exact ContinuousLinearMap.zero_apply 1
  · intro h
    exact ContinuousLinearMap.ext fun x => by
      rw [real_apply T x, h, mul_zero, ContinuousLinearMap.zero_apply]

/-! ### Reading call: closed-ball uniform convexity is `UniformConvexSpace` -/

/-- Closed-ball definition of uniform convexity: "for every eps in (0, 2] there is delta > 0 such that
|u| <= 1, |v| <= 1, |u - v| >= eps give |(u + v)/2| <= 1 - delta". -/
def UniformlyConvexBall (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 2 → ∃ δ > 0, ∀ u v : X, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ε ≤ ‖u - v‖ →
    ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 - δ

theorem norm_half_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (w : X) :
    ‖(1 / 2 : ℝ) • w‖ = ‖w‖ / 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-- Mathlib's sphere form and the closed-ball form of uniform convexity agree. -/
theorem uniformConvexSpace_iff_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    UniformConvexSpace X ↔ UniformlyConvexBall X := by
  constructor
  · intro _ ε hε _
    obtain ⟨δ, hδ, h⟩ := exists_forall_closed_ball_dist_add_le_two_sub X hε
    refine ⟨δ / 2, by positivity, fun u v hu hv huv => ?_⟩
    rw [norm_half_smul]
    linarith [h hu hv huv]
  · intro h
    refine ⟨fun ε hε => ?_⟩
    rcases le_or_gt ε 2 with h2 | h2
    · obtain ⟨δ, hδ, hb⟩ := h ε hε h2
      refine ⟨2 * δ, by positivity, ?_⟩
      intro x hx y hy hxy
      have e := hb x y hx.le hy.le hxy
      rw [norm_half_smul] at e
      linarith
    · refine ⟨1, one_pos, ?_⟩
      intro x hx y hy hxy
      have e : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by rw [hx, hy]; norm_num)
      linarith

/-! ### Reading call: `dim X ≥ 2` and `3I` -/

/-- Every infinite-dimensional space meets `2 ≤ Module.rank ℝ X`; the planted mutant
`2 ≤ Module.finrank ℝ X` would wrongly exclude it, since there `finrank = 0`. -/
theorem two_le_rank_of_infinite {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : ¬ FiniteDimensional ℝ X) : 2 ≤ Module.rank ℝ X ∧ Module.finrank ℝ X = 0 := by
  refine ⟨?_, Module.finrank_of_not_finite h⟩
  rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff, not_lt] at h
  exact (Cardinal.ofNat_lt_aleph0 (n := 2)).le.trans h

theorem not_two_le_rank_real : ¬ 2 ≤ Module.rank ℝ ℝ := by
  rw [Module.rank_self]
  norm_num

theorem three_smul_id_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) :
    ((3 : ℝ) • ContinuousLinearMap.id ℝ X) x = x + x + x := by
  show (3 : ℝ) • x = x + x + x
  module

/-! ### `ℓ∞²` helpers and planted mutants -/

theorem norm_fin2 (v : Fin 2 → ℝ) : ‖v‖ = max |v 0| |v 1| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr ?_
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [Real.norm_eq_abs]
      exact le_max_left _ _
    · rw [Real.norm_eq_abs]
      exact le_max_right _ _
  · refine max_le ?_ ?_
    · rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm v 0
    · rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm v 1

theorem norm_one_linf : ‖(fun _ => 1 : Fin 2 → ℝ)‖ = 1 := by
  simp

/-- The two coordinate functionals of `ℓ∞²` have norm one. -/
theorem norm_proj_linf (i : Fin 2) :
    ‖(ContinuousLinearMap.proj i : StrongDual ℝ (Fin 2 → ℝ))‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, ContinuousLinearMap.proj_apply]
    exact norm_le_pi_norm v i
  · have h := (ContinuousLinearMap.proj i : StrongDual ℝ (Fin 2 → ℝ)).le_opNorm (fun _ => 1)
    rwa [norm_one_linf, mul_one, ContinuousLinearMap.proj_apply, norm_one] at h

/-- `ℓ∞²` is not uniformly convex: `(1, 1)` and `(1, -1)` are at distance 2 with sum of norm 2. -/
theorem not_uniformConvexSpace_linf : ¬ UniformConvexSpace (Fin 2 → ℝ) := by
  intro h
  obtain ⟨δ, hδ, hc⟩ := h.uniform_convex one_pos
  have e := @hc ![1, 1] (by rw [norm_fin2]; simp) ![1, -1] (by rw [norm_fin2]; simp)
    (by rw [norm_fin2]; norm_num)
  rw [norm_fin2] at e
  norm_num at e
  linarith

/-- Planted mutant: uniform convexity with `δ = 0` allowed. -/
def UniformlyConvexMutant (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ ε > 0, ∃ δ ≥ 0, ∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 → ε ≤ ‖x - y‖ → ‖x + y‖ ≤ 2 - δ

theorem uniformlyConvexMutant_linf : UniformlyConvexMutant (Fin 2 → ℝ) :=
  fun _ _ => ⟨0, le_rfl, fun x y hx hy _ => by
    rw [sub_zero]
    exact (norm_add_le x y).trans (by rw [hx, hy]; norm_num)⟩

/-- Planted mutant: smoothness without uniqueness of the state functional. -/
def SmoothMutant (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ x : X, ‖x‖ = 1 → ∃ f : StrongDual ℝ X, IsState x f

theorem smoothMutant_all (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SmoothMutant X := fun x hx => by
  obtain ⟨f, hf, hfx⟩ := exists_dual_eq_one x (by rw [hx]; exact one_ne_zero)
  exact ⟨f, hx, hf, hfx.trans hx⟩

/-- Planted mutant: uniform smoothness without the factor `‖y‖`, i.e. uniform continuity. -/
def UniformlySmoothMutant (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ D : X → StrongDual ℝ X, ∀ ε > 0, ∃ δ > 0, ∀ x y : X, ‖x‖ = 1 → ‖y‖ ≤ δ →
    |‖x + y‖ - ‖x‖ - D x y| ≤ ε

theorem uniformlySmoothMutant_all (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    UniformlySmoothMutant X :=
  ⟨fun _ => 0, fun ε hε => ⟨ε, hε, fun x y _ hy => by
    show |‖x + y‖ - ‖x‖ - 0| ≤ ε
    rw [sub_zero]
    refine (abs_norm_sub_norm_le (x + y) x).trans ?_
    rwa [add_sub_cancel_left]⟩⟩

end UniformlyConvexSpacesSecondIndexOneHilbert
