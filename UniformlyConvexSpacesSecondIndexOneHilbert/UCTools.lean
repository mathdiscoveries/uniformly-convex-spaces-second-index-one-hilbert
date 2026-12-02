/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! The uniform estimate of a uniformly convex space:
two points of the unit ball on which one functional of norm at most one is nearly `1` are
close, uniformly in the points and the functional. Hence near-maximizing sequences are Cauchy,
and in a complete uniformly convex space every functional attains its norm. -/

public section

namespace UniformlyConvexSpacesSecondIndexOneHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]

theorem exists_close_of_apply_near_one {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ f : StrongDual ℝ E, ‖f‖ ≤ 1 → ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      1 - η < f u → 1 - η < f v → ‖u - v‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_closed_ball_dist_add_le_two_sub E hε
  refine ⟨δ / 2, half_pos hδ, fun f hf u v hu hv hfu hfv => ?_⟩
  by_contra hlt
  have hsum := h hu hv (not_lt.1 hlt)
  have hle : f (u + v) ≤ ‖u + v‖ :=
    (le_abs_self _).trans <| (f.le_opNorm _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) hf)
  rw [map_add] at hle
  linarith

/-- A sequence in the unit ball on which a functional of norm at most one tends to `1` is
Cauchy. -/
theorem cauchySeq_of_apply_tendsto_one {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) {u : ℕ → E}
    (hu : ∀ n, ‖u n‖ ≤ 1) (hlim : Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds 1)) :
    CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨η, hη, h⟩ := exists_close_of_apply_near_one (E := E) hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim η hη
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have hm' := hN m hm
  have hn' := hN n hn
  rw [Real.dist_eq, abs_lt] at hm' hn'
  exact h f hf _ _ (hu m) (hu n) (by linarith) (by linarith)

/-- In a complete uniformly convex space every functional of norm one attains it on the
unit sphere. -/
theorem exists_apply_eq_one [CompleteSpace E] {f : StrongDual ℝ E} (hf : ‖f‖ = 1) :
    ∃ u : E, ‖u‖ = 1 ∧ f u = 1 := by
  have hex : ∀ n : ℕ, ∃ u : E, ‖u‖ ≤ 1 ∧ 1 - 1 / ((n : ℝ) + 1) < f u := by
    intro n
    have hr : 1 - 1 / ((n : ℝ) + 1) < ‖f‖ := by
      rw [hf]
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨u, hu, hfu⟩ := f.exists_lt_apply_of_lt_opNorm hr
    rcases le_or_gt 0 (f u) with h0 | h0
    · exact ⟨u, hu.le, by rwa [Real.norm_eq_abs, abs_of_nonneg h0] at hfu⟩
    · refine ⟨-u, by rw [norm_neg]; exact hu.le, ?_⟩
      rwa [Real.norm_eq_abs, abs_of_neg h0, ← map_neg] at hfu
  choose u hu hfu using hex
  have hlim : Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds 1) := by
    have hlow : Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => (hfu n).le) fun n => ?_
    exact (le_abs_self _).trans <| (f.le_opNorm _).trans <| by rw [hf, one_mul]; exact hu n
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_apply_tendsto_one hf.le hu hlim)
  have hfx : f x = 1 := tendsto_nhds_unique ((f.continuous.tendsto x).comp hx) hlim
  have hxle : ‖x‖ ≤ 1 := le_of_tendsto (continuous_norm.tendsto x |>.comp hx)
    (Filter.Eventually.of_forall hu)
  refine ⟨x, le_antisymm hxle ?_, hfx⟩
  calc (1 : ℝ) = f x := hfx.symm
    _ ≤ ‖f‖ * ‖x‖ := (le_abs_self _).trans (f.le_opNorm x)
    _ = ‖x‖ := by rw [hf, one_mul]

end UniformlyConvexSpacesSecondIndexOneHilbert
