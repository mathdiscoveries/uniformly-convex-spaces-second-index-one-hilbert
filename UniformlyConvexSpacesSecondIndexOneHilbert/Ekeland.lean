/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! Ekeland's variational principle (Ekeland 1974), which Mathlib lacks: a lower semicontinuous
function bounded below on a complete metric space has, for any starting point
`x₀` and `ε > 0`, a point `x` with `f x ≤ f x₀` at which `f + ε * dist x ·` is strictly minimized.
The proof picks `x (n + 1)` in the nested closed sets
`S (x n) = {y | f y + ε * dist (x n) y ≤ f (x n)}` within `2⁻ⁿ` of the infimum of `f` there,
so the diameters shrink and the Cauchy limit works. The maximizing corollary on a closed set of a
Banach space is the form used on the closure of an isometry orbit. -/

public section

namespace UniformlyConvexSpacesSecondIndexOneHilbert

/-- Ekeland's variational principle, strict form. -/
theorem exists_ekeland_strict {M : Type*} [MetricSpace M] [CompleteSpace M] {f : M → ℝ}
    (hf : LowerSemicontinuous f) (hb : BddBelow (Set.range f)) (x₀ : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, f x ≤ f x₀ ∧ ∀ y, y ≠ x → f x < f y + ε * dist x y := by
  obtain ⟨S, hS⟩ : ∃ S : M → Set M, ∀ x y, y ∈ S x ↔ f y + ε * dist x y ≤ f x :=
    ⟨fun x => {y | f y + ε * dist x y ≤ f x}, fun _ _ => Iff.rfl⟩
  have refl : ∀ x, x ∈ S x := fun x => (hS x x).2 (by simp)
  have trans : ∀ x y z, y ∈ S x → z ∈ S y → z ∈ S x := by
    intro x y z hy hz
    rw [hS] at hy hz ⊢
    have := mul_le_mul_of_nonneg_left (dist_triangle x y z) hε.le
    linarith
  have closed : ∀ x, IsClosed (S x) := by
    intro x
    have : S x = (fun y => f y + ε * dist x y) ⁻¹' Set.Iic (f x) := Set.ext fun y => hS x y
    rw [this]
    exact (hf.add (continuous_const.mul
      (continuous_const.dist continuous_id)).lowerSemicontinuous).isClosed_preimage _
  have near : ∀ (n : ℕ) (x : M), ∃ y ∈ S x, ∀ z ∈ S x, f y ≤ f z + (1 / 2) ^ n := by
    intro n x
    obtain ⟨c, hc⟩ := hb
    have hbdd : BddBelow (f '' S x) := ⟨c, by rintro _ ⟨z, -, rfl⟩; exact hc ⟨z, rfl⟩⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (Set.Nonempty.image f ⟨x, refl x⟩)
      (lt_add_of_pos_right (sInf (f '' S x)) (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n))
    exact ⟨y, hy, fun z hz => hlt.le.trans (by linarith [csInf_le hbdd ⟨z, hz, rfl⟩])⟩
  choose g hgS hgle using near
  let u : ℕ → M := fun n => Nat.rec x₀ (fun k x => g k x) n
  have hu : ∀ n, u (n + 1) = g n (u n) := fun n => rfl
  have mono : ∀ m n, n ≤ m → S (u m) ⊆ S (u n) := by
    intro m n hnm
    induction hnm with
    | refl => exact le_rfl
    | step _ ih => exact fun z hz => ih (trans _ _ _ (by rw [hu]; exact hgS _ _) hz)
  have mem : ∀ n m, n ≤ m → u m ∈ S (u n) := fun n m h => mono m n h (refl _)
  -- The sets `S (u (n + 1))` have radius at most `2⁻ⁿ / ε` about `u (n + 1)`.
  have small : ∀ n, ∀ z ∈ S (u (n + 1)), ε * dist (u (n + 1)) z ≤ (1 / 2) ^ n := by
    intro n z hz
    have h1 := hgle n (u n) z (mono _ _ (Nat.le_succ n) hz)
    rw [← hu] at h1
    have h2 := (hS _ _).1 hz
    linarith
  have cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro e he
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos hε he) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n + 1, fun m hm => ?_⟩
    rw [dist_comm]
    exact lt_of_mul_lt_mul_left ((small n (u m) (mem _ _ hm)).trans_lt hn) hε.le
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete cauchy
  have xmem : ∀ n, x ∈ S (u n) := fun n =>
    (closed _).mem_of_tendsto hx (Filter.eventually_atTop.2 ⟨n, fun m hm => mem n m hm⟩)
  refine ⟨x, ?_, fun y hyx => ?_⟩
  · have h1 := (hS _ _).1 (xmem 0)
    have h2 : 0 ≤ ε * dist (u 0) x := by positivity
    change f x ≤ f (u 0)
    linarith
  · by_contra hlt
    have hy : y ∈ S x := (hS _ _).2 (not_lt.1 hlt)
    have hpos : 0 < ε * dist x y := mul_pos hε (dist_pos.2 hyx.symm)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hpos) (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := small n x (xmem (n + 1))
    have h2 := small n y (trans _ _ _ (xmem (n + 1)) hy)
    have h3 := mul_le_mul_of_nonneg_left (dist_triangle_left x y (u (n + 1))) hε.le
    rw [mul_add] at h3
    linarith

/-- Ekeland's variational principle, weak form. -/
theorem exists_ekeland {M : Type*} [MetricSpace M] [CompleteSpace M] {f : M → ℝ}
    (hf : LowerSemicontinuous f) (hb : BddBelow (Set.range f)) (x₀ : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, f x ≤ f x₀ ∧ ∀ y, f x ≤ f y + ε * dist x y := by
  obtain ⟨x, hx₀, hx⟩ := exists_ekeland_strict hf hb x₀ hε
  refine ⟨x, hx₀, fun y => ?_⟩
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · exact (hx y hyx).le

/-- Ekeland's principle for a continuous function bounded above on a nonempty closed set of a
Banach space, maximizing form. -/
theorem exists_ekeland_max_of_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hK : IsClosed K) (hne : K.Nonempty) {g : E → ℝ}
    (hg : Continuous g) (hb : BddAbove (g '' K)) {η : ℝ} (hη : 0 < η) :
    ∃ x ∈ K, ∀ z ∈ K, g z ≤ g x + η * ‖z - x‖ := by
  have : CompleteSpace K := completeSpace_coe_iff_isComplete.2 hK.isComplete
  obtain ⟨c, hc⟩ := hb
  obtain ⟨x, -, hx⟩ := exists_ekeland (M := K) (f := fun z => -g z)
    (hg.comp continuous_subtype_val).neg.lowerSemicontinuous
    ⟨-c, by rintro _ ⟨z, rfl⟩; exact neg_le_neg (hc ⟨z, z.2, rfl⟩)⟩ ⟨hne.some, hne.some_mem⟩ hη
  refine ⟨x, x.2, fun z hz => ?_⟩
  have := hx ⟨z, hz⟩
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at this
  linarith

end UniformlyConvexSpacesSecondIndexOneHilbert
