/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.Int.Interval

/-! Sub-exponential growth of `exp (t (u - u⁻¹))` for a unit `u` of a real Banach algebra whose
integer powers all have norm at most one (an invertible isometry `g` of a Banach space `X` gives
such a unit of `X →L[ℝ] X`). This is the growth estimate used in the proof of Claim (C).

The product `exp (t u) * exp (-t u⁻¹)` is an absolutely summable double series in
`t^a/a! * (-t)^b/b! * u^(a - b)`; regrouping along `a - b = k` gives
`exp (t (u - u⁻¹)) = ∑_k c_k(t) u^k` (`hasSum_besselCoeff_smul`), with `c_k(t) = J_k(2t)`.
The weights `2^(a + b)` give the tail bound `|c_k(t)| ≤ 2^{-|k|} m_k(t)` with
`∑_k m_k(t) = e^{4|t|}` (`abs_besselCoeff_le`). The cancellation `|c_k(t)| ≤ 1`
(`abs_besselCoeff_le_one`) comes from averaging the scalar identity over the `n`-th roots of
unity, where `|exp (t (w - w⁻¹))| = 1`; this bounds the aliased sum `∑_{l ≡ k (n)} c_l(t)` by one,
and the aliases `l ≠ k` vanish as `n → ∞` by the tail bound. No integration is used. Summing,
`‖exp (t (u - u⁻¹))‖ ≤ 4 + (8 / log 2) |t|` (`norm_exp_smul_sub_inv_le_explicit`), so no bound
`e^{tM} ≤ ‖exp (t (u - u⁻¹))‖` for all `t ≥ 0` holds with `M > 0`
(`not_forall_exp_mul_le_norm_exp`). -/

public section

open scoped Nat

namespace UniformlyConvexSpacesSecondIndexOneHilbert

/-! ### Coefficients -/

/-- The term `t^a/a! * (-t)^b/b!` of the product `exp(t z) * exp(-t z⁻¹)`. -/
noncomputable def besselTerm (t : ℝ) (p : ℕ × ℕ) : ℝ :=
  t ^ p.1 / p.1 ! * ((-t) ^ p.2 / p.2 !)

/-- The exponent `a - b` of `z ^ a * z⁻¹ ^ b`. -/
def besselIndex (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

/-- The Laurent coefficient `c_k(t) = ∑_{a - b = k} t^a/a! * (-t)^b/b!` of
`exp(t (z - z⁻¹))`; classically `c_k(t) = J_k(2t)`. -/
noncomputable def besselCoeff (t : ℝ) (k : ℤ) : ℝ :=
  ∑' x : {p : ℕ × ℕ // besselIndex p = k}, besselTerm t x

/-- The majorant term `(2|t|)^a/a! * (2|t|)^b/b!`. -/
noncomputable def besselWeight (t : ℝ) (p : ℕ × ℕ) : ℝ :=
  (2 * |t|) ^ p.1 / p.1 ! * ((2 * |t|) ^ p.2 / p.2 !)

/-- Fibre sums of `besselWeight` over `a - b = k`. -/
noncomputable def besselMajorant (t : ℝ) (k : ℤ) : ℝ :=
  ∑' x : {p : ℕ × ℕ // besselIndex p = k}, besselWeight t x

/-! ### Summability -/

theorem hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / n !) (Real.exp x) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa only [smul_eq_mul, div_eq_inv_mul] using h

theorem hasSum_pow_div_factorial_mul (x y : ℝ) :
    HasSum (fun p : ℕ × ℕ => x ^ p.1 / p.1 ! * (y ^ p.2 / p.2 !))
      (Real.exp x * Real.exp y) := by
  have hx := hasSum_pow_div_factorial x
  have hy := hasSum_pow_div_factorial y
  have hnx : Summable fun n : ℕ => ‖x ^ n / (n ! : ℝ)‖ := by
    simpa only [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using
      Real.summable_pow_div_factorial |x|
  have hny : Summable fun n : ℕ => ‖y ^ n / (n ! : ℝ)‖ := by
    simpa only [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using
      Real.summable_pow_div_factorial |y|
  rw [← hx.tsum_eq, ← hy.tsum_eq, tsum_mul_tsum_of_summable_norm hnx hny]
  exact (summable_mul_of_summable_norm hnx hny).hasSum

theorem hasSum_besselWeight (t : ℝ) :
    HasSum (besselWeight t) (Real.exp (2 * |t|) * Real.exp (2 * |t|)) :=
  hasSum_pow_div_factorial_mul _ _

theorem besselWeight_nonneg (t : ℝ) (p : ℕ × ℕ) : 0 ≤ besselWeight t p := by
  unfold besselWeight; positivity

theorem summable_abs_besselTerm (t : ℝ) : Summable fun p => |besselTerm t p| :=
  (hasSum_pow_div_factorial_mul |t| |t|).summable.congr fun p => by
    simp only [besselTerm, abs_mul, abs_div, abs_pow, abs_neg, Nat.abs_cast]

/-- Regrouping an absolutely summable double series along the fibres of `a - b`. -/
theorem hasSum_fiber {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℕ × ℕ → E}
    {s : E} (h : HasSum f s) :
    HasSum (fun k : ℤ => ∑' x : {p : ℕ × ℕ // besselIndex p = k}, f x) s := by
  have h' : HasSum (f ∘ Equiv.sigmaFiberEquiv besselIndex) s :=
    (Equiv.sigmaFiberEquiv besselIndex).hasSum_iff.mpr h
  exact h'.sigma fun k => (h'.summable.sigma_factor k).hasSum

theorem hasSum_besselMajorant (t : ℝ) :
    HasSum (besselMajorant t) (Real.exp (2 * |t|) * Real.exp (2 * |t|)) :=
  hasSum_fiber (hasSum_besselWeight t)

theorem besselMajorant_nonneg (t : ℝ) (k : ℤ) : 0 ≤ besselMajorant t k :=
  tsum_nonneg fun x => besselWeight_nonneg t x

/-! ### Tail -/

/-- Each term is dominated by the majorant with a gain `2^{-|a - b|}`. -/
theorem abs_besselTerm_le (t : ℝ) (p : ℕ × ℕ) :
    |besselTerm t p| ≤ (1 / 2) ^ (besselIndex p).natAbs * besselWeight t p := by
  obtain ⟨a, b⟩ := p
  have hab : (besselIndex (a, b)).natAbs ≤ a + b := by
    unfold besselIndex; omega
  have h2 : (2 : ℝ) ^ (besselIndex (a, b)).natAbs ≤ 2 ^ (a + b) :=
    pow_le_pow_right₀ (by norm_num) hab
  have hw : besselWeight t (a, b) = 2 ^ (a + b) * |besselTerm t (a, b)| := by
    simp only [besselWeight, besselTerm, abs_mul, abs_div, abs_pow, abs_neg, Nat.abs_cast,
      mul_pow, pow_add]
    ring
  have h3 : 1 ≤ (1 / 2 : ℝ) ^ (besselIndex (a, b)).natAbs * 2 ^ (a + b) := by
    rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
    exact h2
  rw [hw, ← mul_assoc]
  calc |besselTerm t (a, b)| = 1 * |besselTerm t (a, b)| := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)

/-- Tail bound for one coefficient: `|c_k(t)| ≤ 2^{-|k|} m_k(t)`. -/
theorem abs_besselCoeff_le (t : ℝ) (k : ℤ) :
    |besselCoeff t k| ≤ (1 / 2) ^ k.natAbs * besselMajorant t k := by
  have hs : Summable fun x : {p : ℕ × ℕ // besselIndex p = k} => besselTerm t x :=
    (summable_abs_besselTerm t).of_abs.comp_injective Subtype.val_injective
  have hw : Summable fun x : {p : ℕ × ℕ // besselIndex p = k} => besselWeight t x :=
    (hasSum_besselWeight t).summable.comp_injective Subtype.val_injective
  rw [← Real.norm_eq_abs]
  refine hs.hasSum.norm_le_of_bounded (hw.hasSum.mul_left ((1 / 2) ^ k.natAbs)) fun x => ?_
  have h := abs_besselTerm_le t x
  rw [x.2] at h
  rw [Real.norm_eq_abs]
  exact h

theorem abs_besselCoeff_le_majorant (t : ℝ) (k : ℤ) :
    |besselCoeff t k| ≤ besselMajorant t k :=
  (abs_besselCoeff_le t k).trans
    (mul_le_of_le_one_left (besselMajorant_nonneg t k) (pow_le_one₀ (by norm_num) (by norm_num)))

theorem summable_abs_besselCoeff (t : ℝ) : Summable fun k => |besselCoeff t k| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_besselCoeff_le_majorant t)
    (hasSum_besselMajorant t).summable

/-! ### Operator identity -/

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- `exp (t (u - u⁻¹)) = ∑_k c_k(t) u^k` in any real Banach algebra. -/
theorem hasSum_besselCoeff_smul (t : ℝ) (u : 𝔸ˣ) :
    HasSum (fun k : ℤ => besselCoeff t k • ((u ^ k : 𝔸ˣ) : 𝔸))
      (NormedSpace.exp (t • ((u : 𝔸) - ↑u⁻¹))) := by
  set x : 𝔸 := t • (u : 𝔸) with hx_def
  set y : 𝔸 := (-t) • ((u⁻¹ : 𝔸ˣ) : 𝔸) with hy_def
  have hxy : Commute x y :=
    ((Commute.refl (u : 𝔸)).units_inv_right.smul_left t).smul_right (-t)
  have hsplit : t • ((u : 𝔸) - ↑u⁻¹) = x + y := by
    rw [hx_def, hy_def, smul_sub, neg_smul, sub_eq_add_neg]
  have hball : ∀ z : 𝔸, z ∈ Metric.eball (0 : 𝔸) (NormedSpace.expSeries ℝ 𝔸).radius :=
    fun z => (NormedSpace.expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _
  have hexp : NormedSpace.exp (t • ((u : 𝔸) - ↑u⁻¹)) =
      NormedSpace.exp x * NormedSpace.exp y := by
    rw [hsplit]
    exact NormedSpace.exp_add_of_commute_of_mem_ball hxy (hball x) (hball y)
  have hnx := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x
  have hny := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) y
  have hprod : HasSum
      (fun p : ℕ × ℕ => ((p.1 !⁻¹ : ℝ) • x ^ p.1) * ((p.2 !⁻¹ : ℝ) • y ^ p.2))
      (NormedSpace.exp x * NormedSpace.exp y) := by
    rw [← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x).tsum_eq,
      ← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) y).tsum_eq,
      tsum_mul_tsum_of_summable_norm hnx hny]
    exact (summable_mul_of_summable_norm hnx hny).hasSum
  have hterm : ∀ p : ℕ × ℕ, ((p.1 !⁻¹ : ℝ) • x ^ p.1) * ((p.2 !⁻¹ : ℝ) • y ^ p.2) =
      besselTerm t p • ((u ^ besselIndex p : 𝔸ˣ) : 𝔸) := by
    rintro ⟨a, b⟩
    have hu : ((u ^ besselIndex (a, b) : 𝔸ˣ) : 𝔸) =
        (u : 𝔸) ^ a * ((u⁻¹ : 𝔸ˣ) : 𝔸) ^ b := by
      rw [besselIndex, zpow_sub, zpow_natCast, zpow_natCast, Units.val_mul,
        Units.val_pow_eq_pow_val, ← inv_pow, Units.val_pow_eq_pow_val]
    rw [hu, hx_def, hy_def, smul_pow, smul_pow, smul_smul, smul_smul, smul_mul_smul_comm,
      besselTerm]
    congr 1
    ring
  have hΦ : HasSum (fun p : ℕ × ℕ => besselTerm t p • ((u ^ besselIndex p : 𝔸ˣ) : 𝔸))
      (NormedSpace.exp (t • ((u : 𝔸) - ↑u⁻¹))) := by
    rw [hexp, ← funext hterm]
    exact hprod
  convert hasSum_fiber hΦ using 1
  funext k
  have hs : Summable fun x : {p : ℕ × ℕ // besselIndex p = k} => besselTerm t x :=
    (summable_abs_besselTerm t).of_abs.comp_injective Subtype.val_injective
  rw [besselCoeff, ← (hs.hasSum.smul_const ((u ^ k : 𝔸ˣ) : 𝔸)).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [x.2]

end Algebra

/-! ### Coefficient bound by roots-of-unity averaging -/

/-- The scalar Laurent expansion `exp (t (w - w⁻¹)) = ∑_k c_k(t) w^k`, `w ≠ 0`. -/
theorem hasSum_besselCoeff_mul_zpow (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    HasSum (fun k : ℤ => (besselCoeff t k : ℂ) * w ^ k) (Complex.exp (t * (w - w⁻¹))) := by
  have h := hasSum_besselCoeff_smul t (Units.mk0 w hw)
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_inv_eq_inv_val,
    Complex.real_smul] at h
  rw [Complex.exp_eq_exp_ℂ]
  exact h

/-- On the unit circle `w - w⁻¹` is purely imaginary, so `|exp (t (w - w⁻¹))| = 1`. -/
theorem norm_exp_mul_sub_inv (t : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖Complex.exp (t * (w - w⁻¹))‖ = 1 := by
  have hns : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
  have hre : ((t : ℂ) * (w - w⁻¹)).re = 0 := by
    simp [Complex.mul_re, Complex.inv_re, hns]
  rw [Complex.norm_exp, hre, Real.exp_zero]

/-- Averaging over the `n`-th roots of unity: `|∑_{l ≡ k (n)} c_l(t)| ≤ 1`. -/
theorem abs_tsum_alias_le_one (t : ℝ) {n : ℕ} (hn : 0 < n) (k : ℤ) :
    |∑' l : ℤ, (if (n : ℤ) ∣ l - k then besselCoeff t l else 0)| ≤ 1 := by
  set a : ℤ → ℝ := fun l => if (n : ℤ) ∣ l - k then besselCoeff t l else 0 with ha
  have hsa : Summable a := by
    refine Summable.of_norm_bounded (summable_abs_besselCoeff t) fun l => ?_
    simp only [ha]
    split_ifs <;> simp
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hζ_def
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hn.ne'
  have hj : ∀ j ∈ Finset.range n,
      HasSum (fun l : ℤ => (ζ ^ j) ^ (-k) * ((besselCoeff t l : ℂ) * (ζ ^ j) ^ l))
        ((ζ ^ j) ^ (-k) * Complex.exp (t * (ζ ^ j - (ζ ^ j)⁻¹))) := fun j _ =>
    (hasSum_besselCoeff_mul_zpow t (pow_ne_zero j hζ0)).mul_left _
  have hpt : ∀ l : ℤ, ∑ j ∈ Finset.range n,
      (ζ ^ j) ^ (-k) * ((besselCoeff t l : ℂ) * (ζ ^ j) ^ l) = ((n * a l : ℝ) : ℂ) := by
    intro l
    have hrw : ∀ j : ℕ, (ζ ^ j) ^ (-k) * ((besselCoeff t l : ℂ) * (ζ ^ j) ^ l) =
        (besselCoeff t l : ℂ) * (ζ ^ (l - k)) ^ j := by
      intro j
      have e1 : (ζ ^ j) ^ (-k) * (ζ ^ j) ^ l = (ζ ^ (l - k)) ^ j := by
        rw [← zpow_natCast ζ j, ← zpow_natCast (ζ ^ (l - k)) j, ← zpow_mul, ← zpow_mul,
          ← zpow_mul, ← zpow_add₀ hζ0]
        congr 1
        ring
      rw [mul_left_comm, e1]
    have hgeom : ∑ j ∈ Finset.range n, (ζ ^ (l - k)) ^ j =
        if (n : ℤ) ∣ l - k then (n : ℂ) else 0 := by
      split_ifs with hd
      · rw [(hζ.zpow_eq_one_iff_dvd (l - k)).mpr hd]
        simp
      · have hne : ζ ^ (l - k) ≠ 1 := fun h => hd ((hζ.zpow_eq_one_iff_dvd _).mp h)
        have hpow : (ζ ^ (l - k)) ^ n = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one,
            one_zpow]
        rw [geom_sum_eq hne, hpow, sub_self, zero_div]
    rw [Finset.sum_congr rfl fun j _ => hrw j, ← Finset.mul_sum, hgeom]
    by_cases hd : (n : ℤ) ∣ l - k
    · simp only [ha, hd, ite_true, Complex.ofReal_mul, Complex.ofReal_natCast]
      ring
    · simp only [ha, hd, ite_false, mul_zero, Complex.ofReal_zero]
  have hsum := hasSum_sum hj
  rw [Finset.sum_congr rfl fun j _ => rfl] at hsum
  have hsum' : HasSum (fun l : ℤ => ((n * a l : ℝ) : ℂ))
      (∑ j ∈ Finset.range n, (ζ ^ j) ^ (-k) * Complex.exp (t * (ζ ^ j - (ζ ^ j)⁻¹))) := by
    rw [← funext hpt]
    exact hsum
  have hreal : HasSum (fun l : ℤ => ((n * a l : ℝ) : ℂ)) ((n * ∑' l, a l : ℝ) : ℂ) :=
    Complex.hasSum_ofReal.mpr (hsa.hasSum.mul_left (n : ℝ))
  have heq := hreal.unique hsum'
  have hbound : ‖∑ j ∈ Finset.range n,
      (ζ ^ j) ^ (-k) * Complex.exp (t * (ζ ^ j - (ζ ^ j)⁻¹))‖ ≤ n := by
    calc _ ≤ ∑ j ∈ Finset.range n,
          ‖(ζ ^ j) ^ (-k) * Complex.exp (t * (ζ ^ j - (ζ ^ j)⁻¹))‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range n, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hw : ‖ζ ^ j‖ = 1 := by rw [norm_pow, hζ1, one_pow]
        rw [norm_mul, norm_zpow, hw, one_zpow, one_mul, norm_exp_mul_sub_inv t hw]
      _ = n := by simp
  rw [← heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_cast] at hbound
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (mul_le_iff_le_one_right hn').mp hbound

/-- Removing the aliases: `|c_k(t)| ≤ 1 + 2^{-M} e^{4|t|}` for every `M`. -/
theorem abs_besselCoeff_le_one_add (t : ℝ) (k : ℤ) (M : ℕ) :
    |besselCoeff t k| ≤ 1 + (1 / 2) ^ M * (Real.exp (2 * |t|) * Real.exp (2 * |t|)) := by
  set n : ℕ := k.natAbs + M + 1 with hn_def
  have hn : 0 < n := by omega
  set a : ℤ → ℝ := fun l => if (n : ℤ) ∣ l - k then besselCoeff t l else 0 with ha
  set b : ℤ → ℝ := fun l => if l = k then 0 else a l with hb
  have hbound : ∀ l, ‖b l‖ ≤ (1 / 2) ^ M * besselMajorant t l := by
    intro l
    have hmaj := besselMajorant_nonneg t l
    simp only [hb, ha]
    split_ifs with h1 h2
    · simp only [norm_zero]; positivity
    · have h3 : n ≤ (l - k).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr h1)) (Int.natCast_dvd.mp h2)
      have hM : M ≤ l.natAbs := by omega
      rw [Real.norm_eq_abs]
      refine (abs_besselCoeff_le t l).trans (mul_le_mul_of_nonneg_right ?_ hmaj)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hM
    · simp only [norm_zero]; positivity
  have hsb : Summable b :=
    Summable.of_norm_bounded ((hasSum_besselMajorant t).summable.mul_left _) hbound
  have hB := hsb.hasSum.norm_le_of_bounded
    ((hasSum_besselMajorant t).mul_left ((1 / 2) ^ M)) hbound
  have hsplit : HasSum a (besselCoeff t k + ∑' l, b l) := by
    have h1 : HasSum (fun l : ℤ => if l = k then besselCoeff t k else 0) (besselCoeff t k) :=
      hasSum_ite_eq k _
    convert h1.add hsb.hasSum using 1
    funext l
    simp only [ha, hb]
    by_cases hl : l = k
    · subst hl; simp
    · simp [hl]
  have hS : |∑' l, a l| ≤ 1 := abs_tsum_alias_le_one t hn k
  rw [hsplit.tsum_eq] at hS
  rw [Real.norm_eq_abs] at hB
  calc |besselCoeff t k| = |(besselCoeff t k + ∑' l, b l) - ∑' l, b l| := by ring_nf
    _ ≤ |besselCoeff t k + ∑' l, b l| + |∑' l, b l| := abs_sub _ _
    _ ≤ _ := add_le_add hS hB

/-- The key cancellation: `|c_k(t)| ≤ 1` for all `k` and `t`. -/
theorem abs_besselCoeff_le_one (t : ℝ) (k : ℤ) : |besselCoeff t k| ≤ 1 := by
  have hE : 0 < Real.exp (2 * |t|) * Real.exp (2 * |t|) := by positivity
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε hE) (by norm_num : (1 / 2 : ℝ) < 1)
  have h := abs_besselCoeff_le_one_add t k M
  have h' := (lt_div_iff₀ hE).mp hM
  linarith

/-! ### Final bound -/

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- `‖exp (t (u - u⁻¹))‖ ≤ (2N + 1) + 2^{-N} e^{4|t|}` for every `N`. -/
theorem norm_exp_smul_sub_inv_le_of_nat (t : ℝ) (u : 𝔸ˣ)
    (hu : ∀ k : ℤ, ‖((u ^ k : 𝔸ˣ) : 𝔸)‖ ≤ 1) (N : ℕ) :
    ‖NormedSpace.exp (t • ((u : 𝔸) - ↑u⁻¹))‖ ≤
      (2 * N + 1) + (1 / 2) ^ N * (Real.exp (2 * |t|) * Real.exp (2 * |t|)) := by
  set s : Finset ℤ := Finset.Icc (-(N : ℤ)) N with hs_def
  have hcard : ∑ k ∈ s, (if k ∈ s then (1 : ℝ) else 0) = 2 * N + 1 := by
    rw [Finset.sum_congr rfl fun k hk => ite_eq_left hk, Finset.sum_const, nsmul_eq_mul, mul_one,
      hs_def, Int.card_Icc]
    have h : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h, Int.toNat_natCast]
    push_cast
    ring
  have hind : HasSum (fun k : ℤ => if k ∈ s then (1 : ℝ) else 0) (2 * N + 1) := by
    rw [← hcard]
    exact hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right hk
  have hb := hind.add ((hasSum_besselMajorant t).mul_left ((1 / 2 : ℝ) ^ N))
  refine (hasSum_besselCoeff_smul t u).norm_le_of_bounded hb fun k => ?_
  have hmaj := besselMajorant_nonneg t k
  calc ‖besselCoeff t k • ((u ^ k : 𝔸ˣ) : 𝔸)‖ ≤ |besselCoeff t k| := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hu k)
    _ ≤ _ := by
        by_cases hk : k ∈ s
        · rw [ite_eq_left hk]
          have h1 := abs_besselCoeff_le_one t k
          have h2 : 0 ≤ (1 / 2 : ℝ) ^ N * besselMajorant t k := by positivity
          linarith
        · rw [ite_eq_right hk, zero_add]
          have hN : N ≤ k.natAbs := by
            rw [hs_def, Finset.mem_Icc, not_and_or, not_le, not_le] at hk
            omega
          refine (abs_besselCoeff_le t k).trans (mul_le_mul_of_nonneg_right ?_ hmaj)
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hN

/-- Explicit linear bound: `‖exp (t (u - u⁻¹))‖ ≤ 4 + (8 / log 2) |t|`. -/
theorem norm_exp_smul_sub_inv_le_explicit (u : 𝔸ˣ)
    (hu : ∀ k : ℤ, ‖((u ^ k : 𝔸ˣ) : 𝔸)‖ ≤ 1) (t : ℝ) :
    ‖NormedSpace.exp (t • ((u : 𝔸) - ↑u⁻¹))‖ ≤ 4 + 8 / Real.log 2 * |t| := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set N : ℕ := ⌈4 * |t| / Real.log 2⌉₊ with hN_def
  have hN : 4 * |t| / Real.log 2 ≤ N := Nat.le_ceil _
  have hN' : (N : ℝ) < 4 * |t| / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have htail : (1 / 2 : ℝ) ^ N * (Real.exp (2 * |t|) * Real.exp (2 * |t|)) ≤ 1 := by
    have h2N : Real.exp (2 * |t|) * Real.exp (2 * |t|) ≤ 2 ^ N := by
      have h2 : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [← Real.exp_add, h2, Real.exp_le_exp]
      have := (div_le_iff₀ hlog).mp hN
      linarith
    rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    exact h2N
  have h := norm_exp_smul_sub_inv_le_of_nat t u hu N
  have h8 : 8 / Real.log 2 * |t| = 2 * (4 * |t| / Real.log 2) := by ring
  linarith

/-- **Growth bound.** If all powers `u ^ k` (`k : ℤ`) have norm at most one, then
`‖exp (t (u - u⁻¹))‖` grows at most linearly in `t ≥ 0`. -/
theorem norm_exp_smul_sub_inv_le (u : 𝔸ˣ) (hu : ∀ k : ℤ, ‖((u ^ k : 𝔸ˣ) : 𝔸)‖ ≤ 1) :
    ∃ a b : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • ((u : 𝔸) - ↑u⁻¹))‖ ≤ a + b * t := by
  refine ⟨4, 8 / Real.log 2, fun t ht => ?_⟩
  have h := norm_exp_smul_sub_inv_le_explicit u hu t
  rwa [abs_of_nonneg ht] at h

/-- No exponential lower bound: for `M > 0`, `e^{tM} ≤ ‖exp (t (u - u⁻¹))‖` fails for some
`t ≥ 0`. -/
theorem not_forall_exp_mul_le_norm_exp (u : 𝔸ˣ) (hu : ∀ k : ℤ, ‖((u ^ k : 𝔸ˣ) : 𝔸)‖ ≤ 1)
    {M : ℝ} (hM : 0 < M) :
    ¬ ∀ t : ℝ, 0 ≤ t → Real.exp (t * M) ≤ ‖NormedSpace.exp (t • ((u : 𝔸) - ↑u⁻¹))‖ := by
  intro h
  obtain ⟨a, b, hab⟩ := norm_exp_smul_sub_inv_le u hu
  set s : ℝ := 2 * (|a| + |b| / M + 1) with hs_def
  have hbM : 0 ≤ |b| / M := by positivity
  have hs : 0 ≤ s := by positivity
  have ht : 0 ≤ s / M := div_nonneg hs hM.le
  have h1 := h (s / M) ht
  have h2 := hab (s / M) ht
  rw [div_mul_cancel₀ s hM.ne'] at h1
  have h3 := Real.quadratic_le_exp_of_nonneg hs
  have h4 : b * (s / M) ≤ |b| / M * s := by
    rw [show |b| / M * s = |b| * (s / M) by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self b) ht
  have h5 : |a| + |b| / M * s < 1 + s + s ^ 2 / 2 := by
    rw [hs_def]
    nlinarith [abs_nonneg a, mul_nonneg (abs_nonneg a) hbM, mul_nonneg hbM hbM]
  have h6 := le_abs_self a
  linarith

end Algebra

end UniformlyConvexSpacesSecondIndexOneHilbert
