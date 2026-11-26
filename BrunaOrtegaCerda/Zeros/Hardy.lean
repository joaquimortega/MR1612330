/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Dyadic

/-!
# Discrete Hardy inequalities and the dyadic discretization (M15, §5.1, p. 587)

See `blueprint/M15_Theorem51.md`, §5.  The paper ends the sufficiency proof of (7) with
"the result follows using Hardy's and Hölder's inequalities" applied to
`∫₀^r N + N(r)(1 − r) + (1 − r)^{−1} ∫_r^1 N(t)(1 − t) dt`.  We discretize at the dyadic radii
`r ∈ [1 − 2^{−m}, 1 − 2^{−m−1})` and prove the two **discrete Hardy inequalities** needed
(with `x_k = 2^{−k} N_k`, condition (7) reads `∑ 2^{−k} x_k^p < ∞`):

* `hardy_left` (`p ≥ 1`): `∑_m 2^{−m} (∑_{k<m} x_k)^p ≲ ∑_k 2^{−k} x_k^p`;
* `hardy_right` (`p > 1`): `∑_m 2^{−m} (∑_{k'} 2^{−k'} x_{m+k'})^p ≲ ∑_k 2^{−k} x_k^p`
  (false for `p = 1`, see the blueprint).

`tsum_kernel_le_dyadic` is the discretization of `∫ (1 − |ζ|²)²/(1 − r²|ζ|²) dμ(ζ)` for
`μ = 2π ∑ δ_{a_i}`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology

noncomputable section

namespace BrOC

namespace Zeros

/-! ## §1 A weighted power-mean inequality -/

/-- **Weighted power mean** (Hölder): for `p ≥ 1`, weights `b_i ∈ (0, ∞)` with `∑ b_i ≤ B`,
`(∑ y_i)^p ≤ B^{p−1} ∑ b_i^{1−p} y_i^p`. -/
theorem rpow_sum_le_mul_sum {κ : Type*} {p : ℝ} (hp : 1 ≤ p) (s : Finset κ) (b y : κ → ℝ≥0∞)
    (hb0 : ∀ i ∈ s, b i ≠ 0) (hbtop : ∀ i ∈ s, b i ≠ ⊤) {B : ℝ≥0∞} (hB : ∑ i ∈ s, b i ≤ B) :
    (∑ i ∈ s, y i) ^ p ≤ B ^ (p - 1) * ∑ i ∈ s, b i ^ (1 - p) * y i ^ p := by
  sorry

/-- The same for series over `ℕ`. -/
theorem rpow_tsum_le_mul_tsum {p : ℝ} (hp : 1 ≤ p) (b y : ℕ → ℝ≥0∞) (hb0 : ∀ i, b i ≠ 0)
    (hbtop : ∀ i, b i ≠ ⊤) {B : ℝ≥0∞} (hB : ∑' i, b i ≤ B) :
    (∑' i, y i) ^ p ≤ B ^ (p - 1) * ∑' i, b i ^ (1 - p) * y i ^ p := by
  sorry

/-! ## §2 Discrete Hardy inequalities -/

/-- **Discrete Hardy inequality, first form** (`p ≥ 1`). -/
theorem hardy_left {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ → ℝ≥0∞,
      ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m * (∑ k ∈ Finset.range m, x k) ^ p ≤
        ENNReal.ofReal C * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x k ^ p := by
  sorry

/-- **Discrete Hardy inequality, second form** (`p > 1`; the dyadic averaging operator). -/
theorem hardy_right {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ → ℝ≥0∞,
      ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m * (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x (m + k)) ^ p ≤
        ENNReal.ofReal C * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x k ^ p := by
  sorry

/-! ## §3 Regrouping by dyadic annuli -/

/-- **Regrouping** a sum over a sequence by the dyadic annuli (for `h` vanishing off `𝔻`):
`∑_i h(a_i) = #{i : a_i = 0} h(0) + ∑_k ∑_i 1_{A_k}(a_i) h(a_i)`. -/
theorem tsum_eq_add_tsum_dyadicAnnulus {ι : Type*} (a : ι → ℂ) {h : ℂ → ℝ≥0∞}
    (hout : ∀ ζ ∉ disc, h ζ = 0) :
    ∑' i, h (a i) = ({i | a i = 0}.encard : ℝ≥0∞) * h 0 +
      ∑' k : ℕ, ∑' i, (dyadicAnnulus k).indicator h (a i) := by
  sorry

theorem tsum_indicator_dyadicAnnulus_le {ι : Type*} (a : ι → ℂ) (k : ℕ) {h : ℂ → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : ∀ ζ ∈ dyadicAnnulus k, h ζ ≤ c) :
    ∑' i, (dyadicAnnulus k).indicator h (a i) ≤ c * annulusCount a k := by
  sorry

theorem le_tsum_indicator_dyadicAnnulus {ι : Type*} (a : ι → ℂ) (k : ℕ) {h : ℂ → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : ∀ ζ ∈ dyadicAnnulus k, c ≤ h ζ) :
    c * annulusCount a k ≤ ∑' i, (dyadicAnnulus k).indicator h (a i) := by
  sorry

/-- **Dyadic discretization.** For `r ∈ [1 − 2^{−m}, 1 − 2^{−m−1})`,
`∑_{a_i ∈ 𝔻} (1 − |a_i|²)²/(1 − r²|a_i|²) ≤ #{i : a_i = 0} + 4 ∑_{k<m} 2^{−k} N_k
  + 8 ∑_{k'} 2^{−k'} (2^{−(m+k')} N_{m+k'})`. -/
theorem tsum_kernel_le_dyadic {ι : Type*} (a : ι → ℂ) {m : ℕ} {r : ℝ}
    (hr : r ∈ Ico (1 - (2 : ℝ)⁻¹ ^ m) (1 - (2 : ℝ)⁻¹ ^ (m + 1))) :
    ∑' i, disc.indicator (fun ζ ↦ ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / (1 - r ^ 2 * ‖ζ‖ ^ 2)))
        (a i) ≤
      ({i | a i = 0}.encard : ℝ≥0∞) +
        4 * ∑ k ∈ Finset.range m, (2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k +
        8 * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * ((2 : ℝ≥0∞)⁻¹ ^ (m + k) * annulusCount a (m + k)) := by
  sorry

end Zeros

end BrOC
