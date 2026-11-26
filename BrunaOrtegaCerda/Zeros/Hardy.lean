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
