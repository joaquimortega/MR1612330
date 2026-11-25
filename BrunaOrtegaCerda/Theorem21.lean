/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Harmonic.Tent

/-!
# M04 (part 1): Theorem 2.1

Blueprint: `blueprint/M04_Theorem21.md`, §§1–3.  Paper: pp. 573–574.

**Theorem 2.1.** Let `μ` be a positive measure on `E`, `n = dim E`, `0 < α < n` and `1 < p < ∞`.
Then `T_α μ ∈ L^p(E)` if and only if `μ*_α ∈ L^p(E)`.

The paper assumes `n > 2`; this is not needed (NOTEBOOK S-entry).  The proof follows the paper:
`T_α μ = (n − α) A(μ̃)` for `μ̃ = μ ⊗ t^{α−1} dt` (`rieszPotential_eq_mul_coneIntegral`), the
`A`–`C` estimate of M03 (proved there; cited from [CMS, §6] in the paper), and `C(μ̃) ≲ μ*_α`
(`carlesonFn_rieszLift_le`).  We prove the quantitative form
`∫ (T_α μ)^p ≤ C ∫ (μ*_α)^p` (`rieszPotential_lintegral_rpow_le`), for every Borel measure `μ`.
-/

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

noncomputable section

namespace BrOC

open Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The weight `t^{α−1} dt` on `(0, ∞)`. -/
def rieszWeight (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (t ^ (α - 1))

/-- The lifted measure `μ̃ = μ ⊗ t^{α−1} dt` on `E × (0, ∞)` of the proof of Theorem 2.1. -/
def rieszLift (α : ℝ) (μ : Measure E) : Measure (E × ℝ) :=
  μ.prod (rieszWeight α)

instance (α : ℝ) : SFinite (rieszWeight α) := by
  unfold rieszWeight; infer_instance

instance (α : ℝ) (μ : Measure E) [SFinite μ] : SFinite (rieszLift α μ) := by
  unfold rieszLift; infer_instance

omit [FiniteDimensional ℝ E] in
/-- `μ*_α ≤ T_α μ` pointwise (the paper: "`μ*_α` is pointwise dominated by `T_α μ`"; with the
normalisation of `fracMaximal` the constant is `1`). -/
theorem fracMaximal_le_rieszPotential {α : ℝ} (hα : α ≤ finrank ℝ E) (μ : Measure E) (x : E) :
    fracMaximal α μ x ≤ rieszPotential α μ x := by
  sorry

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Each radius gives a bound: `μ(B(x, t)) ≤ μ*_α(x) t^{n−α}`. -/
theorem measure_ball_le_fracMaximal (α : ℝ) (μ : Measure E) (x : E) {t : ℝ} (ht : 0 < t) :
    μ (ball x t) ≤ fracMaximal α μ x * ENNReal.ofReal t ^ ((finrank ℝ E : ℝ) - α) := by
  sorry

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The one-dimensional identity behind `T_α μ(x) = (n − α) ∫_0^∞ t^{α−n−1} μ(B(x,t)) dt`:
`|x − y|^{α−n} = (n − α) ∫_{|x−y|}^∞ t^{α−n−1} dt` (both sides are `∞` when `x = y`). -/
theorem edist_rpow_eq_lintegral {α : ℝ} (hα : α < finrank ℝ E) (x y : E) :
    edist x y ^ (α - finrank ℝ E) =
      ENNReal.ofReal (finrank ℝ E - α) *
        ∫⁻ t in Ioi (dist x y), ENNReal.ofReal (t ^ (α - finrank ℝ E - 1)) := by
  sorry

omit [FiniteDimensional ℝ E] in
/-- `T_α μ = (n − α) A(μ̃)` (the second display of the proof of Theorem 2.1). -/
theorem rieszPotential_eq_mul_coneIntegral {α : ℝ} (hα : α < finrank ℝ E) (μ : Measure E)
    (x : E) :
    rieszPotential α μ x = ENNReal.ofReal (finrank ℝ E - α) * coneIntegral (rieszLift α μ) x := by
  sorry

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `μ̃` lives on the tent over `E`, i.e. on `{t > 0}`. -/
theorem rieszLift_tent_univ_compl (α : ℝ) (μ : Measure E) :
    rieszLift α μ (tent (univ : Set E))ᶜ = 0 := by
  sorry

/-- `∫_0^r t^{α−1} dt = r^α / α`. -/
theorem rieszWeight_Ioc {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 ≤ r) :
    rieszWeight α (Ioc 0 r) = ENNReal.ofReal (r ^ α / α) := by
  sorry

/-- `C(μ̃) ≲ μ*_α` (the end of the proof of Theorem 2.1):
`C(μ̃)(x) ≤ 2^{n−α} / (α |B(0,1)|) · μ*_α(x)`. -/
theorem carlesonFn_rieszLift_le [Nontrivial E] {α : ℝ} (hα : 0 < α) (μ : Measure E) (x : E) :
    carlesonFn (rieszLift α μ) x ≤
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - α) / α) / volume (ball (0 : E) 1) *
        fracMaximal α μ x := by
  sorry

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- If some ball has infinite `μ`-measure, then `μ*_α ≡ ∞`. -/
theorem fracMaximal_eq_top_of_measure_ball_eq_top {α : ℝ} {μ : Measure E} {x₀ : E} {r₀ : ℝ}
    (h : μ (ball x₀ r₀) = ∞) (x : E) : fracMaximal α μ x = ∞ := by
  sorry

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A measure that is finite on balls is σ-finite. -/
theorem sigmaFinite_of_measure_ball_lt_top {μ : Measure E}
    (h : ∀ (x : E) (r : ℝ), 0 < r → μ (ball x r) < ∞) : SigmaFinite μ := by
  sorry

/-- **Theorem 2.1, quantitative form**: `∫ (T_α μ)^p ≤ C ∫ (μ*_α)^p` for every Borel measure `μ`
on `E`, with `C` depending only on `α`, `p` and `E`. -/
theorem rieszPotential_lintegral_rpow_le {α p : ℝ} (hα₀ : 0 < α) (hαn : α < finrank ℝ E)
    (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure E,
      ∫⁻ x, rieszPotential α μ x ^ p ≤ ENNReal.ofReal C * ∫⁻ x, fracMaximal α μ x ^ p := by
  sorry

/-- **Theorem 2.1** (p. 573).  Let `μ` be a positive measure on `E` (`n = dim E`, the hypothesis
`n > 2` of the paper is not needed), `1 < p < ∞` and `0 < α < n`.  Then `T_α μ ∈ L^p(E)` if and
only if `μ*_α ∈ L^p(E)`. -/
theorem theorem2_1 {α p : ℝ} (hα₀ : 0 < α) (hαn : α < finrank ℝ E) (hp : 1 < p)
    (μ : Measure E) :
    ∫⁻ x, rieszPotential α μ x ^ p < ∞ ↔ ∫⁻ x, fracMaximal α μ x ^ p < ∞ := by
  sorry

end BrOC
