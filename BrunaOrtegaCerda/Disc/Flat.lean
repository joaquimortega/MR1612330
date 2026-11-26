/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Calculus
import OrtegaCerdaMultipliers.Potential.Weyl

/-!
# Flat functions and the extended Green identity (M12, §4.1)

See `blueprint/M12_DiscKernels.md`, §3.  A function `Ψ` is **flat** (`IsFlat`) if it is smooth on a
neighbourhood of the closed disc and `O((1 − |ζ|)²)` on `𝔻`.  For `v ∈ L¹(𝔻)` with `Δv = μ ≥ 0`
weakly (`μ` finite on compact subsets of `𝔻`), the Green identity `∫_𝔻 Ψ dμ = ∫_𝔻 v ΔΨ` extends
from test functions to flat `Ψ` (`integral_eq_integral_mul_laplacian_of_isFlat`), by the radial
cutoffs `cutoff k` with transition annulus of width `≍ 2^{−k}`; with `Ψ = (1 − |ζ|²)²` this gives
the Blaschke-type condition `∫_𝔻 (1 − |ζ|²)² dμ < ∞` (`lintegral_one_sub_normSq_sq_lt_top`).
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-! ## Radial cutoffs -/

/-- The radial profile of the `k`-th cutoff: `1` on `t ≤ 1 − 2^{1−k}`, `0` on `t ≥ 1 − 2^{−k}`. -/
def cutProf (k : ℕ) : ℝ → ℝ :=
  OC.cutProfile (1 - 2 * (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ k)

/-- The `k`-th cutoff `χ_k(ζ) = c_k(|ζ|²)`: smooth, `1` on `|ζ|² ≤ 1 − 2^{1−k}`, `0` on
`|ζ|² ≥ 1 − 2^{−k}`. -/
def cutoff (k : ℕ) (ζ : ℂ) : ℝ :=
  cutProf k (‖ζ‖ ^ 2)

theorem contDiff_cutProf (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutProf k) := by
  sorry

theorem contDiff_cutoff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutoff k) := by
  sorry

theorem cutoff_mem_Icc (k : ℕ) (ζ : ℂ) : cutoff k ζ ∈ Icc (0 : ℝ) 1 := by
  sorry

theorem cutoff_eq_one {k : ℕ} {ζ : ℂ} (h : ‖ζ‖ ^ 2 ≤ 1 - 2 * (2 : ℝ)⁻¹ ^ k) :
    cutoff k ζ = 1 := by
  sorry

theorem cutoff_eq_zero {k : ℕ} {ζ : ℂ} (h : 1 - (2 : ℝ)⁻¹ ^ k ≤ ‖ζ‖ ^ 2) : cutoff k ζ = 0 := by
  sorry

theorem hasCompactSupport_cutoff (k : ℕ) : HasCompactSupport (cutoff k) := by
  sorry

theorem tsupport_cutoff_subset (k : ℕ) : tsupport (cutoff k) ⊆ disc := by
  sorry

/-- Every `ζ ∈ 𝔻` has a neighbourhood on which `χ_k = 1` for all large `k`. -/
theorem eventually_cutoff_eq_one {ζ : ℂ} (hζ : ζ ∈ disc) :
    ∀ᶠ k in atTop, cutoff k =ᶠ[𝓝 ζ] fun _ ↦ 1 := by
  sorry

/-- The derivatives of `smoothTransition` are bounded. -/
theorem exists_abs_deriv_smoothTransition_le :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ x : ℝ,
      |deriv Real.smoothTransition x| ≤ M₁ ∧ |deriv (deriv Real.smoothTransition) x| ≤ M₂ := by
  sorry

/-- Derivative bounds of the profiles: `|c_k′| ≤ M₁ 2^k`, `|c_k″| ≤ M₂ 4^k`, and both vanish
outside the transition interval `[1 − 2^{1−k}, 1 − 2^{−k}]`. -/
theorem exists_deriv_cutProf_le :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ (k : ℕ) (t : ℝ),
      |deriv (cutProf k) t| ≤ M₁ * 2 ^ k ∧ |deriv (deriv (cutProf k)) t| ≤ M₂ * 4 ^ k ∧
        (t ∉ Icc (1 - 2 * (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ k) →
          deriv (cutProf k) t = 0 ∧ deriv (deriv (cutProf k)) t = 0) := by
  sorry

/-! ## Flat functions -/

/-- `Ψ` is **flat** at `∂𝔻`: smooth on an open neighbourhood of the closed disc and
`|Ψ(ζ)| ≤ C (1 − |ζ|)²` on `𝔻`. -/
def IsFlat (Ψ : ℂ → ℝ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ closedBall (0 : ℂ) 1 ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) Ψ U ∧
    ∃ C : ℝ, ∀ ζ ∈ disc, |Ψ ζ| ≤ C * (1 - ‖ζ‖) ^ 2

/-- `(1 − |ζ|²)²` is flat. -/
theorem isFlat_one_sub_normSq_sq : IsFlat fun ζ ↦ (1 - ‖ζ‖ ^ 2) ^ 2 := by
  sorry

/-- A flat function vanishes on the unit circle. -/
theorem IsFlat.eq_zero_of_norm_eq_one {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) {ω : ℂ} (hω : ‖ω‖ = 1) :
    Ψ ω = 0 := by
  sorry

/-- The derivative of a flat function vanishes on the unit circle (radial direction by the
`O((1 − r)²)` bound, tangential direction because `Ψ = 0` on the circle). -/
theorem IsFlat.fderiv_eq_zero_of_norm_eq_one {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) {ω : ℂ}
    (hω : ‖ω‖ = 1) : fderiv ℝ Ψ ω = 0 := by
  sorry

/-- The gradient of a flat function is `O(1 − |ζ|)` on `𝔻` (mean value inequality along radii). -/
theorem IsFlat.exists_norm_fderiv_le {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ disc, ‖fderiv ℝ Ψ ζ‖ ≤ C * (1 - ‖ζ‖) := by
  sorry

/-- The Laplacian of a flat function is bounded on the closed disc. -/
theorem IsFlat.exists_abs_laplacian_le {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) :
    ∃ C : ℝ, ∀ ζ ∈ closedBall (0 : ℂ) 1, |Δ Ψ ζ| ≤ C := by
  sorry

/-- `χ_k Ψ` is a test function on `𝔻`. -/
theorem IsFlat.isTestFunction_cutoff_mul {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) (k : ℕ) :
    IsTestFunction disc fun ζ ↦ cutoff k ζ * Ψ ζ := by
  sorry

/-- `Δ(χ_k Ψ)` is bounded on `𝔻` uniformly in `k`. -/
theorem IsFlat.exists_abs_laplacian_cutoff_mul_le {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) :
    ∃ B : ℝ, ∀ (k : ℕ), ∀ ζ ∈ disc, |Δ (fun w ↦ cutoff k w * Ψ w) ζ| ≤ B := by
  sorry

/-! ## Measures on the disc -/

/-- The condition `∫_𝔻 (1 − |ζ|²)² dμ < ∞` gives local finiteness on `𝔻`. -/
theorem measure_lt_top_of_lintegral {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞ := by
  sorry

/-- Local finiteness on `𝔻` makes `μ|𝔻` `σ`-finite. -/
theorem sigmaFinite_restrict_disc {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) : SigmaFinite (μ.restrict disc) := by
  sorry

/-- Flat functions are `μ`-integrable on `𝔻` when `∫_𝔻 (1 − |ζ|²)² dμ < ∞`. -/
theorem IsFlat.integrable {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    Integrable Ψ (μ.restrict disc) := by
  sorry

/-! ## The extended Green identity -/

/-- For a test function `Φ` on `𝔻`, `∫ v ΔΦ = ∫_𝔻 v ΔΦ` and `∫ Φ dμ = ∫_𝔻 Φ dμ`. -/
theorem integral_eq_setIntegral_of_isTestFunction {Φ : ℂ → ℝ} (hΦ : IsTestFunction disc Φ)
    (v : ℂ → ℝ) (μ : Measure ℂ) :
    ∫ ζ, v ζ * Δ Φ ζ = ∫ ζ in disc, v ζ * Δ Φ ζ ∧ ∫ ζ, Φ ζ ∂μ = ∫ ζ in disc, Φ ζ ∂μ := by
  sorry

/-- **Blaschke-type condition.** If `v ∈ L¹(𝔻)` and `Δv = μ` (`μ` locally finite on `𝔻`), then
`∫_𝔻 (1 − |ζ|²)² dμ < ∞` (Fatou with `χ_k (1 − |ζ|²)²`). -/
theorem lintegral_one_sub_normSq_sq_lt_top {v : ℂ → ℝ} {μ : Measure ℂ}
    (hv : IntegrableOn v disc) (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hΔ : IsWeakLaplacian disc v μ) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞ := by
  sorry

/-- Left side of the extended Green identity: `∫_𝔻 v Δ(χ_k Ψ) → ∫_𝔻 v ΔΨ`. -/
theorem tendsto_setIntegral_mul_laplacian_cutoff_mul {v : ℂ → ℝ} (hv : IntegrableOn v disc)
    {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) :
    Tendsto (fun k ↦ ∫ ζ in disc, v ζ * Δ (fun w ↦ cutoff k w * Ψ w) ζ) atTop
      (𝓝 (∫ ζ in disc, v ζ * Δ Ψ ζ)) := by
  sorry

/-- Right side of the extended Green identity: `∫_𝔻 χ_k Ψ dμ → ∫_𝔻 Ψ dμ`. -/
theorem tendsto_setIntegral_cutoff_mul {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) {Ψ : ℂ → ℝ}
    (hΨ : IsFlat Ψ) :
    Tendsto (fun k ↦ ∫ ζ in disc, cutoff k ζ * Ψ ζ ∂μ) atTop (𝓝 (∫ ζ in disc, Ψ ζ ∂μ)) := by
  sorry

/-- **Extended Green identity.** If `v ∈ L¹(𝔻)`, `Δv = μ` weakly (`μ` locally finite on `𝔻`),
and `Ψ` is flat, then `Ψ ∈ L¹(μ|𝔻)` and `∫_𝔻 Ψ dμ = ∫_𝔻 v ΔΨ`. -/
theorem integral_eq_integral_mul_laplacian_of_isFlat {v : ℂ → ℝ} {μ : Measure ℂ}
    (hv : IntegrableOn v disc) (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hΔ : IsWeakLaplacian disc v μ) {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) :
    Integrable Ψ (μ.restrict disc) ∧ ∫ ζ in disc, Ψ ζ ∂μ = ∫ ζ in disc, v ζ * Δ Ψ ζ := by
  sorry

end Disc

end BrOC
