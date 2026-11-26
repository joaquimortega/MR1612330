/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Flat
import BrunaOrtegaCerda.Disc.Projection

/-!
# The regularized kernel and the good points (M12, §4.1)

See `blueprint/M12_DiscKernels.md`, §4.

`regKernel s z = K(z, ·) − (4π)⁻¹ W_s(· − z)`, where `W_s = OC.wFun (s²/4) s²` is the compactly
supported smooth correction of `log |·|²` (`0` off `B(0, s)`).  It is flat for
`0 < s ≤ (1 − |z|)/2` and `Δ regKernel s z = k_s(· − z) − π⁻¹ P(z, ·)` (`k_s = OC.bumpKernel s`), so
the extended Green identity gives `∫_𝔻 regKernel s z dμ = ∫_𝔻 v k_s(· − z) − ℙv(z)`
(`integral_regKernel_eq`).  At a.e. `z` (no atom of `μ`, `log |· − z|` locally `μ`-integrable)
`∫_𝔻 regKernel s z dμ → 𝕂[μ](z)` as `s → 0⁺` (`tendsto_integral_regKernel`).
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-! ## Laplacians of the pieces -/

/-- `Δ_ζ S_s(|ζ − z|²) = −4π k_s(ζ − z)` (`S_s = OC.sFun (s²/4) s²`). -/
theorem laplacian_sFun_normSq_sub {s : ℝ} (hs : 0 < s) (z ζ : ℂ) :
    Δ (fun w ↦ OC.sFun (s ^ 2 / 4) (s ^ 2) (‖w - z‖ ^ 2)) ζ =
      -(4 * Real.pi) * OC.bumpKernel s (ζ - z) := by
  sorry

/-- `ζ ↦ log |1 − z̄ ζ|²` is harmonic where `z̄ ζ ≠ 1`. -/
theorem laplacian_log_normSq_one_sub_eq_zero {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    Δ (fun w ↦ Real.log (‖1 - conj z * w‖ ^ 2)) ζ = 0 := by
  sorry

/-- **`Δ_ζ[(1 − |ζ|²) Re((1 + z̄ ζ)/(1 − z̄ ζ))] = −4 P(z, ζ)`** (where `z̄ ζ ≠ 1`). -/
theorem laplacian_one_sub_normSq_mul_re {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    Δ (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2) * ((1 + conj z * w) / (1 - conj z * w)).re : ℝ)) ζ =
      -4 * harmonicBergmanKernel z ζ := by
  sorry

/-! ## The regularized kernel -/

/-- `K(z, ·)` with the logarithmic singularity at `z` smoothed at scale `s`:
`(4π)⁻¹ {−S_s(|ζ − z|²) − log |1 − z̄ ζ|² + (1 − |ζ|²) Re((1 + z̄ ζ)/(1 − z̄ ζ))}`, where
`S_s = OC.sFun (s²/4) s²` equals `−log` on `[s², ∞)`. -/
def regKernel (s : ℝ) (z ζ : ℂ) : ℝ :=
  (4 * Real.pi)⁻¹ *
    (-OC.sFun (s ^ 2 / 4) (s ^ 2) (‖ζ - z‖ ^ 2) - Real.log (‖1 - conj z * ζ‖ ^ 2) +
      (1 - ‖ζ‖ ^ 2) * ((1 + conj z * ζ) / (1 - conj z * ζ)).re)

theorem contDiffOn_regKernel {s : ℝ} (hs : 0 < s) (z : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (regKernel s z) {ζ | 1 - conj z * ζ ≠ 0} := by
  sorry

/-- `Δ_ζ regKernel s z ζ = k_s(ζ − z) − π⁻¹ P(z, ζ)`. -/
theorem laplacian_regKernel {s : ℝ} (hs : 0 < s) {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    Δ (regKernel s z) ζ = OC.bumpKernel s (ζ - z) - Real.pi⁻¹ * harmonicBergmanKernel z ζ := by
  sorry

/-- Off `ζ = z`, `regKernel s z = K(z, ·) − (4π)⁻¹ W_s(· − z)`. -/
theorem regKernel_eq_sub_wFun {s : ℝ} {z ζ : ℂ} (hζz : ζ ≠ z) (h : 1 - conj z * ζ ≠ 0) :
    regKernel s z ζ = discKernel z ζ - (4 * Real.pi)⁻¹ * OC.wFun (s ^ 2 / 4) (s ^ 2) (ζ - z) := by
  sorry

/-- `regKernel s z ζ = K(z, ζ)` for `|ζ − z| ≥ s`. -/
theorem regKernel_eq_discKernel {s : ℝ} (hs : 0 < s) {z ζ : ℂ} (hsz : s ≤ ‖ζ - z‖)
    (h : 1 - conj z * ζ ≠ 0) : regKernel s z ζ = discKernel z ζ := by
  sorry

/-- Near the pole: `|regKernel s z ζ − K(z, ζ)| ≤ (4π)⁻¹ (2 |log |ζ − z|| + C₀)` for
`0 < s ≤ 1`, `ζ ≠ z` in `𝔻`. -/
theorem exists_abs_regKernel_sub_le :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ z ∈ disc, ∀ ζ ∈ disc, ζ ≠ z →
      |regKernel s z ζ - discKernel z ζ| ≤ (4 * Real.pi)⁻¹ * (2 * |Real.log ‖ζ - z‖| + C₀) := by
  sorry

/-- `regKernel s z` is flat for `0 < s ≤ (1 − |z|)/2`. -/
theorem isFlat_regKernel {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ disc)
    (hsz : s ≤ (1 - ‖z‖) / 2) : IsFlat (regKernel s z) := by
  sorry

/-- The Green identity for `regKernel`:
`∫_𝔻 regKernel s z dμ = ∫_𝔻 v k_s(· − z) − ℙ v(z)`. -/
theorem integral_regKernel_eq {v : ℂ → ℝ} {μ : Measure ℂ} (hv : IntegrableOn v disc)
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) (hΔ : IsWeakLaplacian disc v μ)
    {z : ℂ} (hz : z ∈ disc) {s : ℝ} (hs : 0 < s) (hsz : s ≤ (1 - ‖z‖) / 2) :
    ∫ ζ in disc, regKernel s z ζ ∂μ =
      (∫ ζ in disc, v ζ * OC.bumpKernel s (ζ - z)) - harmonicProj v z := by
  sorry

/-! ## Almost every point is good -/

/-- For a.e. `z ∈ 𝔻`, `z` is not an atom of `μ` (Tonelli on the diagonal). -/
theorem ae_measure_singleton_eq_zero {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∀ᵐ z ∂(volume.restrict disc), μ {z} = 0 := by
  sorry

/-- For a.e. `z ∈ 𝔻`, `log |· − z|` is `μ`-integrable near `z` (Tonelli and the uniform `L¹`
bound `OC.integrableOn_log_norm_sub_uniform`). -/
theorem ae_integrableOn_log_norm_sub {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∀ᵐ z ∂(volume.restrict disc),
      ∃ r : ℝ, 0 < r ∧ IntegrableOn (fun ζ ↦ Real.log ‖ζ - z‖) (ball z r) μ := by
  sorry

/-- At a good point `z`, `K(z, ·) ∈ L¹(μ|𝔻)` and `∫_𝔻 regKernel s z dμ → 𝕂[μ](z)` as `s → 0⁺`. -/
theorem tendsto_integral_regKernel {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) {z : ℂ} (hz : z ∈ disc)
    (h1 : μ {z} = 0) {r : ℝ} (hr : 0 < r)
    (hlog : IntegrableOn (fun ζ ↦ Real.log ‖ζ - z‖) (ball z r) μ) :
    Integrable (discKernel z) (μ.restrict disc) ∧
      Tendsto (fun s ↦ ∫ ζ in disc, regKernel s z ζ ∂μ) (𝓝[>] 0) (𝓝 (discSolution μ z)) := by
  sorry

/-- If `∫_𝔻 (1 − |ζ|²)² dμ < ∞`, the integral defining `𝕂[μ](z)` converges absolutely for a.e.
`z ∈ 𝔻`. -/
theorem ae_integrable_discKernel {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    ∀ᵐ z ∂(volume.restrict disc), Integrable (discKernel z) (μ.restrict disc) := by
  sorry

end Disc

end BrOC
