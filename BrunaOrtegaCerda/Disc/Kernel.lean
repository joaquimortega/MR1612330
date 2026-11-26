/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Defs
import OrtegaCerdaMultipliers.Potential.GlobalKernels

/-!
# The kernel `K(z, ζ)` of the disc (M12, §4.1, p. 582)

See `blueprint/M12_DiscKernels.md`, §§1–2.

* `discKernel_eq_log_pseudoHyp`:
  `K(z, ζ) = (2π)⁻¹ log ρ(ζ, z) + (4π)⁻¹ (1 − |ζ|²) Re((1 + ζ̄z)/(1 − ζ̄z))`
  (valid for all `z, ζ`, with Lean's conventions `x / 0 = 0`, `log 0 = 0`); the second term is
  harmonic in `z` off `ζ̄z = 1`.
* `abs_discKernel_le`: the estimate (5) with the explicit constant `4/π` (from `OC.abs_kDisc_le`).
* `integral_discKernel_mul_laplacian`, `isWeakLaplacian_discKernel`: `Δ_z K(·, ζ) = δ_ζ` on `𝔻`.
* `exists_integral_abs_discKernel_le`: `∫_{|z| ≤ r} |K(z, ζ)| dA(z) ≲_r (1 − |ζ|²)²`.
* `discKernel_le_neg`: `K(z, ζ) ≤ −(1 − |ζ|²)² / (64π)` for `|z| ≤ 1/4 ≤ 3/4 ≤ |ζ| < 1`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-- The part of `K(·, ζ)` that is harmonic on `{z : ζ̄ z ≠ 1}`:
`(1 − |ζ|²) Re((1 + ζ̄ z)/(1 − ζ̄ z)) = (1 − |ζ|²)(1 − |ζ|²|z|²)/|1 − ζ̄ z|²`. -/
def poissonPart (ζ z : ℂ) : ℝ :=
  (1 - ‖ζ‖ ^ 2) * ((1 + conj ζ * z) / (1 - conj ζ * z)).re

/-- The kernel `K` of `Defs` agrees with the kernel `OC.kDisc` of the vendored library on
`𝔻 × 𝔻`. -/
theorem discKernel_eq_kDisc {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    discKernel z ζ = OC.kDisc z ζ := by
  sorry

/-- **The clean form of (4).**  For all `z, ζ ∈ ℂ` (both sides vanish when `ζ̄ z = 1`):
`K(z, ζ) = (2π)⁻¹ log ρ(ζ, z) + (4π)⁻¹ (1 − |ζ|²) Re((1 + ζ̄ z)/(1 − ζ̄ z))`. -/
theorem discKernel_eq_log_pseudoHyp (z ζ : ℂ) :
    discKernel z ζ =
      (2 * Real.pi)⁻¹ * Real.log (OC.pseudoHyp ζ z) + (4 * Real.pi)⁻¹ * poissonPart ζ z := by
  sorry

/-- `z ↦ (1 − |ζ|²) Re((1 + ζ̄ z)/(1 − ζ̄ z))` is harmonic where `ζ̄ z ≠ 1`. -/
theorem harmonicOnNhd_poissonPart (ζ : ℂ) :
    InnerProductSpace.HarmonicOnNhd (poissonPart ζ) {z | 1 - conj ζ * z ≠ 0} := by
  sorry

/-- The uncurried kernel is Borel measurable. -/
theorem measurable_discKernel : Measurable (Function.uncurry discKernel) := by
  sorry

/-- **Estimate (5)** (p. 582), with the explicit constant `4/π`:
`|K(z, ζ)| ≤ (4/π) ((1 − |ζ|²)/|1 − ζ̄ z|)² (1 + log |(1 − ζ̄ z)/(ζ − z)|)` on `𝔻 × 𝔻`
(at `z = ζ` the logarithm is `log 0 = 0` in Lean and the bound still holds). -/
theorem abs_discKernel_le {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    |discKernel z ζ| ≤
      4 / Real.pi * ((1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖) ^ 2 *
        (1 + Real.log (‖1 - conj ζ * z‖ / ‖ζ - z‖)) := by
  sorry

/-- **(★) Bound uniform in `ζ`**: `|K(z, ζ)| ≤ (16/π)(1 + log 2 + |log |z − ζ||)` on `𝔻 × 𝔻`
(from (5), `(1 − |ζ|²)/|1 − ζ̄ z| ≤ 2` and `|1 − ζ̄ z| ≤ 2`). -/
theorem abs_discKernel_le_log {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    |discKernel z ζ| ≤ 16 / Real.pi * (1 + Real.log 2 + |Real.log ‖z - ζ‖|) := by
  sorry

/-- **(★★) Bound in the second variable**:
`|K(z, ζ)| ≤ (4/π)(1 − |z|)⁻² (1 + log 2 + |log |z − ζ||)` on `𝔻 × 𝔻`
(from (5), `|1 − ζ̄ z| ≥ 1 − |z|` and `1 − |ζ|² ≤ 1`). -/
theorem abs_discKernel_le_log' {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    |discKernel z ζ| ≤ 4 / Real.pi * (1 - ‖z‖)⁻¹ ^ 2 * (1 + Real.log 2 + |Real.log ‖z - ζ‖|) := by
  sorry

/-- **`Δ_z K(·, ζ) = δ_ζ`** against `C²` functions with compact support in `𝔻`. -/
theorem integral_discKernel_mul_laplacian {ζ : ℂ} (hζ : ζ ∈ disc) {Φ : ℂ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hc : HasCompactSupport Φ) (hs : tsupport Φ ⊆ disc) :
    ∫ z, discKernel z ζ * Δ Φ z = Φ ζ := by
  sorry

/-- `K(·, ζ) ∈ L²(𝔻)` (it is bounded by `C (1 + |log |z − ζ||)` on `𝔻`). -/
theorem memLp_two_discKernel_left {ζ : ℂ} (hζ : ζ ∈ disc) :
    MemLp (fun z ↦ discKernel z ζ) 2 (volume.restrict disc) := by
  sorry

/-- `K(·, ζ) ∈ L¹(𝔻)`. -/
theorem integrableOn_discKernel_left {ζ : ℂ} (hζ : ζ ∈ disc) :
    IntegrableOn (fun z ↦ discKernel z ζ) disc := by
  sorry

/-- `K(z, ·) ∈ L¹(𝔻)` for `z ∈ 𝔻` (it is bounded by `C_z (1 + |log |ζ − z||)` on `𝔻`). -/
theorem integrableOn_discKernel_right {z : ℂ} (hz : z ∈ disc) :
    IntegrableOn (discKernel z) disc := by
  sorry

/-- `Δ K(·, ζ) = δ_ζ` on `𝔻` in the sense of `IsWeakLaplacian`. -/
theorem isWeakLaplacian_discKernel {ζ : ℂ} (hζ : ζ ∈ disc) :
    IsWeakLaplacian disc (fun z ↦ discKernel z ζ) (Measure.dirac ζ) := by
  sorry

/-- **Local `L¹` bound in the first variable.** For `r < 1` there is `C` with
`∫_{|z| ≤ r} |K(z, ζ)| dA(z) ≤ C (1 − |ζ|²)²` for every `ζ ∈ 𝔻`. -/
theorem exists_integral_abs_discKernel_le {r : ℝ} (hr : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ disc,
      IntegrableOn (fun z ↦ discKernel z ζ) (closedBall 0 r) ∧
        ∫ z in closedBall 0 r, |discKernel z ζ| ≤ C * (1 - ‖ζ‖ ^ 2) ^ 2 := by
  sorry

/-- **A pointwise lower bound for `−K`.** For `|z| ≤ 1/4` and `3/4 ≤ |ζ| < 1`,
`K(z, ζ) ≤ −(1 − |ζ|²)² / (64π)`. -/
theorem discKernel_le_neg {z ζ : ℂ} (hz : ‖z‖ ≤ 1 / 4) (hζ1 : 3 / 4 ≤ ‖ζ‖) (hζ : ζ ∈ disc) :
    discKernel z ζ ≤ -(64 * Real.pi)⁻¹ * (1 - ‖ζ‖ ^ 2) ^ 2 := by
  sorry

end Disc

end BrOC
