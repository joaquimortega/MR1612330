/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Decomposition

/-!
# The biharmonic Green function and Lemma 4.3 (M13, §4.2, p. 584)

See `blueprint/M13_Section42.md`, §4.

* `biharmonicGreen`:
  `G(z, η) = (16π)⁻¹ {|z − η|² log |(z − η)/(1 − η̄ z)|² + (1 − |z|²)(1 − |η|²)}`; symmetric,
  `(32π)⁻¹ A ≤ G ≤ (16π)⁻¹ A` with `A = (1 − |z|²)²(1 − |η|²)²/|1 − z̄ η|²` (the printed
  `H ≃ (1 − |ζ|²)(1 − |η|²)²/|1 − ζ̄ η|²` misses a square), `Δ_z G(z, η) = K(z, η)` off `z = η`,
  `Δ²_z G(·, η) = δ_η` on `𝔻`, `0 ≤ G(z, η) ≤ π⁻¹ (1 − |z|)²`.
* `regGreen`: `G(·, η)` with the `r² log r²` singularity smoothed at scale `s` (flat for small `s`).
* `integral_discKernel_mul_eq_integral_green`: for `u ∈ L²(𝔻)` with `Δu = μ`,
  `∫_𝔻 K(z, η) u(z) dA(z) = ∫_𝔻 G(η, ζ) dμ(ζ)` (extended Green identity with `regGreen`, `s → 0`).
* `BrOC.lemma4_3`: `H(ζ, η) = ∫_𝔻 K(z, ζ) K(z, η) dA(z) = G(ζ, η)` (the case `u = K(·, ζ)`).
* The energy identity and the `L²` criterion are in `Disc/Energy.lean`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-! ## §4 The biharmonic Green function -/

/-- The Green function of `Δ²` on `𝔻` ([Gara, p. 272]):
`G(z, η) = (16π)⁻¹ {|z − η|² log |(z − η)/(1 − η̄ z)|² + (1 − |z|²)(1 − |η|²)}`. -/
def biharmonicGreen (z η : ℂ) : ℝ :=
  (16 * Real.pi)⁻¹ *
    (‖z - η‖ ^ 2 * Real.log (‖z - η‖ ^ 2 / ‖1 - conj η * z‖ ^ 2) + (1 - ‖z‖ ^ 2) * (1 - ‖η‖ ^ 2))

theorem biharmonicGreen_comm (z η : ℂ) : biharmonicGreen z η = biharmonicGreen η z := by
  sorry

/-- **The comparison `H ≃ …`** (p. 584, corrected): on `𝔻 × 𝔻`,
`(32π)⁻¹ A ≤ G(z, η) ≤ (16π)⁻¹ A` with `A = (1 − |z|²)²(1 − |η|²)²/|1 − z̄ η|²`. -/
theorem biharmonicGreen_comparable {z η : ℂ} (hz : z ∈ disc) (hη : η ∈ disc) :
    (32 * Real.pi)⁻¹ * ((1 - ‖z‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj z * η‖ ^ 2) ≤
        biharmonicGreen z η ∧
      biharmonicGreen z η ≤
        (16 * Real.pi)⁻¹ * ((1 - ‖z‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj z * η‖ ^ 2) := by
  sorry

/-- `G > 0` on `𝔻 × 𝔻`. -/
theorem biharmonicGreen_pos {z η : ℂ} (hz : z ∈ disc) (hη : η ∈ disc) :
    0 < biharmonicGreen z η := by
  sorry

/-- `G(·, η)` vanishes to second order on `∂𝔻`, uniformly in `η`: `G(z, η) ≤ π⁻¹ (1 − |z|)²`. -/
theorem biharmonicGreen_le {z η : ℂ} (hz : z ∈ disc) (hη : η ∈ disc) :
    biharmonicGreen z η ≤ Real.pi⁻¹ * (1 - ‖z‖) ^ 2 := by
  sorry

/-- **`K = Δ_z G`** (proof of Lemma 4.3): `Δ_z G(z, η) = K(z, η)` for `z ≠ η`, `η̄ z ≠ 1`. -/
theorem laplacian_biharmonicGreen {z η : ℂ} (hzη : z ≠ η) (h : 1 - conj η * z ≠ 0) :
    Δ (fun w ↦ biharmonicGreen w η) z = discKernel z η := by
  sorry

/-! ## §5 The regularized Green function -/

/-- `G(·, η)` with `|x|² log |x|²` replaced by `|x|² (−S_s(|x|²))` (`S_s = OC.sFun (s²/4) s²`),
which is smooth and agrees with it for `|x| ≥ s`. -/
def regGreen (s : ℝ) (z η : ℂ) : ℝ :=
  (16 * Real.pi)⁻¹ *
    (‖z - η‖ ^ 2 * (-OC.sFun (s ^ 2 / 4) (s ^ 2) (‖z - η‖ ^ 2)) -
        ‖z - η‖ ^ 2 * Real.log (‖1 - conj η * z‖ ^ 2) + (1 - ‖z‖ ^ 2) * (1 - ‖η‖ ^ 2))

theorem contDiffOn_regGreen {s : ℝ} (hs : 0 < s) (η : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ regGreen s z η) {z | 1 - conj η * z ≠ 0} := by
  sorry

theorem regGreen_eq_of_le {s : ℝ} (hs : 0 < s) {z η : ℂ} (hsz : s ≤ ‖z - η‖)
    (h : 1 - conj η * z ≠ 0) : regGreen s z η = biharmonicGreen z η := by
  sorry

theorem regGreen_self (s : ℝ) (η : ℂ) : regGreen s η η = biharmonicGreen η η := by
  sorry

/-- `|regGreen s z η − G(z, η)| ≤ C` on `𝔻 × 𝔻`, uniformly in `0 < s ≤ 1`. -/
theorem exists_abs_regGreen_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ z ∈ disc, ∀ η ∈ disc,
      |regGreen s z η - biharmonicGreen z η| ≤ C := by
  sorry

/-- `regGreen s · η` is flat for `0 < s ≤ (1 − |η|)/2`. -/
theorem isFlat_regGreen {s : ℝ} (hs : 0 < s) {η : ℂ} (hη : η ∈ disc)
    (hsη : s ≤ (1 - ‖η‖) / 2) : IsFlat fun z ↦ regGreen s z η := by
  sorry

/-- `Δ_z regGreen s z η = K(z, η)` for `|z − η| > s`. -/
theorem laplacian_regGreen_eq {s : ℝ} (hs : 0 < s) {z η : ℂ} (hsz : s < ‖z - η‖)
    (h : 1 - conj η * z ≠ 0) : Δ (fun w ↦ regGreen s w η) z = discKernel z η := by
  sorry

/-- `Θ_s(x) = |x|² (−S_s(|x|²))`, the smoothing of `|x|² log |x|²` used in `regGreen`. -/
def regSq (s : ℝ) (x : ℂ) : ℝ :=
  ‖x‖ ^ 2 * -OC.sFun (s ^ 2 / 4) (s ^ 2) (‖x‖ ^ 2)

/-- `Δ(|x|² log |x|²) = 4 log |x|² + 8` for `x ≠ 0`. -/
theorem laplacian_normSq_mul_log {x : ℂ} (hx : x ≠ 0) :
    Δ (fun y : ℂ ↦ ‖y‖ ^ 2 * Real.log (‖y‖ ^ 2)) x = 4 * Real.log (‖x‖ ^ 2) + 8 := by
  sorry

/-- `|ΔΘ_s(x) − (4 log |x|² + 8)| ≤ C (1 + |log s| + |log |x||)` for `0 < |x| < s ≤ 1`
(scaling `OC.sFun_scale`). -/
theorem exists_abs_laplacian_regSq_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ x : ℂ, x ≠ 0 → ‖x‖ < s →
      |Δ (regSq s) x - (4 * Real.log (‖x‖ ^ 2) + 8)| ≤
        C * (1 + |Real.log s| + |Real.log ‖x‖|) := by
  sorry

/-- For `z ≠ η` in `𝔻`:
`Δ_z regGreen s z η − K(z, η) = (16π)⁻¹ (ΔΘ_s(z − η) − (4 log |z − η|² + 8))`. -/
theorem laplacian_regGreen_sub_eq {s : ℝ} (hs : 0 < s) {z η : ℂ} (hz : z ∈ disc)
    (hη : η ∈ disc) (hzη : z ≠ η) :
    Δ (fun w ↦ regGreen s w η) z - discKernel z η =
      (16 * Real.pi)⁻¹ * (Δ (regSq s) (z - η) - (4 * Real.log (‖z - η‖ ^ 2) + 8)) := by
  sorry

/-- Near the pole: `|Δ_z regGreen s z η − K(z, η)| ≤ C (1 + |log s| + |log |z − η||)` for
`0 < |z − η| < s ≤ 1`, `z, η ∈ 𝔻` (`C` does not depend on `η`). -/
theorem exists_abs_laplacian_regGreen_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ η ∈ disc, ∀ z ∈ disc, z ≠ η → ‖z - η‖ < s →
      |Δ (fun w ↦ regGreen s w η) z - discKernel z η| ≤
        C * (1 + |Real.log s| + |Real.log ‖z - η‖|) := by
  sorry

/-- For `u ∈ L²(𝔻)`: `∫_𝔻 u Δ_z regGreen s · η → ∫_𝔻 u K(·, η)` as `s → 0⁺`. -/
theorem tendsto_integral_mul_laplacian_regGreen {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict disc)) {η : ℂ} (hη : η ∈ disc) :
    Tendsto (fun s ↦ ∫ z in disc, u z * Δ (fun w ↦ regGreen s w η) z) (𝓝[>] 0)
      (𝓝 (∫ z in disc, u z * discKernel z η)) := by
  sorry

/-! ## §6 Lemma 4.3 -/

/-- **The pairing `𝕂*u = 𝔾μ`.** If `u ∈ L²(𝔻)` and `Δu = μ` weakly (`μ` locally finite on `𝔻`),
then for every `η ∈ 𝔻`: `G(η, ·) ∈ L¹(μ|𝔻)` and `∫_𝔻 K(z, η) u(z) dA(z) = ∫_𝔻 G(η, ζ) dμ(ζ)`. -/
theorem integral_discKernel_mul_eq_integral_green {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict disc)) (hΔ : IsWeakLaplacian disc u μ) {η : ℂ}
    (hη : η ∈ disc) :
    Integrable (fun ζ ↦ biharmonicGreen η ζ) (μ.restrict disc) ∧
      ∫ z in disc, discKernel z η * u z = ∫ ζ in disc, biharmonicGreen η ζ ∂μ := by
  sorry

end Disc

/-- **Lemma 4.3** (p. 584). For `ζ, η ∈ 𝔻`,
`H(ζ, η) = ∫_𝔻 K(z, ζ) K(z, η) dA(z)
  = (16π)⁻¹ {|ζ − η|² log |(ζ − η)/(1 − ζ̄ η)|² + (1 − |ζ|²)(1 − |η|²)}`,
the Green function of the bilaplacian (with `K` normalized by `1/4π`). -/
theorem lemma4_3 {ζ η : ℂ} (hζ : ζ ∈ disc) (hη : η ∈ disc) :
    ∫ z in disc, discKernel z ζ * discKernel z η =
      (16 * Real.pi)⁻¹ *
        (‖ζ - η‖ ^ 2 * Real.log (‖ζ - η‖ ^ 2 / ‖1 - conj ζ * η‖ ^ 2) +
          (1 - ‖ζ‖ ^ 2) * (1 - ‖η‖ ^ 2)) := by
  sorry

namespace Disc

/-- **`Δ²_z G(·, η) = δ_η`** on `𝔻` ("`H` is the Green function for the bilaplacian"). -/
theorem integral_biharmonicGreen_mul_bilaplacian {η : ℂ} (hη : η ∈ disc) {Φ : ℂ → ℝ}
    (hΦ : IsTestFunction disc Φ) :
    ∫ z, biharmonicGreen z η * Δ (Δ Φ) z = Φ η := by
  sorry

end Disc

end BrOC
