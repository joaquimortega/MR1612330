/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Kernel
import OrtegaCerdaMultipliers.ModelKernels

/-!
# Lemma 4.1 and the harmonic Bergman projection `ℙ` (M12, §4.1, pp. 582–583)

See `blueprint/M12_DiscKernels.md`, §3.

* `schur_test_weighted`: the Schur test with a weight `h` (Hölder + Tonelli), for `ℝ≥0∞` kernels.
* `lintegral_inv_normSq_mul_rpow_le`: the Forelli–Rudin integral
  `∫_𝔻 |1 − z ζ̄|⁻² (1 − |ζ|)^{−s} dA(ζ) ≤ 2π/(s(1−s)) (1 − |z|)^{−s}` (`0 < s < 1`), from
  `OC.lintegral_disc_rpow_div_normSq`.
* `BrOC.lemma4_1`: the kernel `|1 − z ζ̄|⁻²` is bounded on `L^p(𝔻)`, `1 < p < ∞`.
* `harmonicProj_bounded`: `ℙ` is bounded on `L^p(𝔻)`, `1 < p < ∞`.
* `isWeakLaplacian_harmonicProj`: `ℙ v` is weakly harmonic for `v ∈ L¹(𝔻)`.
* `integral_harmonicProj_mul_eq`: `ℙ` is symmetric on `L²(𝔻)`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-- **Weighted Schur test.** Let `k ≥ 0` be a measurable kernel on a `σ`-finite (s-finite) measure
space, `h` a weight with `0 < h < ∞` a.e., `p, q` conjugate exponents, and
`∫ k(x, y) h(y)^q dν(y) ≤ A h(x)^q`, `∫ k(x, y) h(x)^p dν(x) ≤ B h(y)^p` (a.e.).  Then
`∫ (∫ k(x, y) F(y) dν(y))^p dν(x) ≤ A^{p/q} B ∫ F^p dν`. -/
theorem schur_test_weighted {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {k : X → X → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) {h : X → ℝ≥0∞} (hh : Measurable h)
    (h0 : ∀ᵐ x ∂ν, h x ≠ 0) (htop : ∀ᵐ x ∂ν, h x ≠ ∞) {p q : ℝ} (hpq : p.HolderConjugate q)
    {A B : ℝ≥0∞} (hA : ∀ᵐ x ∂ν, ∫⁻ y, k x y * h y ^ q ∂ν ≤ A * h x ^ q)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, k x y * h x ^ p ∂ν ≤ B * h y ^ p) {F : X → ℝ≥0∞}
    (hF : AEMeasurable F ν) :
    ∫⁻ x, (∫⁻ y, k x y * F y ∂ν) ^ p ∂ν ≤ A ^ (p / q) * B * ∫⁻ x, F x ^ p ∂ν := by
  sorry

/-- **Forelli–Rudin** (the case needed for Lemma 4.1): for `0 < s < 1` and `z ∈ 𝔻`,
`∫_𝔻 |1 − z ζ̄|⁻² (1 − |ζ|)^{−s} dA(ζ) ≤ 2π/(s(1−s)) (1 − |z|)^{−s}`. -/
theorem lintegral_inv_normSq_mul_rpow_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ}
    (hz : z ∈ disc) :
    ∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ENNReal.ofReal ((1 - ‖ζ‖) ^ (-s)) ≤
      ENNReal.ofReal (2 * Real.pi / (s * (1 - s))) * ENNReal.ofReal ((1 - ‖z‖) ^ (-s)) := by
  sorry

/-- The same Forelli–Rudin bound, integrating in the first variable. -/
theorem lintegral_inv_normSq_mul_rpow_le' {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {ζ : ℂ}
    (hζ : ζ ∈ disc) :
    ∫⁻ z in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ENNReal.ofReal ((1 - ‖z‖) ^ (-s)) ≤
      ENNReal.ofReal (2 * Real.pi / (s * (1 - s))) * ENNReal.ofReal ((1 - ‖ζ‖) ^ (-s)) := by
  sorry

end Disc

/-- **Lemma 4.1** (p. 582). The kernel `|1 − z ζ̄|⁻²` defines a bounded integral operator on
`L^p(𝔻)`, `1 < p < ∞`: there is `C` with
`∫_𝔻 (∫_𝔻 |1 − z ζ̄|⁻² F(ζ) dA(ζ))^p dA(z) ≤ C ∫_𝔻 F^p dA` for every measurable `F ≥ 0`. -/
theorem lemma4_1 {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℂ → ℝ≥0∞, AEMeasurable F (volume.restrict disc) →
      ∫⁻ z in disc, (∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * F ζ) ^ p ≤
        ENNReal.ofReal C * ∫⁻ z in disc, F z ^ p := by
  sorry

namespace Disc

/-- The kernel of `ℙ` is measurable. -/
theorem measurable_harmonicBergmanKernel :
    Measurable (Function.uncurry harmonicBergmanKernel) := by
  sorry

/-- The kernel of `ℙ` is symmetric. -/
theorem harmonicBergmanKernel_comm (z ζ : ℂ) :
    harmonicBergmanKernel z ζ = harmonicBergmanKernel ζ z := by
  sorry

/-- `|P(z, ζ)| ≤ 6 |1 − z ζ̄|⁻²` on `𝔻 × 𝔻`. -/
theorem abs_harmonicBergmanKernel_le {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    |harmonicBergmanKernel z ζ| ≤ 6 * ‖1 - z * conj ζ‖⁻¹ ^ 2 := by
  sorry

/-- For `|z| ≤ r < 1` and `|ζ| ≤ 1`, `|P(z, ζ)| ≤ 2/(1 − r)² + 1`. -/
theorem abs_harmonicBergmanKernel_le_of_norm_le {r : ℝ} (hr : r < 1) {z ζ : ℂ} (hz : ‖z‖ ≤ r)
    (hζ : ‖ζ‖ ≤ 1) : |harmonicBergmanKernel z ζ| ≤ 2 / (1 - r) ^ 2 + 1 := by
  sorry

/-- `P(·, ζ)` is harmonic where `1 − ζ̄ z ≠ 0` (in particular on a neighbourhood of the closed
disc when `ζ ∈ 𝔻`). -/
theorem harmonicOnNhd_harmonicBergmanKernel (ζ : ℂ) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ harmonicBergmanKernel z ζ)
      {z | 1 - conj ζ * z ≠ 0} := by
  sorry

/-- For `v ∈ L¹(𝔻)`, `ℙ v` is weakly harmonic on `𝔻` (Fubini and `∫ P(·, ζ) ΔΦ = 0`). -/
theorem isWeakLaplacian_harmonicProj {v : ℂ → ℝ} (hv : IntegrableOn v disc) :
    IsWeakLaplacian disc (harmonicProj v) 0 := by
  sorry

/-- **`ℙ` is bounded on `L^p(𝔻)`, `1 < p < ∞`** (p. 582, after Lemma 4.1). -/
theorem harmonicProj_bounded {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℂ → ℝ, MemLp v (ENNReal.ofReal p) (volume.restrict disc) →
      MemLp (harmonicProj v) (ENNReal.ofReal p) (volume.restrict disc) ∧
        eLpNorm (harmonicProj v) (ENNReal.ofReal p) (volume.restrict disc) ≤
          ENNReal.ofReal C * eLpNorm v (ENNReal.ofReal p) (volume.restrict disc) := by
  sorry

/-- `ℙ` is symmetric on `L²(𝔻)`: `∫ ℙu · w = ∫ u · ℙw`. -/
theorem integral_harmonicProj_mul_eq {u w : ℂ → ℝ} (hu : MemLp u 2 (volume.restrict disc))
    (hw : MemLp w 2 (volume.restrict disc)) :
    ∫ z in disc, harmonicProj u z * w z = ∫ z in disc, u z * harmonicProj w z := by
  sorry

end Disc

end BrOC
