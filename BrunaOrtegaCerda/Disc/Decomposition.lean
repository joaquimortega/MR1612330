/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Projection
import OrtegaCerdaMultipliers.Potential.Weyl

/-!
# The decomposition `v = ℙ[v] + 𝕂[Δv]` (M12, §4.1, p. 582)

See `blueprint/M12_DiscKernels.md`, §§4–6.  The paper's "regularization argument" ([And], [Pas]) is
replaced by:

1. **Flat functions** (`IsFlat`): smooth on a neighbourhood of `closedBall 0 1` and
   `O((1 − |ζ|)²)` on `𝔻`.  For `v ∈ L¹(𝔻)` with `Δv = μ ≥ 0` weakly, the Green identity
   `∫_𝔻 Ψ dμ = ∫_𝔻 v ΔΨ` extends from test functions to flat `Ψ`
   (`integral_eq_integral_mul_laplacian_of_isFlat`), by the radial cutoffs `cutoff k`; with
   `Ψ = (1 − |ζ|²)²` this gives `∫_𝔻 (1 − |ζ|²)² dμ < ∞`.
2. **The regularized kernel** `regKernel s z = K(z, ·) − (4π)⁻¹ W_s(· − z)` (`W_s` the
   compactly supported correction of `log |·|²` of `OC`), flat when `s ≤ (1 − |z|)/2`, with
   `Δ regKernel s z = k_s(· − z) − π⁻¹ P(z, ·)`.  The Green identity gives
   `∫_𝔻 regKernel s z dμ = ∫_𝔻 v k_s(· − z) − ℙ v(z)`; let `s → 0` at Lebesgue points `z` of `v`
   with `μ{z} = 0` and `log |· − z| ∈ L¹(μ)` near `z` (a.e. `z`).

Consequences: `BrOC.disc_decomposition`, `ℙ h = h` for weakly harmonic `h ∈ L¹(𝔻)`,
`Δ 𝕂[μ] = μ`, "`Δu = μ` has a solution in `L^p` iff `𝕂[μ] ∈ L^p`" (`solution_memLp_iff`), and
"`𝕂[μ]` is the solution of minimal `L²` norm" (`discSolution_minimal`).
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-! ## §4.1 Radial cutoffs -/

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

/-- Derivative bounds of the profiles: `|c_k'| ≤ M₁ 2^k`, `|c_k''| ≤ M₂ 4^k`, and both vanish
outside the transition interval `[1 − 2^{1−k}, 1 − 2^{−k}]`. -/
theorem exists_deriv_cutProf_le :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ (k : ℕ) (t : ℝ),
      |deriv (cutProf k) t| ≤ M₁ * 2 ^ k ∧ |deriv (deriv (cutProf k)) t| ≤ M₂ * 4 ^ k ∧
        (t ∉ Icc (1 - 2 * (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ k) →
          deriv (cutProf k) t = 0 ∧ deriv (deriv (cutProf k)) t = 0) := by
  sorry

/-- **Laplacian of a radial factor times a function**:
`Δ(c(|ζ|²) Ψ) = c ΔΨ + 4 (c' + |ζ|² c'') Ψ + 4 c' DΨ(ζ)[ζ]`. -/
theorem laplacian_comp_normSq_mul {c : ℝ → ℝ} {Ψ : ℂ → ℝ} {ζ : ℂ} (hc : ContDiff ℝ 2 c)
    (hΨ : ContDiffAt ℝ 2 Ψ ζ) :
    Δ (fun w ↦ c (‖w‖ ^ 2) * Ψ w) ζ =
      c (‖ζ‖ ^ 2) * Δ Ψ ζ +
        4 * (deriv c (‖ζ‖ ^ 2) + ‖ζ‖ ^ 2 * deriv (deriv c) (‖ζ‖ ^ 2)) * Ψ ζ +
        4 * deriv c (‖ζ‖ ^ 2) * fderiv ℝ Ψ ζ ζ := by
  sorry

/-! ## §4.2 Flat functions and the extended Green identity -/

/-- `Ψ` is **flat** at `∂𝔻`: smooth on an open neighbourhood of the closed disc and
`|Ψ(ζ)| ≤ C (1 − |ζ|)²` on `𝔻`. -/
def IsFlat (Ψ : ℂ → ℝ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ closedBall (0 : ℂ) 1 ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) Ψ U ∧
    ∃ C : ℝ, ∀ ζ ∈ disc, |Ψ ζ| ≤ C * (1 - ‖ζ‖) ^ 2

/-- `(1 − |ζ|²)²` is flat. -/
theorem isFlat_one_sub_normSq_sq : IsFlat fun ζ ↦ (1 - ‖ζ‖ ^ 2) ^ 2 := by
  sorry

/-- The gradient of a flat function is `O(1 − |ζ|)` on `𝔻`. -/
theorem IsFlat.exists_norm_fderiv_le {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) :
    ∃ C : ℝ, ∀ ζ ∈ disc, ‖fderiv ℝ Ψ ζ‖ ≤ C * (1 - ‖ζ‖) := by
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

/-- **Blaschke-type condition.** If `v ∈ L¹(𝔻)` and `Δv = μ` (`μ` locally finite on `𝔻`), then
`∫_𝔻 (1 − |ζ|²)² dμ < ∞` (Fatou with `χ_k (1 − |ζ|²)²`). -/
theorem lintegral_one_sub_normSq_sq_lt_top {v : ℂ → ℝ} {μ : Measure ℂ}
    (hv : IntegrableOn v disc) (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hΔ : IsWeakLaplacian disc v μ) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞ := by
  sorry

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

/-- **Extended Green identity.** If `v ∈ L¹(𝔻)`, `Δv = μ` weakly (`μ` locally finite on `𝔻`),
and `Ψ` is flat, then `Ψ ∈ L¹(μ|𝔻)` and `∫_𝔻 Ψ dμ = ∫_𝔻 v ΔΨ`. -/
theorem integral_eq_integral_mul_laplacian_of_isFlat {v : ℂ → ℝ} {μ : Measure ℂ}
    (hv : IntegrableOn v disc) (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hΔ : IsWeakLaplacian disc v μ) {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) :
    Integrable Ψ (μ.restrict disc) ∧ ∫ ζ in disc, Ψ ζ ∂μ = ∫ ζ in disc, v ζ * Δ Ψ ζ := by
  sorry

/-! ## §4.3 The regularized kernel -/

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

/-! ## §4.4 Almost every point is good -/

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

/-! ## §4.5 The decomposition -/

/-- **The decomposition `v = ℙ[v] + 𝕂[Δv]`** (p. 582). Let `v ∈ L¹(𝔻)` with `Δv = μ ≥ 0` in the
sense of distributions, `μ` finite on compact subsets of `𝔻` (i.e. `v` is subharmonic).  Then
`∫_𝔻 (1 − |ζ|²)² dμ < ∞`, the integral defining `𝕂[μ](z)` converges absolutely for a.e. `z ∈ 𝔻`,
and `v = ℙ[v] + 𝕂[μ]` a.e. on `𝔻`. -/
theorem disc_decomposition {v : ℂ → ℝ} {μ : Measure ℂ} (hv : IntegrableOn v disc)
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) (hΔ : IsWeakLaplacian disc v μ) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞ ∧
      (∀ᵐ z ∂(volume.restrict disc), Integrable (discKernel z) (μ.restrict disc)) ∧
        ∀ᵐ z ∂(volume.restrict disc), v z = harmonicProj v z + discSolution μ z := by
  sorry

namespace Disc

/-- **`ℙ` reproduces harmonic functions in `L¹(𝔻)`** (the case `μ = 0`). -/
theorem harmonicProj_ae_eq_self {h : ℂ → ℝ} (hh : IntegrableOn h disc)
    (hΔ : IsWeakLaplacian disc h 0) :
    ∀ᵐ z ∂(volume.restrict disc), harmonicProj h z = h z := by
  sorry

/-- **The decomposition for smooth `v`** (p. 582, "for smooth `v`"; `Δv` of any sign): if `v` is
`C²` on a neighbourhood of the closed disc, then `v = ℙ[v] + ∫_𝔻 K(·, ζ) Δv(ζ) dA(ζ)` a.e. on `𝔻`
(apply `disc_decomposition` to `v + M|z|²` and `M|z|²`). -/
theorem disc_decomposition_smooth {v : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hcl : closedBall (0 : ℂ) 1 ⊆ U) (hv : ContDiffOn ℝ 2 v U) :
    ∀ᵐ z ∂(volume.restrict disc),
      v z = harmonicProj v z + ∫ ζ in disc, discKernel z ζ * Δ v ζ := by
  sorry

/-- `𝕂[μ]` is strongly measurable when `μ` is locally finite on `𝔻`. -/
theorem stronglyMeasurable_discSolution {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    StronglyMeasurable (discSolution μ) := by
  sorry

/-- **`Δ 𝕂[μ] = μ`** on `𝔻` whenever `∫_𝔻 (1 − |ζ|²)² dμ < ∞` (Fubini and
`integral_discKernel_mul_laplacian`; `𝕂[μ] ∈ L¹_loc(𝔻)` by
`exists_integral_abs_discKernel_le`). -/
theorem isWeakLaplacian_discSolution {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    IsWeakLaplacian disc (discSolution μ) μ := by
  sorry

/-- If the integral defining `𝕂[μ](z)` converges absolutely for a.e. `z ∈ 𝔻` (`μ` locally finite
on `𝔻`), then `∫_𝔻 (1 − |ζ|²)² dμ < ∞` (by `discKernel_le_neg` at one good `z` with
`|z| ≤ 1/4`). -/
theorem lintegral_lt_top_of_ae_integrable {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hint : ∀ᵐ z ∂(volume.restrict disc), Integrable (discKernel z) (μ.restrict disc)) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞ := by
  sorry

/-- **`Δu = μ` has a solution in `L^p(𝔻)`, `1 < p < ∞`, iff `𝕂[μ] ∈ L^p(𝔻)`** (p. 582), where
"`𝕂[μ] ∈ L^p`" means that the integral defining `𝕂[μ](z)` converges absolutely for a.e. `z` and
the resulting function is in `L^p`. -/
theorem solution_memLp_iff {p : ℝ} (hp : 1 < p) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    (∃ u : ℂ → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict disc) ∧ IsWeakLaplacian disc u μ) ↔
      (∀ᵐ z ∂(volume.restrict disc), Integrable (discKernel z) (μ.restrict disc)) ∧
        MemLp (discSolution μ) (ENNReal.ofReal p) (volume.restrict disc) := by
  sorry

/-- **`𝕂[μ]` is orthogonal to the harmonic functions in `L²(𝔻)`** (when `Δu = μ` has an `L²`
solution): `𝕂[μ] = u − ℙu`, `ℙ` is symmetric and `ℙh = h`. -/
theorem integral_discSolution_mul_eq_zero {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict disc)) (hΔ : IsWeakLaplacian disc u μ) {h : ℂ → ℝ}
    (hh : MemLp h 2 (volume.restrict disc)) (hhΔ : IsWeakLaplacian disc h 0) :
    ∫ z in disc, discSolution μ z * h z = 0 := by
  sorry

/-- **`𝕂[μ]` is the solution of `Δu = μ` with minimal `L²(𝔻)` norm** (p. 582). -/
theorem discSolution_minimal {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict disc)) (hΔ : IsWeakLaplacian disc u μ) :
    MemLp (discSolution μ) 2 (volume.restrict disc) ∧ IsWeakLaplacian disc (discSolution μ) μ ∧
      ∫ z in disc, discSolution μ z ^ 2 ≤ ∫ z in disc, u z ^ 2 := by
  sorry

end Disc

end BrOC
