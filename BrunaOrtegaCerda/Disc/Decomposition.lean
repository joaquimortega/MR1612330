/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.RegKernel

/-!
# The decomposition `v = ℙ[v] + 𝕂[Δv]` (M12, §4.1, p. 582)

See `blueprint/M12_DiscKernels.md`, §5.  The paper's "regularization argument" ([And], [Pas]) is
replaced by the extended Green identity for flat functions (`Disc/Flat.lean`) applied to the
regularized kernel (`Disc/RegKernel.lean`), and Lebesgue points.

Consequences: `BrOC.disc_decomposition`, `ℙ h = h` for weakly harmonic `h ∈ L¹(𝔻)`, the smooth
case, `Δ 𝕂[μ] = μ`, "`Δu = μ` has a solution in `L^p` iff `𝕂[μ] ∈ L^p`" (`solution_memLp_iff`),
and "`𝕂[μ]` is the solution of minimal `L²` norm" (`discSolution_minimal`).
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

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

/-- A function that is `C²` on a neighbourhood of the closed disc with `Δv ≥ 0` on `𝔻` satisfies
`Δv = (Δv) dA` on `𝔻` weakly (integration by parts, `OC.integral_mul_laplacian_of_contDiffOn`). -/
theorem isWeakLaplacian_withDensity_of_contDiffOn {v : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hcl : closedBall (0 : ℂ) 1 ⊆ U) (hv : ContDiffOn ℝ 2 v U) (hpos : ∀ ζ ∈ disc, 0 ≤ Δ v ζ) :
    IsWeakLaplacian disc v
      ((volume.restrict disc).withDensity fun ζ ↦ ENNReal.ofReal (Δ v ζ)) := by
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

/-- **Local `L¹` bound for `𝕂[μ]`**: for `r < 1`,
`∫_{|z| ≤ r} ∫_𝔻 |K(z, ζ)| dμ(ζ) dA(z) ≤ C_r ∫_𝔻 (1 − |ζ|²)² dμ` (Tonelli and
`exists_integral_abs_discKernel_le`). -/
theorem exists_lintegral_discKernel_le {r : ℝ} (hr : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ, (∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) →
      ∫⁻ z in closedBall (0 : ℂ) r, ∫⁻ ζ in disc, ‖discKernel z ζ‖ₑ ∂μ ≤
        ENNReal.ofReal C * ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ := by
  sorry

/-- **`Δ 𝕂[μ] = μ`** on `𝔻` whenever `∫_𝔻 (1 − |ζ|²)² dμ < ∞` (Fubini and
`integral_discKernel_mul_laplacian`). -/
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
