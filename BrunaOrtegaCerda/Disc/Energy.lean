/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Biharmonic
import BrunaOrtegaCerda.Disc.Theorem42

/-!
# The finite energy interpretation for `p = 2` (M13, §4.2, p. 584)

See `blueprint/M13_Section42.md`, §5.

* `energy_identity`: if `Δu = μ` has an `L²(𝔻)` solution, then `∬ G dμ dμ < ∞` and
  `∫_𝔻 𝕂[μ]² dA = ∬ H dμ dμ = ∬ G dμ dμ` (truncation, Fatou, and the pairing
  `∫ K(·, η) u = ∫ G(η, ·) dμ` of `Disc/Biharmonic.lean`); `energy_identity_lintegral`: the same
  identity in `[0, ∞]` under `∫_𝔻 (1 − |ζ|²)² dμ < ∞` only.
* `l2_criterion`: `Δu = μ` has an `L²(𝔻)` solution iff
  `∬ (1 − |ζ|²)²(1 − |η|²)²/|1 − ζ̄ η|² dμ dμ < ∞`.
* `l2_criterion_localMaximal`: this is equivalent to `μ*_λ ∈ L²(𝔻)`, `0 < λ < 1`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-- `‖K(·, ζ)‖_{L²(𝔻)}` is bounded uniformly in `ζ ∈ 𝔻`. -/
theorem exists_eLpNorm_discKernel_le :
    ∃ C : ℝ, ∀ ζ ∈ disc,
      eLpNorm (fun z ↦ discKernel z ζ) 2 (volume.restrict disc) ≤ ENNReal.ofReal C := by
  sorry

/-- For a finite `μ` carried by `closedBall 0 r ⊆ 𝔻`:
`𝕂[μ] ∈ L²(𝔻)` with `‖𝕂[μ]‖₂ ≤ C μ(𝔻)` (Cauchy–Schwarz in `ζ`, Tonelli,
`exists_eLpNorm_discKernel_le`). -/
theorem memLp_discSolution_restrict_closedBall {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {r : ℝ} (hr : r < 1) :
    MemLp (discSolution (μ.restrict (closedBall 0 r))) 2 (volume.restrict disc) := by
  sorry

/-- **Energy of a compactly supported piece**: for `μ_r = μ|_{|ζ| ≤ r}`, `r < 1`,
`𝕂[μ_r] ∈ L²(𝔻)` and `∫ 𝕂[μ_r]² = ∬ G dμ_r dμ_r`. -/
theorem energy_restrict_closedBall {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {r : ℝ} (hr : r < 1) :
    MemLp (discSolution (μ.restrict (closedBall 0 r))) 2 (volume.restrict disc) ∧
      ∫ z in disc, discSolution (μ.restrict (closedBall 0 r)) z ^ 2 =
        ∫ ζ in closedBall (0 : ℂ) r, ∫ η in closedBall (0 : ℂ) r, biharmonicGreen ζ η ∂μ ∂μ := by
  sorry

/-- `∬ (1 − |ζ|²)²(1 − |η|²)²/|1 − ζ̄ η|² dμ dμ < ∞` forces `μ` to be finite on compact subsets of
`𝔻` (the integrand is `≥ (1 − r²)⁴/4` on `closedBall 0 r × closedBall 0 r`). -/
theorem measure_lt_top_of_energy {μ : Measure ℂ}
    (hA : ∫⁻ ζ in disc, ∫⁻ η in disc,
        ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) ∂μ ∂μ < ∞) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞ := by
  sorry

/-- `∬ G dμ dμ < ∞` implies `∫_𝔻 (1 − |ζ|²)² dμ < ∞` (`μ` is locally finite on `𝔻` by
`measure_lt_top_of_energy`, as `A ≤ 32π G`; if `μ|𝔻 ≠ 0`, use `G(ζ, η) ≳ (1 − |ζ|²)²` for `η` in a
disc `|η| ≤ r₀` of positive mass). -/
theorem lintegral_one_sub_sq_lt_top_of_energy {μ : Measure ℂ}
    (hG : ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ < ∞) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞ := by
  sorry

/-- `𝕂[μ|_{|ζ| ≤ 1 − 1/(n+2)}] → 𝕂[μ]` a.e. on `𝔻` (dominated convergence in `ζ`). -/
theorem ae_tendsto_discSolution_restrict {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    ∀ᵐ z ∂(volume.restrict disc),
      Tendsto (fun n : ℕ ↦ discSolution (μ.restrict (closedBall 0 (1 - 1 / ((n : ℝ) + 2)))) z)
        atTop (𝓝 (discSolution μ z)) := by
  sorry

/-- If `∬ G dμ dμ < ∞`, then `𝕂[μ] ∈ L²(𝔻)` solves `Δu = μ` (truncation and Fatou; `μ` is
locally finite on `𝔻` by `measure_lt_top_of_energy`). -/
theorem memLp_discSolution_of_energy {μ : Measure ℂ}
    (hG : ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ < ∞) :
    MemLp (discSolution μ) 2 (volume.restrict disc) ∧ IsWeakLaplacian disc (discSolution μ) μ ∧
      ∫ z in disc, discSolution μ z ^ 2 ≤
        ∫ ζ in disc, ∫ η in disc, biharmonicGreen ζ η ∂μ ∂μ := by
  sorry

/-- **The pairing inequality**: if `Δu = μ` has an `L²(𝔻)` solution, then for `r < 1`,
`∬_{|ζ|, |η| ≤ r} G dμ dμ ≤ ∫_𝔻 𝕂[μ]²`. -/
theorem setIntegral_green_le {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict disc)) (hΔ : IsWeakLaplacian disc u μ) {r : ℝ}
    (hr : r < 1) :
    ∫ ζ in closedBall (0 : ℂ) r, ∫ η in closedBall (0 : ℂ) r, biharmonicGreen ζ η ∂μ ∂μ ≤
      ∫ z in disc, discSolution μ z ^ 2 := by
  sorry

/-- **The energy identity** (p. 584): if `Δu = μ` has a solution in `L²(𝔻)`, then
`∬ G dμ dμ < ∞` and `∫_𝔻 𝕂[μ]² dA = ∬ H dμ dμ = ∬ G dμ dμ`. -/
theorem energy_identity {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hu : ∃ u : ℂ → ℝ, MemLp u 2 (volume.restrict disc) ∧ IsWeakLaplacian disc u μ) :
    MemLp (discSolution μ) 2 (volume.restrict disc) ∧
      ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ < ∞ ∧
        ∫ z in disc, discSolution μ z ^ 2 =
          ∫ ζ in disc, ∫ η in disc, biharmonicGreen ζ η ∂μ ∂μ := by
  sorry

/-- **The energy identity in `[0, ∞]`** (p. 584, `∫ 𝕂[μ]² dA = ∬ H dμ dμ` with no `L²` hypothesis):
if `∫_𝔻 (1 − |ζ|²)² dμ < ∞` (so that `𝕂[μ]` is defined a.e.), then
`∫_𝔻 |𝕂[μ]|² dA = ∬ G dμ dμ` in `[0, ∞]`. -/
theorem energy_identity_lintegral {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    ∫⁻ z in disc, ‖discSolution μ z‖ₑ ^ 2 =
      ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ := by
  sorry

/-- **The `L²` criterion** (p. 584): `Δu = μ` has a solution `u ∈ L²(𝔻)` iff
`∬ (1 − |ζ|²)²(1 − |η|²)²/|1 − ζ̄ η|² dμ(ζ) dμ(η) < ∞`. -/
theorem l2_criterion {μ : Measure ℂ} (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    (∃ u : ℂ → ℝ, MemLp u 2 (volume.restrict disc) ∧ IsWeakLaplacian disc u μ) ↔
      ∫⁻ ζ in disc, ∫⁻ η in disc,
          ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) ∂μ ∂μ <
        ∞ := by
  sorry

/-- **Geometric bound** (proof of `l2_criterion_localMaximal`): for `0 < λ < 1` and `ζ, η ∈ 𝔻`,
`|{z ∈ 𝔻 : ζ, η ∈ D(z, λ(1 − |z|))}| ≤ C_λ (1 − |ζ|²)²(1 − |η|²)²/|1 − ζ̄ η|²`,
`C_λ = 36π λ²(1 + λ)²/(1 − λ)⁶`. -/
theorem volume_setOf_mem_ball_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {ζ η : ℂ}
    (hζ : ζ ∈ disc) (hη : η ∈ disc) :
    volume {z | z ∈ disc ∧ ζ ∈ ball z (lam * (1 - ‖z‖)) ∧ η ∈ ball z (lam * (1 - ‖z‖))} ≤
      ENNReal.ofReal (36 * Real.pi * lam ^ 2 * (1 + lam) ^ 2 / (1 - lam) ^ 6 *
        ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2)) := by
  sorry

/-- **"Its equivalence with the condition `μ*_λ ∈ L²(𝔻)` can be checked directly"** (p. 584):
for `0 < λ < 1`, `∬ (1 − |ζ|²)²(1 − |η|²)²/|1 − ζ̄ η|² dμ dμ < ∞` iff `μ*_λ ∈ L²(𝔻)`. -/
theorem l2_criterion_localMaximal {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {μ : Measure ℂ} :
    (∫⁻ ζ in disc, ∫⁻ η in disc,
        ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) ∂μ ∂μ < ∞) ↔
      ∫⁻ z in disc, localMaximal disc lam μ z ^ (2 : ℝ) < ∞ := by
  sorry

end Disc

end BrOC
