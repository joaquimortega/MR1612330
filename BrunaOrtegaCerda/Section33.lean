/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.MeanValue
public import BrunaOrtegaCerda.Domain.Distance

/-!
# §3.3: (a) ⇒ (b) of Theorem 3.1 (M07)

See `blueprint/M07_Section33.md`.  J. Bruna, J. Ortega-Cerdà, Ann. SNS Pisa (1997), pp. 576–577.

If `Δu = μ` weakly on `Ω` and `u ∈ L^p(Ω)`, `1 ≤ p < ∞`, then the local Newtonian potential
`T_λ μ(x) = ∫_{B(x, λδ(x))} |x − y|^{2−n} dμ(y)` is in `L^p(Ω)` for every `0 < λ < 1`.

Route (README §2.7, NOTEBOOK N7-1): the paper's averaged Green formula is replaced by M02's a.e.
mean-value inequality `c T_λ μ(x) ≤ u * η_R(x) − u(x)` with `R = √λ δ(x)`; then
`|u * η_R(x)| ≤ c_E R^{−n} ∫_{B(x,R)} |u|`, the power-mean inequality, and Tonelli with
`δ(x) ≃ δ(y)` on `{|x − y| < √λ δ(x)}`.  No hypothesis on `Ω` is needed (not even openness):
`T_λ μ(x) = 0` when `δ(x) = 0`.

* `lintegral_rpow_le_measure_mul`: `(∫_S f)^p ≤ ν(S)^{p−1} ∫_S f^p` (`p ≥ 1`).
* `enorm_mollify_rpow_le`: `|u * η_R(x)|^p ≤ c_E^p |B₁|^{p−1} R^{−n} ∫_{B(x,R)} |u|^p`.
* `lintegral_indicator_bdist_rpow_le`, `lintegral_bdist_rpow_mul_lintegral_ball_le`: the Tonelli
  step.
* `exists_ae_localPotential_le`: the pointwise a.e. bound.
* `lintegral_localPotential_rpow_le`: `‖T_λ μ‖_p^p ≤ C ‖u‖_p^p`; `section33`.
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC

/-- **Power-mean inequality** (Hölder with the constant function): for `p ≥ 1`,
`(∫_S f dν)^p ≤ ν(S)^{p−1} ∫_S f^p dν`. -/
theorem lintegral_rpow_le_measure_mul {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (S : Set α) {f : α → ℝ≥0∞} (hf : AEMeasurable f (ν.restrict S)) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x in S, f x ∂ν) ^ p ≤ ν S ^ (p - 1) * ∫⁻ x in S, f x ^ p ∂ν :=
  sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The mollifier bound in `L^p` form: for `R > 0` and `p ≥ 1`,
`|u * η_R(x)|^p ≤ c_E^p |B₁|^{p−1} R^{−n} ∫_{B(x,R)} |u|^p`, `c_E = (mollifierMass E)⁻¹`. -/
theorem enorm_mollify_rpow_le [Nontrivial E] {R : ℝ} (hR : 0 < R) {u : E → ℝ} {x : E}
    (hu : AEStronglyMeasurable u (volume.restrict (ball x R))) {p : ℝ} (hp : 1 ≤ p) :
    ‖mollify R u x‖ₑ ^ p ≤
      ENNReal.ofReal (mollifierMass E)⁻¹ ^ p * volume (ball (0 : E) 1) ^ (p - 1) *
        (ENNReal.ofReal R ^ (-(finrank ℝ E : ℝ)) * ∫⁻ y in ball x R, ‖u y‖ₑ ^ p) :=
  sorry

/-- **The Tonelli kernel.** For `0 < τ < 1` and every `y`:
`∫ 1[|x − y| < τδ(x)] (τδ(x))^{−n} dx ≤ |B₁| ((1 + τ)/(1 − τ))^n`
(on the set, `δ(x) ≥ δ(y)/(1 + τ)` and `x ∈ B(y, τδ(y)/(1 − τ))`). -/
theorem lintegral_indicator_bdist_rpow_le [Nontrivial E] (Ω : Set E) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (y : E) :
    ∫⁻ x, {x | dist x y < τ * bdist Ω x}.indicator
        (fun x ↦ ENNReal.ofReal (τ * bdist Ω x) ^ (-(finrank ℝ E : ℝ))) x ≤
      volume (ball (0 : E) 1) * ENNReal.ofReal (((1 + τ) / (1 - τ)) ^ finrank ℝ E) :=
  sorry

/-- **The Tonelli step**: for `0 < τ < 1` and `g ≥ 0` a.e.-measurable on `Ω`,
`∫_Ω (τδ(x))^{−n} ∫_{B(x,τδ(x))} g(y) dy dx ≤ |B₁| ((1 + τ)/(1 − τ))^n ∫_Ω g`.
(For `δ(x) = 0` the integrand is `∞ · 0 = 0`.) -/
theorem lintegral_bdist_rpow_mul_lintegral_ball_le [Nontrivial E] {Ω : Set E} {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) {g : E → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict Ω)) :
    ∫⁻ x in Ω, ENNReal.ofReal (τ * bdist Ω x) ^ (-(finrank ℝ E : ℝ)) *
        ∫⁻ y in ball x (τ * bdist Ω x), g y ≤
      volume (ball (0 : E) 1) * ENNReal.ofReal (((1 + τ) / (1 - τ)) ^ finrank ℝ E) *
        ∫⁻ y in Ω, g y :=
  sorry

/-- **Pointwise bound** (M02's mean-value inequality with `τ = √λ`, `R = √λ δ(x)`, so that
`τR = λδ(x)`): there is `c > 0` such that whenever `Δu = μ` weakly on `Ω`, for a.e. `x` with
`δ(x) > 0`, `c T_λ μ(x) ≤ |u * η_R(x)| + |u(x)|`. -/
theorem exists_ae_localPotential_le [Nontrivial E] {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Set E) (u : E → ℝ) (μ : Measure E), IsWeakLaplacian Ω u μ →
      (∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) →
      ∀ᵐ x, 0 < bdist Ω x →
        ENNReal.ofReal c * localPotential Ω lam μ x ≤
          ‖mollify (√lam * bdist Ω x) u x‖ₑ + ‖u x‖ₑ :=
  sorry

/-- **(a) ⇒ (b), quantitative**: for `1 ≤ p` and `0 < λ < 1` there is `C` (depending on `n`,
`p`, `λ`) with `∫_Ω (T_λ μ)^p ≤ C ∫_Ω |u|^p` whenever `Δu = μ` weakly on `Ω`, `μ` finite on the
compact subsets of `Ω` and `u` a.e.-strongly measurable on `Ω`. -/
theorem exists_lintegral_localPotential_rpow_le [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ (Ω : Set E) (u : E → ℝ) (μ : Measure E), IsWeakLaplacian Ω u μ →
      (∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) →
      AEStronglyMeasurable u (volume.restrict Ω) →
      ∫⁻ x in Ω, localPotential Ω lam μ x ^ p ≤ ENNReal.ofReal C * ∫⁻ x in Ω, ‖u x‖ₑ ^ p :=
  sorry

/-- **§3.3: (a) ⇒ (b) of Theorem 3.1.**  If `Δu = μ` weakly on `Ω` with `u ∈ L^p(Ω)`,
`1 ≤ p`, then `T_λ μ ∈ L^p(Ω)` for every `0 < λ < 1`.  (No regularity of `Ω` is needed; the
hypothesis `IsOpen Ω` of the planned statement is dropped, see `blueprint/M07_Section33.md`.) -/
theorem section33 (hn : 2 ≤ finrank ℝ E) {Ω : Set E} {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict Ω)) (hΔ : IsWeakLaplacian Ω u μ)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞ :=
  sorry

end BrOC
