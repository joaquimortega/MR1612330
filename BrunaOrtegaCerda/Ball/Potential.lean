/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Ball.Green
public import BrunaOrtegaCerda.Ball.Carleson

/-!
# The Green potential on the unit ball: sufficiency in Theorem 3.5 (M10)

See `blueprint/M10_Theorem35.md` §3.  J. Bruna, J. Ortega-Cerdà, Ann. SNS Pisa (1997), p. 581.

If `δ dμ` is Carleson on `B = B(0, 1)` and condition (2) holds for some `0 < λ < 1`, then the
Green potential `G[μ](x) = ∫_B G(x, y) dμ(y)` is bounded on `B` and solves `Δ G[μ] = μ` weakly.

* near part (`|x − y| < (λ/2)δ(x)`): the near bound of `G` and the layer-cake identity turn
  `∫ |G(x, ·)| dμ` into the left side of (2) (`exists_lintegral_ball_enorm_ballGreen_le`);
* far part: the far bound of `G` and condition (3) at `λ/2`, which follows from the Carleson
  property (`exists_lintegral_compl_ball_enorm_ballGreen_le`);
* integrability of `(x, y) ↦ G(x, y) ΔΦ(x)` on `dx × μ|_B` (`integrable_ballGreen_mul_laplacian`)
  and Fubini give `∫ G[μ] ΔΦ = ∫ Φ dμ` (`isWeakLaplacian_ballGreenPotential`).
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **Green potential** of `μ` on the unit ball: `G[μ](x) = ∫_B G(x, y) dμ(y)`. -/
def ballGreenPotential (μ : Measure E) (x : E) : ℝ :=
  ∫ y in ball (0 : E) 1, ballGreen x y ∂μ

/-- **Near part**: for `0 < λ < 1` there is `C` with
`∫_{B(x, (λ/2)δ(x))} |G(x, y)| dμ(y) ≤ C ∫₀^{λδ(x)} μ(B(x, t)) t^{1−n} dt` for `x ∈ B`. -/
theorem exists_lintegral_ball_enorm_ballGreen_le (hn : 2 ≤ finrank ℝ E) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball x (lam / 2 * bdist (ball (0 : E) 1) x), ‖ballGreen x y‖ₑ ∂μ ≤
        ENNReal.ofReal C *
          ∫⁻ t in Ioo 0 (lam * bdist (ball (0 : E) 1) x),
            μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) :=
  sorry

/-- **Far part**: if `δ dμ` is Carleson on `B` and `0 < λ < 1`, there is `C` with
`∫_{B ∖ B(x, (λ/2)δ(x))} |G(x, y)| dμ(y) ≤ C` for `x ∈ B`. -/
theorem exists_lintegral_compl_ball_enorm_ballGreen_le [Nontrivial E] {μ : Measure E}
    (hcarl : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)))
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1 \ ball x (lam / 2 * bdist (ball (0 : E) 1) x),
        ‖ballGreen x y‖ₑ ∂μ ≤ ENNReal.ofReal C :=
  sorry

/-- **The Green potential is bounded**: under Carleson and (2),
`∫_B |G(x, y)| dμ(y) ≤ C` for all `x ∈ B`. -/
theorem exists_lintegral_enorm_ballGreen_le (hn : 2 ≤ finrank ℝ E) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hcarl : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)))
    (h2 : ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ r in Ioo 0 (lam * bdist (ball (0 : E) 1) x),
        μ (ball x r) * ENNReal.ofReal r ^ (1 - (finrank ℝ E : ℝ)) ≤ ENNReal.ofReal C) :
    ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1, ‖ballGreen x y‖ₑ ∂μ ≤ ENNReal.ofReal C :=
  sorry

/-- Away from the support of a test function: for `η > 0` and `1 − η < ‖y‖ ≤ 1`,
`∫_{B̄(0, 1 − 2η)} |G(x, y)| dx ≤ |B̄₁| (2/σ_n) η^{−n} (1 − ‖y‖)` (far bound with
`|x − y| ≥ η`). -/
theorem lintegral_closedBall_enorm_ballGreen_le {η : ℝ} (hη : 0 < η) {y : E} (hy1 : ‖y‖ ≤ 1)
    (hyη : 1 - η < ‖y‖) :
    ∫⁻ x in closedBall (0 : E) (1 - 2 * η), ‖ballGreen x y‖ₑ ≤
      volume (closedBall (0 : E) 1) * ENNReal.ofReal (2 / sphereArea E) *
        ENNReal.ofReal η ^ (-(finrank ℝ E : ℝ)) * ENNReal.ofReal (1 - ‖y‖) :=
  sorry

/-- **Integrability for Fubini**: if `δ dμ` is Carleson and `μ` is finite on the compact subsets
of `B`, then `(x, y) ↦ G(x, y) ΔΦ(x)` is integrable for `dx × μ|_B`, for every test function `Φ`
on `B` (split `y` into `|y| ≤ 1 − η`, where `μ` is finite and `∫|G(·, y)| ≤ 9/(2n)`, and
`|y| > 1 − η`, where `|G(x, y)| ≲ δ(y)` on `supp Φ ⊆ B̄(0, 1 − 2η)`). -/
theorem integrable_ballGreen_mul_laplacian [Nontrivial E] {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞)
    (hcarl : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)))
    {Φ : E → ℝ} (hΦ : IsTestFunction (ball (0 : E) 1) Φ) :
    Integrable (Function.uncurry fun x y ↦ ballGreen x y * Δ Φ x)
      (volume.prod (μ.restrict (ball (0 : E) 1))) :=
  sorry

/-- **The Green potential solves `Δ G[μ] = μ`** on `B`, and it is bounded there, provided
`δ dμ` is Carleson and `x ↦ ∫_B |G(x, ·)| dμ` is bounded on `B`. -/
theorem isWeakLaplacian_ballGreenPotential [Nontrivial E] {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞)
    (hcarl : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)))
    {C : ℝ} (hC : ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1, ‖ballGreen x y‖ₑ ∂μ ≤ ENNReal.ofReal C) :
    (∀ x ∈ ball (0 : E) 1, ‖ballGreenPotential μ x‖ₑ ≤ ENNReal.ofReal C) ∧
      IsWeakLaplacian (ball (0 : E) 1) (ballGreenPotential μ) μ :=
  sorry

end BrOC
