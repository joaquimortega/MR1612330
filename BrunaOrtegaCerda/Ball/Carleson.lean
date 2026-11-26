/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Basic
public import BrunaOrtegaCerda.Domain.Boundary

/-!
# Carleson measures on the unit ball and condition (3) (M10)

See `blueprint/M10_Theorem35.md` §2.  J. Bruna, J. Ortega-Cerdà, Ann. SNS Pisa (1997), p. 581.

`ν = δ dμ` is Carleson on `B = B(0, 1)` (`IsCarlesonOn`) iff condition (3) holds:
`∫_{|x−y| ≥ λδ(x)} δ(x)δ(y)/|x − y|ⁿ dμ(y) ≤ C` for `x ∈ B` (the "simple doubling argument" of
p. 581, here with explicit constants and for every `0 < λ < 1`).

* `sigmaFinite_restrict_of_isOpen`: `μ` finite on the compact subsets of an open `Ω` is
  `σ`-finite on `Ω`.
* `lintegral_compl_ball_edist_rpow_le`: tail integral `∫_{|x−y| ≥ ρ} |x − y|^{−s} dν ≲ ρ^{a−s}`
  from `ν(B(x, t)) ≤ K t^a` (`t ≥ ρ`, `a < s`), by dyadic annuli (any measure `ν`).
* `IsCarlesonOn.exists_measure_ball_inter_le`: Carleson bounds for balls centred at interior
  points of radius `≥ κδ(x)`.
* `cond3_of_isCarlesonOn`, `isCarlesonOn_of_cond3`, `isCarlesonOn_iff_cond3`.
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A measure finite on the compact subsets of an open set `Ω` is `σ`-finite on `Ω`. -/
theorem sigmaFinite_restrict_of_isOpen {Ω : Set E} (hΩ : IsOpen Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) : SigmaFinite (μ.restrict Ω) :=
  sorry

/-- **Tail integral** (dyadic annuli): if `ν(B(x, t)) ≤ K t^a` for all `t ≥ ρ`, with `ρ > 0`,
`a < s`, `0 ≤ s`, `K ≥ 0`, then
`∫_{|x−y| ≥ ρ} |x − y|^{−s} dν(y) ≤ 2^a/(1 − 2^{a−s}) · K ρ^{a−s}`. -/
theorem lintegral_compl_ball_edist_rpow_le {ν : Measure E} {x : E} {ρ K a s : ℝ}
    (hρ : 0 < ρ) (hs : 0 ≤ s) (has : a < s) (hK : 0 ≤ K)
    (h : ∀ t, ρ ≤ t → ν (ball x t) ≤ ENNReal.ofReal (K * t ^ a)) :
    ∫⁻ y in (ball x ρ)ᶜ, edist x y ^ (-s) ∂ν ≤
      ENNReal.ofReal ((2 : ℝ) ^ a / (1 - (2 : ℝ) ^ (a - s)) * K * ρ ^ (a - s)) :=
  sorry

/-- Carleson bounds for balls centred at interior points: if `ν` is Carleson on `B` and
`κ > 0`, then `ν(B(x, t) ∩ B) ≤ C tⁿ⁻¹` for `x ∈ B` and `t ≥ κδ(x)`
(`B(x, t) ⊆ B(ξ, (1 + κ⁻¹) t)` for a nearest boundary point `ξ`). -/
theorem IsCarlesonOn.exists_measure_ball_inter_le [Nontrivial E] {ν : Measure E}
    (h : IsCarlesonOn (ball (0 : E) 1) ν) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ ball (0 : E) 1, ∀ t : ℝ, κ * bdist (ball (0 : E) 1) x ≤ t →
      ν (ball x t ∩ ball (0 : E) 1) ≤ ENNReal.ofReal (C * t ^ ((finrank ℝ E : ℝ) - 1)) :=
  sorry

/-- If `δ dμ` is Carleson on `B`, then `∫_B δ dμ < ∞` (`B ⊆ B(ξ, 2)` for any `ξ ∈ ∂B`). -/
theorem lintegral_bdist_lt_top_of_isCarlesonOn [Nontrivial E] {μ : Measure E}
    (h : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y))) :
    ∫⁻ y in ball (0 : E) 1, ENNReal.ofReal (bdist (ball (0 : E) 1) y) ∂μ < ∞ :=
  sorry

/-- **Carleson ⇒ (3)**: if `δ dμ` is Carleson on `B` and `0 < λ < 1`, then
`∫_{B ∖ B(x, λδ(x))} δ(x) δ(y) |x − y|^{−n} dμ(y) ≤ C` for all `x ∈ B`. -/
theorem cond3_of_isCarlesonOn [Nontrivial E] {μ : Measure E}
    (hcarl : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)))
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
          ENNReal.ofReal (bdist (ball (0 : E) 1) x) * ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
            edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C :=
  sorry

/-- (3) ⇒ Carleson for radii `r < 1`: if (3) holds with the constant `C`, then for `ξ ∈ ∂B`,
`ν(B(ξ, r) ∩ B) ≤ 2ⁿ (1 + κ⁻¹) C rⁿ⁻¹`, `κ = (1 − λ)/(1 + λ)` ((3) at `x = (1 − r)ξ` and at
`x' = (1 − κr)ξ`). -/
theorem measure_ball_inter_le_of_cond3 [Nontrivial E] {μ : Measure E} {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    (hC : ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
          ENNReal.ofReal (bdist (ball (0 : E) 1) x) * ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
            edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C)
    {ξ : E} (hξ : ξ ∈ frontier (ball (0 : E) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) (ball ξ r ∩ ball (0 : E) 1) ≤
      ENNReal.ofReal (2 ^ finrank ℝ E * (1 + ((1 - lam) / (1 + lam))⁻¹) * C *
        r ^ ((finrank ℝ E : ℝ) - 1)) :=
  sorry

/-- (3) at the centre and the local finiteness of `μ` give `ν(B) < ∞`. -/
theorem withDensity_ball_lt_top_of_cond3 [Nontrivial E] {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    (hC : ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
          ENNReal.ofReal (bdist (ball (0 : E) 1) x) * ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
            edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C) :
    (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) (ball (0 : E) 1) < ∞ :=
  sorry

/-- **(3) ⇒ Carleson** (the "simple doubling argument" of p. 581): for `ξ ∈ ∂B` and `r < 1`,
condition (3) at `x = (1 − r)ξ` controls `ν(B(ξ, r) ∖ B(x, λr))`, and at
`x' = (1 − κr)ξ`, `κ = (1 − λ)/(1 + λ)`, it controls `ν(B(x, λr))`. -/
theorem isCarlesonOn_of_cond3 [Nontrivial E] {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (h3 : ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
          ENNReal.ofReal (bdist (ball (0 : E) 1) x) * ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
            edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C) :
    IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) :=
  sorry

/-- **§3.6: (3) holds iff `δ dμ` is a Carleson measure** (unit ball, any `0 < λ < 1`). -/
theorem isCarlesonOn_iff_cond3 [Nontrivial E] {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    IsCarlesonOn (ball (0 : E) 1)
        (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) ↔
      ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
        ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
            ENNReal.ofReal (bdist (ball (0 : E) 1) x) *
              ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
              edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C :=
  sorry

end BrOC
