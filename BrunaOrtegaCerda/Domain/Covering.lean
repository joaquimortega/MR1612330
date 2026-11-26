/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Domain.Distance

/-!
# M05 — Besicovitch families of the balls `B(x, τδ(x))` and bounded overlap

See `blueprint/M05_Domains.md`, §5 (paper p. 576).

The family `{B(x, τδ(x)) : x ∈ Ω}` covers `Ω`.  By the topological Besicovitch covering theorem
(`Besicovitch.exist_disjoint_covering_families`) there are finitely many subfamilies, each made of
pairwise disjoint balls, still covering `Ω` (`BesicovitchFamilies`).  Inside one disjoint family the
enlarged balls `B(x, κτδ(x))` (`κτ < 1`) overlap at most `((κ+1)(1+κτ)/(1−κτ))ⁿ` times
(`tsum_indicator_ball_le`): if `y ∈ B(x, κτδ(x))` then `δ(x) ≃ δ(y)`, and the disjoint balls
`B(x, τδ(x))` have volume `≃ δ(y)ⁿ` and lie in `B(y, (κ+1)τ/(1−κτ) · δ(y))`.  Combined:
`BesicovitchFamilies.lintegral_le_of_forall_ball` turns a local estimate on every `B(x, τδ(x))`
into a global estimate on `Ω` (the argument of p. 576 with `κ = 3`).
-/

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal Topology

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] {Ω : Set E} {τ : ℝ}

/-- Finitely many families of pairwise disjoint balls `B(x, τδ(x))`, `x ∈ Ω`, whose union covers
`Ω` (the conclusion of Besicovitch's covering lemma, p. 576). -/
structure BesicovitchFamilies (Ω : Set E) (τ : ℝ) where
  /-- The number of families. -/
  N : ℕ
  /-- The centers of the balls of the `i`-th family. -/
  centers : Fin N → Set E
  centers_subset : ∀ i, centers i ⊆ Ω
  countable : ∀ i, (centers i).Countable
  pairwiseDisjoint : ∀ i, (centers i).PairwiseDisjoint fun x ↦ closedBall x (τ * bdist Ω x)
  cover : Ω ⊆ ⋃ i, ⋃ x ∈ centers i, ball x (τ * bdist Ω x)

theorem BesicovitchFamilies.pairwiseDisjoint_ball (B : BesicovitchFamilies Ω τ) (i : Fin B.N) :
    (B.centers i).PairwiseDisjoint fun x ↦ ball x (τ * bdist Ω x) := by
  sorry

section FiniteDimensional

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Besicovitch families exist** for every bounded open set (`τ > 0`). -/
theorem exists_besicovitchFamilies [Nontrivial E] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hτ : 0 < τ) : Nonempty (BesicovitchFamilies Ω τ) := by
  sorry

/-- **Bounded overlap.** If the balls `B(x, τδ(x))`, `x ∈ S`, are pairwise disjoint (`τ > 0`) and
`κτ < 1`, every point lies in at most `((κ+1)(1+κτ)/(1−κτ))ⁿ` of the balls `B(x, κτδ(x))`. -/
theorem tsum_indicator_ball_le {κ : ℝ} (hτ : 0 < τ) (hκτ : κ * τ < 1) {S : Set E}
    (hS : S.PairwiseDisjoint fun x ↦ ball x (τ * bdist Ω x)) (y : E) :
    ∑' x : S, (ball (x : E) (κ * τ * bdist Ω x)).indicator (1 : E → ℝ≥0∞) y ≤
      ENNReal.ofReal (((κ + 1) * (1 + κ * τ) / (1 - κ * τ)) ^ finrank ℝ E) := by
  sorry

variable [MeasurableSpace E] [BorelSpace E]

/-- Integrated form of the bounded overlap:
`∑_{x ∈ S} ∫_{B(x, κτδ(x))} F ≤ ((κ+1)(1+κτ)/(1−κτ))ⁿ ∫_Ω F` (any `F`: only superadditivity of
`∫⁻` over finite sums is used). -/
theorem tsum_lintegral_ball_le {κ : ℝ} (hτ : 0 < τ) (hκτ : κ * τ < 1) {S : Set E}
    (hS : S.PairwiseDisjoint fun x ↦ ball x (τ * bdist Ω x)) (F : E → ℝ≥0∞) :
    ∑' x : S, ∫⁻ y in ball (x : E) (κ * τ * bdist Ω x), F y ≤
      ENNReal.ofReal (((κ + 1) * (1 + κ * τ) / (1 - κ * τ)) ^ finrank ℝ E) * ∫⁻ y in Ω, F y := by
  sorry

/-- The covering inequality `∫_Ω F ≤ ∑ᵢ ∑_{x ∈ 𝓑ᵢ} ∫_{B(x, τδ(x))} F` (any `F`). -/
theorem BesicovitchFamilies.lintegral_le (B : BesicovitchFamilies Ω τ) (F : E → ℝ≥0∞) :
    ∫⁻ y in Ω, F y ≤ ∑ i, ∑' x : B.centers i, ∫⁻ y in ball (x : E) (τ * bdist Ω x), F y := by
  sorry

/-- **Local-to-global** (the argument of p. 576). If `∫_{B(x, τδ(x))} F ≤ C ∫_{B(x, κτδ(x))} G`
for every `x ∈ Ω` (`τ > 0`, `κτ < 1`), then
`∫_Ω F ≤ N · C · ((κ+1)(1+κτ)/(1−κτ))ⁿ ∫_Ω G` (no measurability of `F`, `G` needed). -/
theorem BesicovitchFamilies.lintegral_le_of_forall_ball (B : BesicovitchFamilies Ω τ) {κ : ℝ}
    (hτ : 0 < τ) (hκτ : κ * τ < 1) {F G : E → ℝ≥0∞} {C : ℝ≥0∞}
    (hloc : ∀ x ∈ Ω, ∫⁻ y in ball x (τ * bdist Ω x), F y ≤
      C * ∫⁻ y in ball x (κ * τ * bdist Ω x), G y) :
    ∫⁻ y in Ω, F y ≤ B.N * C *
      ENNReal.ofReal (((κ + 1) * (1 + κ * τ) / (1 - κ * τ)) ^ finrank ℝ E) * ∫⁻ y in Ω, G y := by
  sorry

end FiniteDimensional

end BrOC
