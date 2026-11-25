/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Defs

/-!
# M05 — The distance to the boundary `δ = bdist Ω`

See `blueprint/M05_Domains.md`, §1.

Elementary facts about `δ(x) = dist(x, Ωᶜ)` that hold for **every** set `Ω ⊆ E` (or every open
`Ω ≠ univ`): `δ` is `1`-Lipschitz, comparable on the balls `B(x, τδ(x))`, the ball inclusions used
in §§3.2–3.5 of the paper, compactness of `{δ ≥ ε}`, and existence of a closest boundary point
(`nearestPt`).

## Main declarations

* `BrOC.lipschitzWith_bdist`, `BrOC.continuous_bdist`, `BrOC.measurable_bdist`.
* `BrOC.bdist_comparable`: `dist x y ≤ τ δ(x) → (1 − τ) δ(x) ≤ δ(y) ≤ (1 + τ) δ(x)`.
* `BrOC.ball_subset_ball_of_dist_lt`: `B(x, bδ(x)) ⊆ B(y, (a + b)/(1 − a) δ(y))` if
  `|x − y| < aδ(x)` (the inclusions `B(x, τδ(x)) ⊆ B(y, εδ(y))` of p. 580).
* `BrOC.isCompact_setOf_le_bdist`: `{δ ≥ ε}` is a compact subset of `Ω` (`ε > 0`).
* `BrOC.nearestPt`: a closest point of `frontier Ω`.
* `BrOC.card_mul_pow_le_of_pairwiseDisjoint`: counting disjoint balls by volume.
-/

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal Topology

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] {Ω : Set E}

/-! ### Lipschitz continuity and elementary bounds -/

/-- `δ = bdist Ω` is `1`-Lipschitz. -/
theorem lipschitzWith_bdist (Ω : Set E) : LipschitzWith 1 (bdist Ω) := by
  sorry

/-- `δ = bdist Ω` is continuous. -/
theorem continuous_bdist (Ω : Set E) : Continuous (bdist Ω) := by
  sorry

/-- `δ = bdist Ω` is Borel measurable. -/
theorem measurable_bdist [MeasurableSpace E] [OpensMeasurableSpace E] (Ω : Set E) :
    Measurable (bdist Ω) := by
  sorry

theorem bdist_nonneg (Ω : Set E) (x : E) : 0 ≤ bdist Ω x := by
  sorry

/-- `δ(y) ≤ δ(x) + |x − y|`. -/
theorem bdist_le_bdist_add_dist (Ω : Set E) (x y : E) : bdist Ω y ≤ bdist Ω x + dist x y := by
  sorry

/-- `δ = 0` off `Ω`. -/
theorem bdist_eq_zero_of_notMem {x : E} (hx : x ∉ Ω) : bdist Ω x = 0 := by
  sorry

/-- `δ(x) ≤ |x − y|` for every `y ∉ Ω`. -/
theorem bdist_le_dist_of_notMem {y : E} (hy : y ∉ Ω) (x : E) : bdist Ω x ≤ dist x y := by
  sorry

/-- `B(x, cδ(x)) ⊆ Ω` for `c ≤ 1` (any set `Ω`; the ball is empty if `x ∉ Ω`). -/
theorem ball_subset_of_le_one {c : ℝ} (hc : c ≤ 1) (x : E) : ball x (c * bdist Ω x) ⊆ Ω := by
  sorry

/-- On an open set `Ω ≠ univ`, `δ > 0` exactly on `Ω`. -/
theorem bdist_pos_iff (hΩo : IsOpen Ω) (hne : Ω ≠ univ) {x : E} : 0 < bdist Ω x ↔ x ∈ Ω := by
  sorry

/-- `δ(x) > 0` for `x` in an open set `Ω ≠ univ`. -/
theorem bdist_pos (hΩo : IsOpen Ω) (hne : Ω ≠ univ) {x : E} (hx : x ∈ Ω) : 0 < bdist Ω x :=
  (bdist_pos_iff hΩo hne).2 hx

/-! ### Comparability of `δ` on the balls `B(x, τδ(x))` -/

/-- If `|x − y| ≤ τ δ(x)` then `(1 − τ) δ(x) ≤ δ(y) ≤ (1 + τ) δ(x)` (p. 575: "`δ(x) ≃ δ(y)`
whenever `|x − y| ≤ λδ(x)`"). -/
theorem bdist_comparable {τ : ℝ} {x y : E} (h : dist x y ≤ τ * bdist Ω x) :
    (1 - τ) * bdist Ω x ≤ bdist Ω y ∧ bdist Ω y ≤ (1 + τ) * bdist Ω x := by
  sorry

/-- If `|x − y| < a δ(x)` with `a < 1`, then `B(x, b δ(x)) ⊆ B(y, (a + b)/(1 − a) · δ(y))`.
With `a = b = τ` this is `B(x, τδ(x)) ⊆ B(y, εδ(y))`, `ε = 2τ/(1 − τ)` (p. 580). -/
theorem ball_subset_ball_of_dist_lt {a b : ℝ} (ha : a < 1) {x y : E}
    (h : dist x y < a * bdist Ω x) :
    ball x (b * bdist Ω x) ⊆ ball y ((a + b) / (1 - a) * bdist Ω y) := by
  sorry

/-- The points `x` with `y ∈ B(x, τδ(x))` lie in `B(y, τ/(1 − τ) · δ(y))` (`τ < 1`). -/
theorem setOf_dist_lt_subset_ball {τ : ℝ} (hτ : τ < 1) (y : E) :
    {x | dist x y < τ * bdist Ω x} ⊆ ball y (τ / (1 - τ) * bdist Ω y) := by
  sorry

/-- `{δ ≥ ε} ⊆ Ω` for `ε > 0`. -/
theorem setOf_le_bdist_subset {ε : ℝ} (hε : 0 < ε) : {x | ε ≤ bdist Ω x} ⊆ Ω := by
  sorry

open Classical in
/-- A closest boundary point of `x` (a junk value, `x` itself, when there is none). -/
def nearestPt (Ω : Set E) (x : E) : E :=
  if h : ∃ p ∈ frontier Ω, dist x p = bdist Ω x then h.choose else x

/-! ### Boundedness, compactness, closest points (finite dimension) -/

section FiniteDimensional

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For bounded `Ω`, `δ ≤ diam Ω` everywhere. -/
theorem bdist_le_diam (hΩb : Bornology.IsBounded Ω) (x : E) : bdist Ω x ≤ diam Ω := by
  sorry

/-- For bounded `Ω` and `ε > 0`, `{δ ≥ ε}` is compact (and contained in `Ω`). -/
theorem isCompact_setOf_le_bdist (hΩb : Bornology.IsBounded Ω) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {x | ε ≤ bdist Ω x} := by
  sorry

/-- Every `x ∈ Ω` (`Ω ≠ univ`) has a closest point `p ∈ ∂Ω`: `|x − p| = δ(x)`. -/
theorem exists_mem_frontier_dist_eq_bdist (hne : Ω ≠ univ) {x : E} (hx : x ∈ Ω) :
    ∃ p ∈ frontier Ω, dist x p = bdist Ω x := by
  sorry

theorem nearestPt_mem_frontier (hne : Ω ≠ univ) {x : E} (hx : x ∈ Ω) :
    nearestPt Ω x ∈ frontier Ω := by
  sorry

theorem dist_nearestPt (hne : Ω ≠ univ) {x : E} (hx : x ∈ Ω) :
    dist x (nearestPt Ω x) = bdist Ω x := by
  sorry

end FiniteDimensional

/-! ### Packing by volume -/

section Packing

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Packing by volume.** If finitely many pairwise disjoint balls `B(cᵢ, rᵢ)`, `i ∈ I`, with
radii `rᵢ ≥ ρ > 0`, lie in `B(y, P)` (`P ≥ 0`), then `#I · ρⁿ ≤ Pⁿ`. (The statement does not
involve a measure; the proof compares Lebesgue measures.) -/
theorem card_mul_pow_le_of_pairwiseDisjoint {ι : Type*} {I : Finset ι} {c : ι → E} {r : ι → ℝ}
    {y : E} {ρ P : ℝ} (hρ : 0 < ρ) (hP : 0 ≤ P) (hr : ∀ i ∈ I, ρ ≤ r i)
    (hdisj : (I : Set ι).PairwiseDisjoint fun i ↦ ball (c i) (r i))
    (hsub : ∀ i ∈ I, ball (c i) (r i) ⊆ ball y P) :
    (I.card : ℝ) * ρ ^ finrank ℝ E ≤ P ^ finrank ℝ E := by
  sorry

end Packing

end BrOC
