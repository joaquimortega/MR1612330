/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Harmonic.LayerCake

/-!
# M03 (part 2): the uncentered Hardy–Littlewood maximal theorem on `E`

Blueprint: `blueprint/M03_Maximal.md`, §§4–5.

* `ballMaximal φ x = sup_{B(c, r) ∋ x} φ(c, r) / |B(c, r)|`, the uncentered maximal operator of a
  ball function; it is lower semicontinuous, hence measurable.
* `hlMaximal g = ballMaximal (∫_{B(c,r)} g)`, the uncentered Hardy–Littlewood maximal function of
  `g : E → ℝ≥0∞`.
* Weak type `(1, 1)` with constant `5ⁿ` (Vitali covering lemma, no measurability of `g` needed):
  `mul_volume_lt_hlMaximal_le`.
* Strong type `(q, q)`, `1 < q < ∞`, with constant `2^q 5ⁿ q / (q - 1)`, by the layer cake formula
  (no interpolation theorem): `lintegral_hlMaximal_rpow_le`.

All names live in the namespace `BrOC.Harmonic`.
-/

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

noncomputable section

namespace BrOC.Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## §4. The uncentered maximal operator of a ball function -/

/-- The uncentered maximal operator of a ball function `φ`:
`ballMaximal φ x = sup { φ(c, r) / |B(c, r)| : x ∈ B(c, r) }`. -/
def ballMaximal (φ : E → ℝ → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ⨆ (c : E) (r : ℝ) (_ : x ∈ ball c r), φ c r / volume (ball c r)

/-- The uncentered Hardy–Littlewood maximal function of `g : E → ℝ≥0∞`:
`M g(x) = sup_{B ∋ x} |B|⁻¹ ∫_B g`. -/
def hlMaximal (g : E → ℝ≥0∞) : E → ℝ≥0∞ :=
  ballMaximal fun c r ↦ ∫⁻ y in ball c r, g y

/-- Each ball containing `x` gives a lower bound for `ballMaximal φ x`. -/
theorem le_ballMaximal (φ : E → ℝ → ℝ≥0∞) {x c : E} {r : ℝ} (hx : x ∈ ball c r) :
    φ c r / volume (ball c r) ≤ ballMaximal φ x := by
  sorry

/-- `ballMaximal φ` is lower semicontinuous: it is a supremum of the lower semicontinuous
functions `(ball c r).indicator (fun _ ↦ φ c r / |B(c, r)|)`. -/
theorem lowerSemicontinuous_ballMaximal (φ : E → ℝ → ℝ≥0∞) :
    LowerSemicontinuous (ballMaximal φ) := by
  sorry

theorem measurable_ballMaximal (φ : E → ℝ → ℝ≥0∞) : Measurable (ballMaximal φ) := by
  sorry

theorem measurable_hlMaximal (g : E → ℝ≥0∞) : Measurable (hlMaximal g) := by
  sorry

/-- The average of `g` over a ball containing `x` is at most `M g(x)`. -/
theorem le_hlMaximal (g : E → ℝ≥0∞) {x c : E} {r : ℝ} (hx : x ∈ ball c r) :
    (∫⁻ y in ball c r, g y) / volume (ball c r) ≤ hlMaximal g x := by
  sorry

/-- Subadditivity: `M (g₁ + g₂) ≤ M g₁ + M g₂`. -/
theorem hlMaximal_add_le {g₁ : E → ℝ≥0∞} (hg₁ : Measurable g₁) (g₂ : E → ℝ≥0∞) (x : E) :
    hlMaximal (g₁ + g₂) x ≤ hlMaximal g₁ x + hlMaximal g₂ x := by
  sorry

/-- A pointwise bound passes to the maximal function: `g ≤ s` implies `M g ≤ s`. -/
theorem hlMaximal_le_of_le {g : E → ℝ≥0∞} {s : ℝ≥0∞} (hg : ∀ y, g y ≤ s) (x : E) :
    hlMaximal g x ≤ s := by
  sorry

/-! ## §5. The maximal theorem -/

/-- The Vitali covering lemma in measure form: a family of balls with bounded radii has a countable
disjoint subfamily whose total volume is at least `5⁻ⁿ` times the volume of the union. -/
theorem exists_disjoint_volume_biUnion_le {ι : Type*} (t : Set ι) (c : ι → E) (r : ι → ℝ)
    (R : ℝ) (hr : ∀ i ∈ t, 0 < r i) (hR : ∀ i ∈ t, r i ≤ R) :
    ∃ u ⊆ t, u.Countable ∧ u.PairwiseDisjoint (fun i ↦ ball (c i) (r i)) ∧
      volume (⋃ i ∈ t, ball (c i) (r i)) ≤
        5 ^ finrank ℝ E * ∑' i : u, volume (ball (c i) (r i)) := by
  sorry

/-- **Weak type `(1, 1)`** of the uncentered maximal function, by the Vitali covering lemma:
`s · |{M g > s}| ≤ 5ⁿ ∫ g`. -/
theorem mul_volume_lt_hlMaximal_le [Nontrivial E] (g : E → ℝ≥0∞) (s : ℝ≥0∞) :
    s * volume {x | s < hlMaximal g x} ≤ 5 ^ finrank ℝ E * ∫⁻ y, g y := by
  sorry

/-- The splitting step of the Marcinkiewicz argument: the level set `{M g > s}` is controlled by
the part of `g` above `s / 2`. -/
theorem mul_volume_lt_hlMaximal_le_indicator [Nontrivial E] {g : E → ℝ≥0∞} (hg : Measurable g)
    (s : ℝ) :
    ENNReal.ofReal s * volume {x | ENNReal.ofReal s < hlMaximal g x} ≤
      2 * 5 ^ finrank ℝ E * ∫⁻ y, {y | ENNReal.ofReal s < 2 * g y}.indicator g y := by
  sorry

/-- **The Hardy–Littlewood maximal theorem** in `L^q(E)`, `1 < q < ∞`:
`∫ (M g)^q ≤ 2^q 5ⁿ q/(q - 1) ∫ g^q`. -/
theorem lintegral_hlMaximal_rpow_le [Nontrivial E] {q : ℝ} (hq : 1 < q) {g : E → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, hlMaximal g x ^ q ≤
      ENNReal.ofReal (2 ^ q * 5 ^ finrank ℝ E * q / (q - 1)) * ∫⁻ x, g x ^ q := by
  sorry

end BrOC.Harmonic
