/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Defs

/-!
# Sanity lemmas for the statement-level definitions (M00)

See `blueprint/M00_Defs.md`.

* `bdist`: nonnegative, `1`-Lipschitz, positive on an open proper subset, `ball x (bdist Ω x) ⊆ Ω`,
  `closedBall x r ⊆ Ω` for `r < bdist Ω x`, explicit values on balls and on the disc.
* `IsC2Domain`: open, bounded, `Ωᶜ` nonempty; balls (hence the disc) are `C²` domains.
* `IsRadonOn`: `μ`-a.e. point lies in `Ω`, `σ`-finiteness on open sets, closed balls inside `Ω`
  have finite measure, restriction, sums.
* Lower semicontinuity (hence measurability, for an arbitrary measure `μ`) of `rieszPotential`,
  `fracMaximal`, `localMaximal`, `localPotential`, via a Fatou-type lemma
  `lowerSemicontinuous_lintegral`.
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

namespace BrOC

/-! ## The boundary distance `bdist` -/

section bdist

variable {E : Type*} [NormedAddCommGroup E] {Ω : Set E} {x y : E} {r : ℝ}

theorem bdist_nonneg (Ω : Set E) (x : E) : 0 ≤ bdist Ω x :=
  sorry

/-- `δ = bdist Ω` is `1`-Lipschitz. -/
theorem lipschitzWith_bdist (Ω : Set E) : LipschitzWith 1 (bdist Ω) :=
  sorry

theorem continuous_bdist (Ω : Set E) : Continuous (bdist Ω) :=
  sorry

/-- `|δ(x) − δ(y)| ≤ |x − y|`. -/
theorem abs_bdist_sub_bdist_le (Ω : Set E) (x y : E) : |bdist Ω x - bdist Ω y| ≤ dist x y :=
  sorry

theorem bdist_le_dist_of_notMem (hy : y ∉ Ω) : bdist Ω x ≤ dist x y :=
  sorry

theorem bdist_eq_zero_of_notMem (hx : x ∉ Ω) : bdist Ω x = 0 :=
  sorry

/-- `δ(x) > 0` at the points of an open set with nonempty complement.  (For `Ω = univ`,
`bdist univ = 0`.) -/
theorem bdist_pos (hΩ : IsOpen Ω) (hne : Ωᶜ.Nonempty) (hx : x ∈ Ω) : 0 < bdist Ω x :=
  sorry

theorem ball_bdist_subset (Ω : Set E) (x : E) : ball x (bdist Ω x) ⊆ Ω :=
  sorry

/-- A closed ball of radius `r < δ(x)` around `x` lies in `Ω` (no hypothesis on `Ω`). -/
theorem closedBall_subset_of_lt_bdist (h : r < bdist Ω x) : closedBall x r ⊆ Ω :=
  sorry

theorem mem_of_bdist_pos (h : 0 < bdist Ω x) : x ∈ Ω :=
  sorry

/-- `δ(y) ≤ δ(x) + |x − y|` and `δ(y) ≥ δ(x) − |x − y|`: on `B(x, τ δ(x))`, `δ` is comparable to
`δ(x)`. -/
theorem bdist_mem_Icc_of_mem_ball {τ : ℝ} (hy : y ∈ ball x (τ * bdist Ω x)) :
    bdist Ω y ∈ Icc ((1 - τ) * bdist Ω x) ((1 + τ) * bdist Ω x) :=
  sorry

end bdist

section bdistBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- The boundary distance in a ball: `δ(x) = r − |x − c|`. -/
theorem bdist_ball (c : E) {r : ℝ} {x : E} (hx : x ∈ ball c r) :
    bdist (ball c r) x = r - dist x c :=
  sorry

/-- The boundary distance in the unit ball: `δ(x) = 1 − ‖x‖`. -/
theorem bdist_ball_zero_one {x : E} (hx : x ∈ ball (0 : E) 1) :
    bdist (ball (0 : E) 1) x = 1 - ‖x‖ :=
  sorry

end bdistBall

/-- The boundary distance in the unit disc: `δ(z) = 1 − |z|`. -/
theorem bdist_disc {z : ℂ} (hz : z ∈ disc) : bdist disc z = 1 - ‖z‖ :=
  sorry

/-! ## `C²` domains -/

section C2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E}

theorem IsC2Domain.isOpen (h : IsC2Domain Ω) : IsOpen Ω :=
  sorry

theorem IsC2Domain.isBounded (h : IsC2Domain Ω) : Bornology.IsBounded Ω :=
  h.1

/-- A bounded set of a nontrivial space has nonempty complement. -/
theorem IsC2Domain.compl_nonempty [Nontrivial E] (h : IsC2Domain Ω) : Ωᶜ.Nonempty :=
  sorry

theorem IsC2Domain.bdist_pos [Nontrivial E] (h : IsC2Domain Ω) {x : E} (hx : x ∈ Ω) :
    0 < bdist Ω x :=
  sorry

/-- A ball is a `C²` domain, with defining function `ρ(x) = ‖x − c‖² − r²`. -/
theorem isC2Domain_ball (c : E) {r : ℝ} (hr : 0 < r) : IsC2Domain (ball c r) :=
  sorry

end C2

/-- The unit disc is a `C²` domain. -/
theorem isC2Domain_disc : IsC2Domain disc :=
  sorry

/-! ## Radon measures on `Ω` -/

section Radon

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {Ω Ω' : Set E} {μ ν : Measure E}

theorem IsRadonOn.ae_mem (h : IsRadonOn Ω μ) : ∀ᵐ x ∂μ, x ∈ Ω :=
  sorry

theorem isRadonOn_zero (Ω : Set E) : IsRadonOn Ω (0 : Measure E) :=
  sorry

theorem IsRadonOn.add (hμ : IsRadonOn Ω μ) (hν : IsRadonOn Ω ν) : IsRadonOn Ω (μ + ν) :=
  sorry

theorem IsRadonOn.smul (hμ : IsRadonOn Ω μ) (c : ℝ≥0) : IsRadonOn Ω ((c : ℝ≥0∞) • μ) :=
  sorry

/-- Restriction of a Radon measure on `Ω` to a measurable subset `Ω' ⊆ Ω`. -/
theorem IsRadonOn.restrict (h : IsRadonOn Ω μ) (hΩ' : MeasurableSet Ω') (hsub : Ω' ⊆ Ω) :
    IsRadonOn Ω' (μ.restrict Ω') :=
  sorry

theorem IsRadonOn.measure_closedBall_lt_top [ProperSpace E] (h : IsRadonOn Ω μ) {x : E} {r : ℝ}
    (hx : closedBall x r ⊆ Ω) : μ (closedBall x r) < ∞ :=
  sorry

/-- A Radon measure on an open subset of a proper space is `σ`-finite. -/
theorem IsRadonOn.sigmaFinite [ProperSpace E] [OpensMeasurableSpace E] (h : IsRadonOn Ω μ)
    (hΩ : IsOpen Ω) : SigmaFinite μ :=
  sorry

end Radon

/-! ## Lower semicontinuity and measurability of the maximal functions and potentials -/

/-- **Fatou-type lemma.** If `x ↦ f x y` is lower semicontinuous for every `y` and every `f x` is
measurable, then `x ↦ ∫⁻ f x y dμ(y)` is lower semicontinuous. -/
theorem lowerSemicontinuous_lintegral {X α : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace α] (μ : Measure α) {f : X → α → ℝ≥0∞}
    (hf : ∀ y, LowerSemicontinuous fun x ↦ f x y) (hm : ∀ x, Measurable (f x)) :
    LowerSemicontinuous fun x ↦ ∫⁻ y, f x y ∂μ :=
  sorry

section Semicontinuity

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- `x ↦ μ(B(x, r))` is lower semicontinuous, for any measure `μ`. -/
theorem lowerSemicontinuous_measure_ball (μ : Measure E) (r : ℝ) :
    LowerSemicontinuous fun x ↦ μ (ball x r) :=
  sorry

end Semicontinuity

section Potentials

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

theorem lowerSemicontinuous_rieszPotential (α : ℝ) (μ : Measure E) :
    LowerSemicontinuous (rieszPotential α μ) :=
  sorry

theorem measurable_rieszPotential (α : ℝ) (μ : Measure E) : Measurable (rieszPotential α μ) :=
  sorry

theorem lowerSemicontinuous_fracMaximal (α : ℝ) (μ : Measure E) :
    LowerSemicontinuous (fracMaximal α μ) :=
  sorry

theorem measurable_fracMaximal (α : ℝ) (μ : Measure E) : Measurable (fracMaximal α μ) :=
  sorry

theorem lowerSemicontinuous_localMaximal (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    LowerSemicontinuous (localMaximal Ω lam μ) :=
  sorry

theorem measurable_localMaximal (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    Measurable (localMaximal Ω lam μ) :=
  sorry

theorem lowerSemicontinuous_localPotential (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    LowerSemicontinuous (localPotential Ω lam μ) :=
  sorry

theorem measurable_localPotential (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    Measurable (localPotential Ω lam μ) :=
  sorry

end Potentials

end BrOC
