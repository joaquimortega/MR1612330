/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Defs

/-!
# Sanity lemmas for the statement-level definitions (M00)

See `blueprint/M00_Defs.md`.

* `bdist`: `closedBall x r ⊆ Ω` for `r < bdist Ω x`; explicit values on balls and on the disc.
  (Lipschitz continuity, positivity, comparability of `δ`: M05, `Domain/Distance.lean`.)
* `IsC2Domain`: balls (hence the disc) are `C²` domains.  (`IsC2Domain.isOpen`, `.isBounded`,
  `.ne_univ`: M05, `Domain/Balls.lean`.)
* `IsRadonOn`: `μ`-a.e. point lies in `Ω`, `σ`-finiteness on open sets, closed balls inside `Ω`
  have finite measure, restriction, sums.  `sigmaFinite_restrict`: a measure finite on the compact
  subsets of an open `Ω` (the hypothesis of the main statements, README §2.4) has `μ|_Ω`
  `σ`-finite.
* `ennreal_rpow_le_rpow_of_nonpos`: `x ↦ x ^ z` is antitone on `ℝ≥0∞` for `z ≤ 0`.
* Monotonicity in `λ` of `localMaximal` and `localPotential`, pointwise and integrated (shared by
  M06, M09, M13; moved from `Section32.lean`).
* Lower semicontinuity (hence measurability, for an arbitrary measure `μ`) of `rieszPotential`,
  `fracMaximal`, `localMaximal`, `localPotential`, via a Fatou-type lemma
  `lowerSemicontinuous_lintegral`.
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC

/-! ## Powers in `ℝ≥0∞` -/

/-- `x ↦ x ^ z` is antitone on `ℝ≥0∞` for `z ≤ 0` (Mathlib has it only on `ℝ` and `ℝ≥0`).
Shared by M03, M06, M07, M10, M11 (this file is a `module`, so both plain and module files can
import it). -/
theorem ennreal_rpow_le_rpow_of_nonpos {x y : ℝ≥0∞} {z : ℝ} (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z := by
  rw [← neg_neg z, ENNReal.rpow_neg y (-z), ENNReal.rpow_neg x (-z)]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hxy (neg_nonneg.2 hz))

section RadonOn

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A positive Borel measure on `Ω`: it does not charge the complement of `Ω` and it is finite on
the compact subsets of `Ω`.  (Not used in the main statements, which only assume local finiteness;
see `blueprint/README.md` §2.4.) -/
structure IsRadonOn (Ω : Set E) (μ : Measure E) : Prop where
  measure_compl : μ Ωᶜ = 0
  lt_top_of_isCompact : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞

end RadonOn

/-! ## The boundary distance `bdist` -/

section bdist

variable {E : Type*} [NormedAddCommGroup E] {Ω : Set E} {x : E} {r : ℝ}

/-- A closed ball of radius `r < δ(x)` around `x` lies in `Ω` (no hypothesis on `Ω`).
(The general facts on `bdist` — Lipschitz, positivity, comparability — are in M05,
`Domain/Distance.lean`.) -/
theorem closedBall_subset_of_lt_bdist (h : r < bdist Ω x) : closedBall x r ⊆ Ω :=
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A ball is a `C²` domain, with defining function `ρ(x) = ‖x − c‖² − r²` (for `r ≤ 0` the ball
is empty, a `C²` domain with `ρ ≡ 1`). -/
theorem isC2Domain_ball (c : E) (r : ℝ) : IsC2Domain (ball c r) :=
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

/-- If `μ` is finite on the compact subsets of the open set `Ω` (of a proper space), then `μ|_Ω`
is `σ`-finite.  This is the form used with the local-finiteness hypothesis of the main statements
(README §2.4); shared by M06, M09, M10. -/
theorem sigmaFinite_restrict [ProperSpace E] [OpensMeasurableSpace E] (hΩo : IsOpen Ω)
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) : SigmaFinite (μ.restrict Ω) :=
  sorry

end Radon

/-! ## Monotonicity of `μ*_λ` and `T_λ μ` in `λ` -/

section Mono

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- `μ*_λ(x)` is monotone in `λ` (since `δ(x) ≥ 0`). -/
theorem localMaximal_mono (Ω : Set E) (μ : Measure E) (x : E) {lam lam' : ℝ} (h : lam ≤ lam') :
    localMaximal Ω lam μ x ≤ localMaximal Ω lam' μ x :=
  sorry

/-- `T_λ μ(x)` is monotone in `λ` (since `δ(x) ≥ 0`). -/
theorem localPotential_mono (Ω : Set E) (μ : Measure E) (x : E) {lam lam' : ℝ} (h : lam ≤ lam') :
    localPotential Ω lam μ x ≤ localPotential Ω lam' μ x :=
  sorry

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- Integrated monotonicity of `μ*_λ` in `λ`: `∫_Ω (μ*_λ)^p ≤ ∫_Ω (μ*_{λ'})^p` for `λ ≤ λ'`. -/
theorem lintegral_localMaximal_rpow_mono (Ω : Set E) (μ : Measure E) {p : ℝ} (hp : 0 ≤ p)
    {lam lam' : ℝ} (h : lam ≤ lam') :
    ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p ≤ ∫⁻ x in Ω, localMaximal Ω lam' μ x ^ p :=
  sorry

/-- Integrated monotonicity of `T_λ μ` in `λ`: `∫_Ω (T_λ μ)^p ≤ ∫_Ω (T_{λ'} μ)^p` for `λ ≤ λ'`. -/
theorem lintegral_localPotential_rpow_mono (Ω : Set E) (μ : Measure E) {p : ℝ} (hp : 0 ≤ p)
    {lam lam' : ℝ} (h : lam ≤ lam') :
    ∫⁻ x in Ω, localPotential Ω lam μ x ^ p ≤ ∫⁻ x in Ω, localPotential Ω lam' μ x ^ p :=
  sorry

end Mono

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
