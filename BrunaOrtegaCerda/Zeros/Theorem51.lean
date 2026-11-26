/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Zeros.Classes
import BrunaOrtegaCerda.Zeros.LogModulus
import BrunaOrtegaCerda.Zeros.Hardy
import BrunaOrtegaCerda.Disc.Decomposition
import BrunaOrtegaCerda.Basic
import BrunaOrtegaCerda.Theorem31

/-!
# Theorem 5.1 and the remarks after it (M15, §5.1, pp. 586–588)

See `blueprint/M15_Theorem51.md`, §§5–7.

* `theorem5_1_A`: zero sequences of `𝒜_p` ⟺ (6) — Theorem 3.1 for `μ = 2π ∑ δ_{a_i}` (cited by
  its pinned statement, M09), `dyadic_iff` (M14), `Δ log |f| = μ` and its converse.
* `theorem5_1_W`: zero sequences of `𝒲_p` ⟺ (7).
  - Necessity: Jensen's formula in the corrected one-sided form
    `N(r) log (R/r) ≤ ⨍_{|z| = R} log |f| + const` (the printed two-sided "`≃`" is false, E-17),
    for all `R` in a dyadic interval, then integration in `R`.
  - Sufficiency for `p > 1`: `u = 𝕂[μ]`, `u⁺ ≤ (2π)⁻¹ ∫ (1 − |ζ|²)²/|1 − ζ̄z|² dμ`
    (`log s + 1 − s ≤ 0`), the Poisson integral
    `∫₀^{2π} |1 − ζ̄ r e^{it}|^{−2} dt = 2π/(1 − r²|ζ|²)`, dyadic discretization and the
    discrete Hardy inequalities (Hardy for the averaging operator fails at `p = 1`); for `p = 1`,
    (7) = (6) and `𝒜_1 ⊂ 𝒲_1`.
* §5.1 remarks: (6) ⇒ (7) (Jensen's inequality for convex functions), the equality case, (6) ⟺ (7)
  for angularly uniform sequences, and "(7) is necessary on the radii for `𝒜_p`, `ℬ_p`"
  (sufficiency of (7) on the radii is Theorem 5.2, M16).

The implementation needs `BrOC.theorem3_1` (M09, `BrunaOrtegaCerda/Theorem31.lean`), cited by its
pinned statement in the blueprint and not imported by the scaffold.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology ComplexConjugate

noncomputable section

namespace BrOC

namespace Zeros

variable {ι : Type*}

/-! ## §1 Counting functions and `μ = 2π ∑ δ_{a_i}` -/

/-- A sequence in `𝔻` with finitely many terms in each disc `|z| ≤ r < 1` has a countable index
type. -/
theorem countable_of_finite_norm_le {a : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) : Countable ι := by
  sorry

/-- `μ(T_{kj}) = 2π n_{kj}`. -/
theorem zeroMeasure_dyadicRegion (a : ι → ℂ) (k j : ℕ) :
    zeroMeasure a (dyadicRegion k j) = ENNReal.ofReal (2 * Real.pi) * dyadicCount a k j := by
  sorry

/-- `μ(A_k) = 2π N_k`. -/
theorem zeroMeasure_dyadicAnnulus (a : ι → ℂ) (k : ℕ) :
    zeroMeasure a (dyadicAnnulus k) = ENNReal.ofReal (2 * Real.pi) * annulusCount a k := by
  sorry

/-- `N_k = ∑_{j=1}^{2^k} n_{kj}` (with `n_{kj}`, not the printed `n_{jk}`, E-07). -/
theorem annulusCount_eq_sum (a : ι → ℂ) (k : ℕ) :
    annulusCount a k = ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j := by
  sorry

/-- (6) in terms of `μ = 2π ∑ δ_{a_i}`. -/
theorem dyadicCondition_iff_zeroMeasure {p : ℝ} (hp : 0 ≤ p) (a : ι → ℂ) :
    DyadicCondition p a ↔
      ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        ∑ j ∈ Finset.Icc 1 (2 ^ k), zeroMeasure a (dyadicRegion k j) ^ p < ∞ := by
  sorry

/-! ## §2 The class `𝒜_p` -/

/-- Theorem 5.1, first part, `⇒`. -/
theorem dyadicCondition_of_memA {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} {a : ι → ℂ} (hf : MemA p f)
    (ha : IsZeroSeqOf f a) : DyadicCondition p a := by
  sorry

/-- Theorem 5.1, first part, `⇐`. -/
theorem exists_memA_of_dyadicCondition {p : ℝ} (hp : 1 ≤ p) {a : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) (h6 : DyadicCondition p a) :
    ∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a := by
  sorry

/-! ## §3 The class `𝒲_p`: necessity of (7) -/

/-- **Jensen on one annulus** (p. 587, corrected form of the printed "`N(r)(1 − r) ≃ …`"): there
is `D ≥ 0` with `2^{−k} N_k ≤ 8 ((2π)⁻¹ ∫₀^{2π} log⁺ |f(Re^{it})| dt + D)` for every `k` and every
`R ∈ [1 − 2^{−k−2}, 1 − 2^{−k−3})`. -/
theorem exists_annulusCount_le {f : ℂ → ℂ} {a : ι → ℂ} (ha : IsZeroSeqOf f a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, ∀ R ∈ Ico (1 - (2 : ℝ)⁻¹ ^ (k + 2)) (1 - (2 : ℝ)⁻¹ ^ (k + 3)),
      (2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k ≤
        ENNReal.ofReal (8 * ((2 * Real.pi)⁻¹ *
          (∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (R * exp (t * I))‖) + D)) := by
  sorry

/-- **Necessity of (7)** (p. 587), via Jensen's formula. -/
theorem radialCondition_of_memW {p : ℝ} (hp : 0 ≤ p) {f : ℂ → ℂ} {a : ι → ℂ} (hf : MemW p f)
    (ha : IsZeroSeqOf f a) : RadialCondition p a := by
  sorry

/-! ## §4 The class `𝒲_p`: sufficiency of (7) -/

/-- **`u⁺ ≲ ∫ (1 − |ζ|²)²/|1 − ζ̄z|² dμ`, pointwise** (p. 587, "because `log s + 1 − s ≤ 0`"):
`K(z, ζ) ≤ (2π)⁻¹ (1 − |ζ|²)²/|1 − ζ̄ z|²` on `𝔻 × 𝔻` (also at `ζ = z`). -/
theorem discKernel_le_poisson {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    discKernel z ζ ≤ (2 * Real.pi)⁻¹ * ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) := by
  sorry

/-- **The Poisson integral**: `∫₀^{2π} |1 − ζ̄ r e^{it}|^{−2} dt = 2π/(1 − r²|ζ|²)` (mean value
property of the harmonic function `z ↦ Re((1 + ζ̄z)/(1 − ζ̄z))`). -/
theorem lintegral_circle_inv_normSq {ζ : ℂ} (hζ : ζ ∈ disc) {r : ℝ} (hr : |r| ≤ 1) :
    ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖1 - conj ζ * circleMap 0 r t‖⁻¹ ^ 2) =
      ENNReal.ofReal (2 * Real.pi / (1 - r ^ 2 * ‖ζ‖ ^ 2)) := by
  sorry

/-- `𝕂[μ](z)⁺ ≤ (2π)⁻¹ ∫_𝔻 (1 − |ζ|²)²/|1 − ζ̄ z|² dμ(ζ)`. -/
theorem ofReal_discSolution_le (μ : Measure ℂ) {z : ℂ} (hz : z ∈ disc) :
    ENNReal.ofReal (discSolution μ z) ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
      ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂μ := by
  sorry

/-- **The circle averages of `u⁺`** (p. 587):
`∫₀^{2π} 𝕂[μ](re^{it})⁺ dt ≤ ∫_𝔻 (1 − |ζ|²)²/(1 − r²|ζ|²) dμ(ζ)`. -/
theorem lintegral_circle_discSolution_le (μ : Measure ℂ) [SFinite μ] {r : ℝ} (hr : |r| < 1) :
    ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (discSolution μ (circleMap 0 r t)) ≤
      ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / (1 - r ^ 2 * ‖ζ‖ ^ 2)) ∂μ := by
  sorry

/-- `∫_𝔻 (1 − |ζ|²)² dμ < ∞ ⟺ ∑ 2^{−2k} N_k < ∞` (p. 587), for `μ = 2π ∑ δ_{a_i}` with finitely
many `a_i = 0`. -/
theorem lintegral_one_sub_sq_zeroMeasure_lt_top_iff (a : ι → ℂ) (hfin0 : {i | a i = 0}.Finite) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂(zeroMeasure a) < ∞ ↔
      RadialCondition 1 a := by
  sorry

/-- (7) for `p ≥ 1` implies (7) for `p = 1` (Hölder; "as corresponds to `𝒲_p ⊂ 𝒲_1`"). -/
theorem radialCondition_one_of_radialCondition {p : ℝ} (hp : 1 ≤ p) {a : ι → ℂ}
    (h7 : RadialCondition p a) : RadialCondition 1 a := by
  sorry

/-- **Per-radius bound** (step of the sufficiency): for `r ∈ [1 − 2^{−m}, 1 − 2^{−m−1})`,
`∫₀^{2π} 𝕂[μ](re^{it})⁺ dt ≤ 2π (#{i : a_i = 0} + 4 ∑_{k<m} 2^{−k}N_k
  + 8 ∑_{k'} 2^{−k'} (2^{−(m+k')} N_{m+k'}))`. -/
theorem lintegral_circle_discSolution_le_dyadic {a : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) {m : ℕ} {r : ℝ}
    (hr : r ∈ Ico (1 - (2 : ℝ)⁻¹ ^ m) (1 - (2 : ℝ)⁻¹ ^ (m + 1))) :
    ∫⁻ t in Ioc 0 (2 * Real.pi),
        ENNReal.ofReal (discSolution (zeroMeasure a) (circleMap 0 r t)) ≤
      ENNReal.ofReal (2 * Real.pi) * (({i | a i = 0}.encard : ℝ≥0∞) +
        4 * ∑ k ∈ Finset.range m, (2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k +
        8 * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * ((2 : ℝ≥0∞)⁻¹ ^ (m + k) * annulusCount a (m + k))) := by
  sorry

/-- **The key estimate of the sufficiency** (p. 587), `p > 1`:
`∫₀¹ (∫₀^{2π} 𝕂[μ](re^{it})⁺ dt)^p dr < ∞` under (7). -/
theorem lintegral_circle_discSolution_rpow_lt_top {p : ℝ} (hp : 1 < p) {a : ι → ℂ}
    (ha : ∀ i, a i ∈ disc) (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) (h7 : RadialCondition p a) :
    ∫⁻ r in Ioo (0 : ℝ) 1,
      (∫⁻ t in Ioc 0 (2 * Real.pi),
        ENNReal.ofReal (discSolution (zeroMeasure a) (circleMap 0 r t))) ^ p < ∞ := by
  sorry

/-- **Sufficiency of (7)** for `p > 1`. -/
theorem exists_memW_of_radialCondition {p : ℝ} (hp : 1 < p) {a : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) (h7 : RadialCondition p a) :
    ∃ f : ℂ → ℂ, MemW p f ∧ IsZeroSeqOf f a := by
  sorry

/-- For `p = 1`, (6) and (7) coincide. -/
theorem dyadicCondition_one_iff_radialCondition_one (a : ι → ℂ) :
    DyadicCondition 1 a ↔ RadialCondition 1 a := by
  sorry

end Zeros

/-- **Theorem 5.1, first part** (p. 586). `a` is the zero sequence of a function of `𝒜_p(𝔻)` iff
(6): `∑_k 2^{−2k} ∑_{j=1}^{2^k} n_{kj}^p < ∞`. -/
theorem theorem5_1_A {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) :
    (∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a) ↔ DyadicCondition p a := by
  sorry

/-- **Theorem 5.1, second part** (p. 586). `a` is the zero sequence of a function of `𝒲_p(𝔻)` iff
(7): `∑_k 2^{−(p+1)k} N_k^p < ∞`. -/
theorem theorem5_1_W {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) :
    (∃ f : ℂ → ℂ, MemW p f ∧ IsZeroSeqOf f a) ↔ RadialCondition p a := by
  sorry

namespace Zeros

variable {ι : Type*}

/-! ## §5 Remarks after Theorem 5.1 (p. 588) -/

/-- **Jensen's inequality for convex functions** (p. 588):
`N_k^p (2^{−k})^{p−1} ≤ ∑_{j=1}^{2^k} n_{kj}^p`. -/
theorem annulusCount_rpow_le {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (k : ℕ) :
    annulusCount a k ^ p * ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p - 1) ≤
      ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j ^ p := by
  sorry

/-- **(6) is stronger than (7)** (p. 588). -/
theorem radialCondition_of_dyadicCondition {p : ℝ} (hp : 1 ≤ p) {a : ι → ℂ}
    (h6 : DyadicCondition p a) : RadialCondition p a := by
  sorry

/-- **The equality case** (p. 588), `p > 1`: equality in `annulusCount_rpow_le` forces all
`n_{kj}`, `1 ≤ j ≤ 2^k`, to be equal (to `N_k/2^k`). -/
theorem dyadicCount_eq_of_rpow_eq {p : ℝ} (hp : 1 < p) (a : ι → ℂ) (k : ℕ)
    (hN : annulusCount a k < ∞)
    (heq : annulusCount a k ^ p * ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p - 1) =
      ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j ^ p) :
    ∀ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j * 2 ^ k = annulusCount a k := by
  sorry

/-- **(6) ⟺ (7) for angularly uniform sequences** (p. 588): if `n_{kj} = N_k/2^k` for all `k, j`,
the two conditions coincide. -/
theorem dyadicCondition_iff_radialCondition_of_uniform {p : ℝ} (hp : 0 ≤ p) (a : ι → ℂ)
    (h : ∀ k, ∀ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j * 2 ^ k = annulusCount a k) :
    DyadicCondition p a ↔ RadialCondition p a := by
  sorry

/-- (7) only depends on the radii `r_i = |a_i|`. -/
theorem radialCondition_norm_iff (p : ℝ) (a : ι → ℂ) :
    RadialCondition p (fun i ↦ ((‖a i‖ : ℝ) : ℂ)) ↔ RadialCondition p a := by
  sorry

/-- **(7) is necessary on the radii** (p. 588): the radii `r_i = |a_i|` of the zeros of a function
of `ℬ_p(𝔻)` (in particular of `𝒜_p(𝔻)`) satisfy (7).  (Sufficiency: Theorem 5.2, M16.) -/
theorem radialCondition_radii_of_memB {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} {a : ι → ℂ}
    (hf : MemB p f) (ha : IsZeroSeqOf f a) : RadialCondition p (fun i ↦ ((‖a i‖ : ℝ) : ℂ)) := by
  sorry

end Zeros

end BrOC
