/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Harmonic.Maximal

/-!
# M03 (part 3): tents, Carleson function, Carleson embedding, the `A`–`C` estimate of [CMS, §6]

Blueprint: `blueprint/M03_Maximal.md`, §§6–9.

The upper half-space `ℝⁿ⁺¹₊` is modelled by `E × ℝ` (points `(y, t)`; only `t > 0` matters).

* `cone x = {(y, t) : |x − y| < t}`, `tent U = {(y, t) : t > 0, B(y, t) ⊆ U}`.
* `carlesonFn ν x = sup_{B ∋ x} ν(tent B) / |B|` (the function `C(ν̃)` of the paper, with the tent
  over `B` in place of the Carleson window `Q(B)`).
* `nontangential F x = sup_{(y,t) ∈ cone x} F(y, t)`; `ballAverage g (y, t) = avg_{B(y,t)} g`.
* `coneIntegral ν x = ∫_{cone x} t^{-n} dν(y, t)` (the function `A(ν̃)` of the paper).
* Tent estimate `ν(tent U) ≤ 5ⁿ ∫_U C(ν)` (`measure_tent_le`, Vitali), Carleson embedding
  `∫_{t>0} F dν ≤ 5ⁿ ∫ C(ν) · N F` (`lintegral_le_carlesonFn_mul_nontangential`).
* **The `A`–`C` estimate** (the direction of [CMS, §6] used in Theorem 2.1 and Lemma 3.2),
  localized: if `ν` lives on `tent U`, then `‖A(ν)‖_{L^p(E)} ≲ ‖C(ν)‖_{L^p(U)}`, `1 < p < ∞`
  (`lintegral_coneIntegral_rpow_le`).

All names live in the namespace `BrOC.Harmonic`.
-/

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

noncomputable section

namespace BrOC.Harmonic

/-! ## §6. Cones, tents and the associated maximal functions -/

section Metric

variable {E : Type*} [NormedAddCommGroup E]

/-- The cone `Γ(x) = {(y, t) : |x − y| < t}` with vertex `x`. -/
def cone (x : E) : Set (E × ℝ) :=
  {p | dist x p.1 < p.2}

/-- The tent `T̂(U) = {(y, t) : t > 0, B(y, t) ⊆ U}` over `U ⊆ E`. -/
def tent (U : Set E) : Set (E × ℝ) :=
  {p | 0 < p.2 ∧ ball p.1 p.2 ⊆ U}

/-- The nontangential maximal function `N F(x) = sup_{(y,t) ∈ Γ(x)} F(y, t)`. -/
def nontangential (F : E × ℝ → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ⨆ (p : E × ℝ) (_ : p ∈ cone x), F p

theorem mem_cone_iff_mem_ball {x : E} {p : E × ℝ} : p ∈ cone x ↔ x ∈ ball p.1 p.2 := by
  sorry

theorem tent_subset_pos (U : Set E) : tent U ⊆ {p : E × ℝ | 0 < p.2} := by
  sorry

theorem tent_mono {U V : Set E} (h : U ⊆ V) : tent U ⊆ tent V := by
  sorry

/-- `N F` is lower semicontinuous: it is the supremum over `p` of the indicators of the open balls
`B(p.1, p.2)` times the constants `F p`. -/
theorem lowerSemicontinuous_nontangential (F : E × ℝ → ℝ≥0∞) :
    LowerSemicontinuous (nontangential F) := by
  sorry

end Metric

section Measurability

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

theorem measurableSet_cone (x : E) : MeasurableSet (cone x) := by
  sorry

/-- Every tent is measurable: `tent U = {t > 0} ∩ ⋂_{z ∉ U} {t ≤ |z − y|}`, and the intersection is
closed. -/
theorem measurableSet_tent (U : Set E) : MeasurableSet (tent U) := by
  sorry

theorem measurable_nontangential (F : E × ℝ → ℝ≥0∞) : Measurable (nontangential F) := by
  sorry

end Measurability

/-- The tent over a ball lies in the Carleson window: `T̂(B(c, r)) ⊆ B(c, r) × (0, r]`
(`2t = diam B(y, t) ≤ diam B(c, r) ≤ 2r`). -/
theorem tent_ball_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    (c : E) (r : ℝ) : tent (ball c r) ⊆ ball c r ×ˢ Ioc 0 r := by
  sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Carleson function `C(ν)(x) = sup_{B ∋ x} ν(T̂(B)) / |B|` (balls `B` of `E`). -/
def carlesonFn (ν : Measure (E × ℝ)) : E → ℝ≥0∞ :=
  ballMaximal fun c r ↦ ν (tent (ball c r))

/-- The average of `g` over the ball `B(y, t)`, as a function of `(y, t)`
(it is `0` for `t ≤ 0`, where the ball is empty). -/
def ballAverage (g : E → ℝ≥0∞) (p : E × ℝ) : ℝ≥0∞ :=
  (∫⁻ y in ball p.1 p.2, g y) / volume (ball p.1 p.2)

/-- The cone integral `A(ν)(x) = ∫_{Γ(x)} t^{-n} dν(y, t)`. -/
def coneIntegral (ν : Measure (E × ℝ)) (x : E) : ℝ≥0∞ :=
  ∫⁻ p in cone x, ENNReal.ofReal p.2 ^ (-(finrank ℝ E : ℝ)) ∂ν

theorem measurable_carlesonFn (ν : Measure (E × ℝ)) : Measurable (carlesonFn ν) := by
  sorry

/-- A ball `B ∋ x` gives `ν(T̂(B)) ≤ |B| · C(ν)(x)`. -/
theorem measure_tent_ball_le (ν : Measure (E × ℝ)) {x c : E} {r : ℝ} (hx : x ∈ ball c r) :
    ν (tent (ball c r)) ≤ volume (ball c r) * carlesonFn ν x := by
  sorry

theorem measurable_ballAverage {g : E → ℝ≥0∞} (hg : Measurable g) :
    Measurable (ballAverage g) := by
  sorry

/-- The nontangential maximal function of the ball averages is at most the (uncentered)
Hardy–Littlewood maximal function: `(y, t) ∈ Γ(x)` means `x ∈ B(y, t)`. -/
theorem nontangential_ballAverage_le (g : E → ℝ≥0∞) (x : E) :
    nontangential (ballAverage g) x ≤ hlMaximal g x := by
  sorry

theorem measurable_coneIntegral (ν : Measure (E × ℝ)) [SFinite ν] :
    Measurable (coneIntegral ν) := by
  sorry

omit [FiniteDimensional ℝ E] in
/-- The cone integral of a product measure `μ ⊗ w(t) dt|_s`: for each `y`, the `t`-integral runs
over `{t ∈ s : t > |x − y|}`. -/
theorem coneIntegral_prod_withDensity (μ : Measure E) (s : Set ℝ) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) (x : E) :
    coneIntegral (μ.prod ((volume.restrict s).withDensity w)) x =
      ∫⁻ y, (∫⁻ t in Ioi (dist x y) ∩ s, w t * ENNReal.ofReal t ^ (-(finrank ℝ E : ℝ))) ∂μ := by
  sorry

/-! ## §7. The tent estimate -/

/-- One ball: `ν(T̂(5B)) ≤ 5ⁿ ∫_B C(ν)` (both sides vanish if `r ≤ 0`). -/
theorem measure_tent_five_le (ν : Measure (E × ℝ)) (c : E) (r : ℝ) :
    ν (tent (ball c (5 * r))) ≤ 5 ^ finrank ℝ E * ∫⁻ x in ball c r, carlesonFn ν x := by
  sorry

/-- The tent estimate for the points of bounded height (Vitali covering lemma). -/
theorem measure_tent_le_of_le (ν : Measure (E × ℝ)) (U : Set E) (R : ℝ) :
    ν {p | p ∈ tent U ∧ p.2 ≤ R} ≤ 5 ^ finrank ℝ E * ∫⁻ x in U, carlesonFn ν x := by
  sorry

/-- **The tent estimate**: `ν(T̂(U)) ≤ 5ⁿ ∫_U C(ν)` for every `U ⊆ E` (no openness, boundedness or
measurability of `U` is needed). -/
theorem measure_tent_le (ν : Measure (E × ℝ)) (U : Set E) :
    ν (tent U) ≤ 5 ^ finrank ℝ E * ∫⁻ x in U, carlesonFn ν x := by
  sorry

/-! ## §8. The Carleson embedding -/

/-- **Carleson embedding**: `∫_{t > 0} F dν ≤ 5ⁿ ∫ C(ν) · N F` for measurable `F ≥ 0`
(layer cake and `{F ≥ s} ∩ {t > 0} ⊆ T̂({N F ≥ s})`). -/
theorem lintegral_le_carlesonFn_mul_nontangential (ν : Measure (E × ℝ)) {F : E × ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ p in {p : E × ℝ | 0 < p.2}, F p ∂ν ≤
      5 ^ finrank ℝ E * ∫⁻ x, carlesonFn ν x * nontangential F x := by
  sorry

/-! ## §9. The `A`–`C` estimate -/

/-- Pairing the cone integral with `g` (Tonelli): `∫ A(ν) g = |B(0,1)| ∫ avg_{B(y,t)} g dν(y,t)`. -/
theorem lintegral_coneIntegral_mul (ν : Measure (E × ℝ)) [SFinite ν] {g : E → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, coneIntegral ν x * g x = volume (ball (0 : E) 1) * ∫⁻ p, ballAverage g p ∂ν := by
  sorry

/-- The pairing bound behind the `A`–`C` estimate: if `ν` lives on the tent over `U`, then
`∫ A(ν) g ≤ |B(0,1)| 5ⁿ ∫_U C(ν) · M g`. -/
theorem lintegral_coneIntegral_mul_le (ν : Measure (E × ℝ)) [SFinite ν] {U : Set E}
    (hU : ν (tent U)ᶜ = 0) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, coneIntegral ν x * g x ≤
      volume (ball (0 : E) 1) * 5 ^ finrank ℝ E *
        ∫⁻ x in U, carlesonFn ν x * hlMaximal g x := by
  sorry

/-- **The `A`–`C` estimate** ([CMS, §6], the direction used in the paper, localized to `U`): for
`1 < p < ∞` there is `C` such that for every s-finite `ν` on `E × ℝ` living on the tent over `U`,
`∫_E A(ν)^p ≤ C ∫_U C(ν)^p`. -/
theorem lintegral_coneIntegral_rpow_le [Nontrivial E] {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure (E × ℝ)) [SFinite ν] (U : Set E), ν (tent U)ᶜ = 0 →
      ∫⁻ x, coneIntegral ν x ^ p ≤ ENNReal.ofReal C * ∫⁻ x in U, carlesonFn ν x ^ p := by
  sorry

end BrOC.Harmonic
