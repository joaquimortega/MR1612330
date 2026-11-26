/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Basic
import BrunaOrtegaCerda.Foundations.Radial
import BrunaOrtegaCerda.Lemma32
import BrunaOrtegaCerda.Domain.Covering

/-!
# M06: §3.2 of the paper (the parts of Theorem 3.1 proved there)

Blueprint: `blueprint/M06_Section32.md`.  Paper: pp. 575–576 (TeX l. 226–309).

Notation: `n = finrank ℝ E ≥ 2`, `δ = bdist Ω`, `μ*_λ = localMaximal Ω λ μ`,
`T_λ μ = localPotential Ω λ μ`, `ω = |B(0, 1)|`.

* **(b) ⇒ (c)**: `μ*_λ ≤ T_λ μ` pointwise (`localMaximal_le_localPotential`), hence
  `lintegral_localMaximal_rpow_lt_top`.  Both functions are monotone in `λ`
  (`localMaximal_mono`, `localPotential_mono` and the integrated forms).
* **`p = 1`** (`section32_one`): for every `λ ∈ (0, 1)`, `T_λ μ ∈ L¹(Ω) ⟺ μ*_λ ∈ L¹(Ω) ⟺
  ∫ δ² dμ < ∞`.  By Tonelli on `{(x, y) : |x − y| < λδ(x)}` (`lintegral_lintegral_ball_swap`),
  `B(y, λ/(1+λ) δ(y)) ⊆ {x : |x − y| < λδ(x)} ⊆ B(y, λ/(1−λ) δ(y))`, and
  `∫_{B(y,R)} |x − y|^{2−n} dx = (σ_n/2) R²` (`lintegral_ball_edist_rpow_two_sub`, from M01).
  The measure only matters on `Ω`: the qualitative statements assume local finiteness on `Ω`
  (README §2.4) and pass to `μ|_Ω`, which is σ-finite (`sigmaFinite_restrict`).
* **(c) ⇒ (b) for `p > 1`** (`lintegral_localPotential_rpow_le`):
  `∫_Ω (T_{λ/16} μ)^p ≤ C ∫_Ω (μ*_λ)^p` for `0 < λ ≤ 1`, by Lemma 3.2 on the balls `B(x, σδ(x))`,
  `σ = λ/8`, of Besicovitch families, and the bounded overlap of `B(x, 3σδ(x))` (M05).  The radii
  of the paper are adjusted (`SOURCE_DIFFERENCES` E-21): Lemma 3.2 is applied with `ε = σδ(x₀)`, the
  potential has parameter `σ/2`, and `5σ ≤ λ(1 − 3σ)` makes `sup_{r ≤ 5ε}` at points of
  `B(x₀, 3ε)` smaller than `μ*_λ` there.

This file is a plain (non-`module`) file because it imports the plain file
`BrunaOrtegaCerda.Lemma32`.
-/

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal Topology

noncomputable section

namespace BrOC

open Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Restriction of `μ` to `Ω` -/

/-- If `μ` is finite on the compact subsets of the open set `Ω`, then `μ|_Ω` is σ-finite. -/
theorem sigmaFinite_restrict {Ω : Set E} {μ : Measure E} (hΩo : IsOpen Ω)
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) : SigmaFinite (μ.restrict Ω) := by
  sorry

omit [FiniteDimensional ℝ E] in
/-- `T_λ μ = T_λ (μ|_Ω)` for `λ ≤ 1` (`B(x, λδ(x)) ⊆ Ω`). -/
theorem localPotential_restrict (Ω : Set E) {lam : ℝ} (hlam : lam ≤ 1) (μ : Measure E) (x : E) :
    localPotential Ω lam (μ.restrict Ω) x = localPotential Ω lam μ x := by
  sorry

omit [FiniteDimensional ℝ E] in
/-- `μ*_λ = (μ|_Ω)*_λ` for `λ ≤ 1` (`B(x, r) ⊆ Ω` for `r ≤ λδ(x)`). -/
theorem localMaximal_restrict (Ω : Set E) {lam : ℝ} (hlam : lam ≤ 1) (μ : Measure E) (x : E) :
    localMaximal Ω lam (μ.restrict Ω) x = localMaximal Ω lam μ x := by
  sorry

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `∫ δ² d(μ|_Ω) = ∫ δ² dμ` (`δ = 0` off `Ω`). -/
theorem lintegral_bdist_sq_restrict {Ω : Set E} (hΩ : MeasurableSet Ω) (μ : Measure E) :
    ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂(μ.restrict Ω) =
      ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ := by
  sorry

/-! ### Monotonicity in `λ` and the pointwise inequality `μ*_λ ≤ T_λ μ` -/

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `truncMaximal μ R x` is monotone in `R`. -/
theorem truncMaximal_mono (μ : Measure E) {R R' : ℝ} (h : R ≤ R') (x : E) :
    truncMaximal μ R x ≤ truncMaximal μ R' x := by
  sorry

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `μ*_λ(x)` is monotone in `λ` (since `δ(x) ≥ 0`). -/
theorem localMaximal_mono (Ω : Set E) (μ : Measure E) (x : E) {lam lam' : ℝ} (h : lam ≤ lam') :
    localMaximal Ω lam μ x ≤ localMaximal Ω lam' μ x := by
  sorry

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `T_λ μ(x)` is monotone in `λ` (since `δ(x) ≥ 0`). -/
theorem localPotential_mono (Ω : Set E) (μ : Measure E) (x : E) {lam lam' : ℝ} (h : lam ≤ lam') :
    localPotential Ω lam μ x ≤ localPotential Ω lam' μ x := by
  sorry

/-- Integrated monotonicity of `μ*_λ` in `λ`: `∫_Ω (μ*_λ)^p ≤ ∫_Ω (μ*_{λ'})^p` for `λ ≤ λ'`. -/
theorem lintegral_localMaximal_rpow_mono (Ω : Set E) (μ : Measure E) {p : ℝ} (hp : 0 ≤ p)
    {lam lam' : ℝ} (h : lam ≤ lam') :
    ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p ≤ ∫⁻ x in Ω, localMaximal Ω lam' μ x ^ p := by
  sorry

/-- Integrated monotonicity of `T_λ μ` in `λ`: `∫_Ω (T_λ μ)^p ≤ ∫_Ω (T_{λ'} μ)^p` for `λ ≤ λ'`. -/
theorem lintegral_localPotential_rpow_mono (Ω : Set E) (μ : Measure E) {p : ℝ} (hp : 0 ≤ p)
    {lam lam' : ℝ} (h : lam ≤ lam') :
    ∫⁻ x in Ω, localPotential Ω lam μ x ^ p ≤ ∫⁻ x in Ω, localPotential Ω lam' μ x ^ p := by
  sorry

omit [FiniteDimensional ℝ E] in
/-- **(b) ⇒ (c), pointwise** (p. 575: "`μ*_λ ≤ T_λ μ`"), for `n ≥ 2`. -/
theorem localMaximal_le_localPotential (hn : 2 ≤ finrank ℝ E) (Ω : Set E) (lam : ℝ)
    (μ : Measure E) (x : E) : localMaximal Ω lam μ x ≤ localPotential Ω lam μ x := by
  sorry

/-- Integrated form of `μ*_λ ≤ T_λ μ`. -/
theorem lintegral_localMaximal_rpow_le_localPotential (hn : 2 ≤ finrank ℝ E) (Ω : Set E)
    (lam : ℝ) (μ : Measure E) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p ≤ ∫⁻ x in Ω, localPotential Ω lam μ x ^ p := by
  sorry

/-- **(b) ⇒ (c)** of Theorem 3.1, with the same `λ` (p. 575). -/
theorem lintegral_localMaximal_rpow_lt_top (hn : 2 ≤ finrank ℝ E) {Ω : Set E} {lam : ℝ}
    {μ : Measure E} {p : ℝ} (hp : 0 ≤ p) (h : ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞) :
    ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞ := by
  sorry

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The term `r = λδ(x)` of the supremum defining `μ*_λ(x)` (p. 575: "obviously
`μ*_λ(x) ≳ μ(B(x, λδ(x))) δ(x)^{2−n}`").  No hypothesis: if `λδ(x) ≤ 0` the ball is empty. -/
theorem measure_ball_mul_le_localMaximal (Ω : Set E) (lam : ℝ) (μ : Measure E) (x : E) :
    μ (ball x (lam * bdist Ω x)) * ENNReal.ofReal (lam * bdist Ω x) ^ (2 - (finrank ℝ E : ℝ)) ≤
      localMaximal Ω lam μ x := by
  sorry

/-! ### The Newtonian kernel on balls -/

/-- `∫_{B(y,R)} |x − y|^{2−n} dx = (σ_n / 2) R²` for `n ≥ 2`, `R ≥ 0` (M01's
`lintegral_ball_edist_rpow` with `s = n − 2`; for `n = 2` the kernel is `1` and this is
`|B(y,R)|`). -/
theorem lintegral_ball_edist_rpow_two_sub (hn : 2 ≤ finrank ℝ E) (y : E) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ x in ball y R, edist x y ^ (2 - (finrank ℝ E : ℝ)) =
      ENNReal.ofReal (sphereArea E / 2 * R ^ 2) := by
  sorry

/-! ### Tonelli on the region `{(x, y) : |x − y| < λδ(x)}` -/

/-- The region `{(x, y) : |x − y| < λδ(x)}` is measurable (it is open). -/
theorem measurableSet_dist_lt_bdist (Ω : Set E) (lam : ℝ) :
    MeasurableSet {q : E × E | dist q.2 q.1 < lam * bdist Ω q.1} := by
  sorry

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The section `{x : |x − y| < λδ(x)}` lies in `Ω` (off `Ω`, `δ = 0`). -/
theorem setOf_dist_lt_subset (Ω : Set E) (lam : ℝ) (y : E) :
    {x | dist x y < lam * bdist Ω x} ⊆ Ω := by
  sorry

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `B(y, λ/(1+λ) · δ(y)) ⊆ {x : |x − y| < λδ(x)}` for `λ > 0` (p. 575: "`δ(x) ≃ δ(y)`"). -/
theorem ball_subset_setOf_dist_lt {lam : ℝ} (hlam : 0 < lam) (Ω : Set E) (y : E) :
    ball y (lam / (1 + lam) * bdist Ω y) ⊆ {x | dist x y < lam * bdist Ω x} := by
  sorry

/-- **Tonelli** for the region `{(x, y) : |x − y| < λδ(x)}` (p. 575, "an application of Fubini's
theorem"): `∫_Ω ∫_{B(x, λδ(x))} K(x, y) dμ(y) dx = ∫ ∫_{|x − y| < λδ(x)} K(x, y) dx dμ(y)`. -/
theorem lintegral_lintegral_ball_swap (Ω : Set E) (lam : ℝ) (μ : Measure E) [SFinite μ]
    {K : E → E → ℝ≥0∞} (hK : Measurable (Function.uncurry K)) :
    ∫⁻ x in Ω, ∫⁻ y in ball x (lam * bdist Ω x), K x y ∂μ =
      ∫⁻ y, (∫⁻ x in {x | dist x y < lam * bdist Ω x}, K x y) ∂μ := by
  sorry

/-! ### `p = 1`: (b) ⟺ (c) ⟺ (d) -/

/-- **`‖T_λ μ‖_{L¹(Ω)} ≲ ∫ δ² dμ`** for `λ < 1` (p. 575). -/
theorem lintegral_localPotential_le (hn : 2 ≤ finrank ℝ E) {lam : ℝ} (hlam : lam < 1) :
    ∃ C : ℝ, ∀ (Ω : Set E) (μ : Measure E) [SFinite μ],
      ∫⁻ x in Ω, localPotential Ω lam μ x ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ := by
  sorry

/-- **`∫ δ² dμ ≲ ‖T_λ μ‖_{L¹(Ω)}`** for `λ > 0` (p. 575). -/
theorem le_lintegral_localPotential (hn : 2 ≤ finrank ℝ E) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Set E) (μ : Measure E) [SFinite μ],
      ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ ≤
        ∫⁻ x in Ω, localPotential Ω lam μ x := by
  sorry

/-- **`∫ δ² dμ ≲ ‖μ*_λ‖_{L¹(Ω)}`** for `λ > 0` (p. 575: "`μ*_λ ∈ L¹(Ω)` implies again by Fubini's
theorem that (d) holds"). -/
theorem le_lintegral_localMaximal (hn : 2 ≤ finrank ℝ E) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Set E) (μ : Measure E) [SFinite μ],
      ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ ≤
        ∫⁻ x in Ω, localMaximal Ω lam μ x := by
  sorry

/-- **Theorem 3.1 for `p = 1`, the part proved in §3.2** (p. 575): for every `λ ∈ (0, 1)`,
`T_λ μ ∈ L¹(Ω) ⟺ ∫ δ² dμ < ∞` and `μ*_λ ∈ L¹(Ω) ⟺ ∫ δ² dμ < ∞` (`μ` finite on compact subsets of
the open set `Ω`). -/
theorem section32_one (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩo : IsOpen Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ x in Ω, localPotential Ω lam μ x < ∞ ↔ ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞) ∧
      (∫⁻ x in Ω, localMaximal Ω lam μ x < ∞ ↔
        ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞) := by
  sorry

/-! ### `p > 1`: (c) ⇒ (b) via Lemma 3.2 and Besicovitch -/

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- On `B(x₀, σδ(x₀))`, the potential `T_τ μ` (with `τ(1 + σ) ≤ σ`) is bounded by the inner
integral of Lemma 3.2 with `ε = σδ(x₀)`: `B(x, τδ(x)) ⊆ B̄(x, σδ(x₀))` as `δ(x) ≤ (1 + σ)δ(x₀)`. -/
theorem localPotential_le_lintegral_closedBall (Ω : Set E) (μ : Measure E) {σ τ : ℝ}
    (hτ : 0 ≤ τ) (hτσ : τ * (1 + σ) ≤ σ) {x₀ x : E} (hx : x ∈ ball x₀ (σ * bdist Ω x₀)) :
    localPotential Ω τ μ x ≤
      ∫⁻ y in closedBall x (σ * bdist Ω x₀), edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ := by
  sorry

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- On `B(x₀, 3σδ(x₀))`, the right-hand side integrand of Lemma 3.2 with `ε = σδ(x₀)` is bounded
by `μ*_λ` as soon as `5σ ≤ λ(1 − 3σ)`: there `δ(x) ≥ (1 − 3σ)δ(x₀)`, so `5ε ≤ λδ(x)`. -/
theorem truncMaximal_le_localMaximal (Ω : Set E) (μ : Measure E) {σ lam : ℝ} (hlam : 0 ≤ lam)
    (h5 : 5 * σ ≤ lam * (1 - 3 * σ)) {x₀ x : E} (hx : x ∈ ball x₀ (3 * (σ * bdist Ω x₀))) :
    truncMaximal μ (5 * (σ * bdist Ω x₀)) x ≤ localMaximal Ω lam μ x := by
  sorry

/-- **Lemma 3.2 on the ball `B(x₀, σδ(x₀))`** (p. 576, "which by Lemma 3.2 is dominated by"),
with the radii corrected (E-21): for `0 ≤ τ`, `τ(1 + σ) ≤ σ`, `0 ≤ λ`, `5σ ≤ λ(1 − 3σ)`,
`∫_{B(x₀, σδ(x₀))} (T_τ μ)^p ≤ C_p ∫_{B(x₀, 3σδ(x₀))} (μ*_λ)^p`. -/
theorem lintegral_ball_localPotential_rpow_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, ∀ (Ω : Set E) (μ : Measure E) (σ τ lam : ℝ), 0 ≤ τ → τ * (1 + σ) ≤ σ → 0 ≤ lam →
      5 * σ ≤ lam * (1 - 3 * σ) → ∀ x₀ : E,
        ∫⁻ x in ball x₀ (σ * bdist Ω x₀), localPotential Ω τ μ x ^ p ≤
          ENNReal.ofReal C * ∫⁻ x in ball x₀ (3 * σ * bdist Ω x₀), localMaximal Ω lam μ x ^ p := by
  sorry

/-- **(c) ⇒ (b) for `1 < p`, quantitative** (p. 576): for `0 < λ ≤ 1`,
`∫_Ω (T_{λ/16} μ)^p ≤ C ∫_Ω (μ*_λ)^p`, with `C` depending on `Ω`, `p`, `λ` only. -/
theorem lintegral_localPotential_rpow_le (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {p : ℝ} (hp : 1 < p) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) :
    ∃ C : ℝ, ∀ μ : Measure E,
      ∫⁻ x in Ω, localPotential Ω (lam / 16) μ x ^ p ≤
        ENNReal.ofReal C * ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p := by
  sorry

/-- **(c) ⇒ (b)** of Theorem 3.1 for every `1 ≤ p` (p. 576 for `p > 1`, `section32_one` for
`p = 1`): if `μ*_λ ∈ L^p(Ω)` for some `λ ∈ (0, 1)`, then `T_{λ/16} μ ∈ L^p(Ω)` (`μ` finite on
compact subsets of `Ω`; only used for `p = 1`). -/
theorem lintegral_localPotential_rpow_lt_top_of_localMaximal (hn : 2 ≤ finrank ℝ E)
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (h : ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞) :
    ∫⁻ x in Ω, localPotential Ω (lam / 16) μ x ^ p < ∞ := by
  sorry

end BrOC
