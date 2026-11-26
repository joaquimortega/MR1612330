/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Theorem34
import BrunaOrtegaCerda.Section32
import BrunaOrtegaCerda.Section33

/-!
# §3.4 (d) ⇒ (a) for `p = 1` and §3.5 (b) ⇒ (a) (M09)

See `blueprint/M09_Section35.md` (paper pp. 577–580).

Plain file (it imports `Theorem34.lean` and M06's `Section32.lean`, which are plain).  Uses M00's
`sigmaFinite_restrict` (`Basic.lean`) and M07's Hölder lemma `lintegral_rpow_le_measure_mul`.

* `section34`: if `∫ δ² dμ < ∞` there is `u ∈ L¹(Ω)` with `Δu = μ` and `‖u‖₁ ≤ C ∫ δ² dμ`
  (`u = S μ`, the solution operator of M08; no duality).
* §3.5, **approximate solution** with the cut-off at the scale `τδ(y)` of the integration variable:
  `K(μ)(x) = ∫_Ω ψ((x − y)/(τδ(y))) Γ_{τδ(y)}(x − y) dμ(y)`, where `ψ = unitCut` and
  `Γ_s = Γ − [n = 2] log s / 2π` (for `n = 2`, `Γ_s(w) = log(|w|/s)/2π`; this replaces the
  correction `H(x, y)` of p. 579).  No derivative of `δ` is needed.  Weakly,
  `ΔK(μ) = μ + R(μ)` with `R(μ)(x) = ∫_Ω r(x, y) dμ(y)` (`remKernel`).
* Pointwise bounds: `|K(μ)| ≲ T_λ μ` (`n ≥ 3`), `|K(μ)| ≤ Ψ/2π` (`n = 2`, `Ψ = logPotential`),
  `δ² |R(μ)| ≲ T_λ μ`; and the Hölder–Fubini argument of pp. 579–580 for `Ψ ∈ L^p` (`n = 2`).
* `section35`: (b) ⇒ (a) of Theorem 3.1 for `1 ≤ p < ∞`: `u = K(μ) − S(R(μ))`.
* The integrals `∫_Ω μ(B(x, λδ(x)))^{p−1} δ(x)² dμ(x)` of the remark after Theorem 3.4 (p. 581),
  compared with `∫_Ω (T_λ μ)^p` (`n = 2`).
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

noncomputable section

namespace BrOC

/-! ## §3.4: (d) ⇒ (a) for `p = 1` -/

section Section34

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-- **§3.4** (p. 577): if `∫_Ω δ² dμ = M < ∞` there is `u ∈ L¹(Ω)` with `Δu = μ` and
`‖u‖₁ ≤ C M`, `C` depending only on `Ω`. -/
theorem section34 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) :
    ∃ C : ℝ, ∀ μ : Measure E, ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞ →
      ∃ u : E → ℝ, MemLp u 1 (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ ∧
        ∫⁻ y in Ω, ‖u y‖ₑ ≤ ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ :=
  sorry

end Section34

/-! ## The cut-off `ψ` -/

section Cut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The cut-off `ψ(w) = radialCut(‖w‖²)` (the `Φ` of p. 579): smooth, `0 ≤ ψ ≤ 1`, `ψ = 1` on
`‖w‖ ≤ 1/2`, `ψ = 0` on `‖w‖ ≥ 1`. -/
def unitCut (w : E) : ℝ :=
  radialCut (‖w‖ ^ 2)

omit [FiniteDimensional ℝ E] in
theorem contDiff_unitCut : ContDiff ℝ (⊤ : ℕ∞) (unitCut (E := E)) :=
  sorry

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem unitCut_eq_one {w : E} (hw : ‖w‖ ≤ 1 / 2) : unitCut w = 1 :=
  sorry

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem unitCut_eq_zero {w : E} (hw : 1 ≤ ‖w‖) : unitCut w = 0 :=
  sorry

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem unitCut_mem_Icc (w : E) : unitCut w ∈ Icc (0 : ℝ) 1 :=
  sorry

/-- `∇ψ` vanishes off the annulus `1/2 ≤ ‖w‖ ≤ 1` (`ψ` is locally constant there). -/
theorem gradient_unitCut_eq_zero {w : E} (hw : ‖w‖ < 1 / 2 ∨ 1 < ‖w‖) :
    gradient unitCut w = 0 :=
  sorry

/-- `Δψ` vanishes off the annulus `1/2 ≤ ‖w‖ ≤ 1`. -/
theorem laplacian_unitCut_eq_zero {w : E} (hw : ‖w‖ < 1 / 2 ∨ 1 < ‖w‖) :
    Δ (unitCut (E := E)) w = 0 :=
  sorry

theorem exists_unitCut_bound :
    ∃ C : ℝ, ∀ w : E, ‖gradient unitCut w‖ ≤ C ∧ |Δ (unitCut (E := E)) w| ≤ C :=
  sorry

/-- Chain rule: `∇_x [ψ(s⁻¹(x − y))] = s⁻¹ ∇ψ(s⁻¹(x − y))`. -/
theorem gradient_unitCut_comp (s : ℝ) (y x : E) :
    gradient (fun x ↦ unitCut (s⁻¹ • (x - y))) x = s⁻¹ • gradient unitCut (s⁻¹ • (x - y)) :=
  sorry

/-- `Δ_x [ψ(s⁻¹(x − y))] = s⁻² Δψ(s⁻¹(x − y))`. -/
theorem laplacian_unitCut_comp (s : ℝ) (y x : E) :
    Δ (fun x ↦ unitCut (s⁻¹ • (x - y))) x = s⁻¹ ^ 2 * Δ (unitCut (E := E)) (s⁻¹ • (x - y)) :=
  sorry

end Cut

/-! ## Ball inclusions for the cut-off at the scale `τδ(y)` -/

section Inclusions

variable {E : Type*} [NormedAddCommGroup E] {Ω : Set E}

/-- **Support step**: if `|x − y| ≤ τδ(y)`, `δ(y) > 0`, `τ < 1` and `τ/(1 − τ) < λ`, then
`y ∈ B(x, λδ(x))` and `δ(x) ≤ (1 + τ)δ(y)` (the hypothesis forces `τ ≥ 0`). -/
theorem mem_ball_of_dist_le_mul_bdist {τ lam : ℝ} (hτ1 : τ < 1)
    (hτlam : τ / (1 - τ) < lam) {x y : E} (hy : 0 < bdist Ω y) (h : dist x y ≤ τ * bdist Ω y) :
    y ∈ ball x (lam * bdist Ω x) ∧ bdist Ω x ≤ (1 + τ) * bdist Ω y :=
  sorry

/-- **The inclusion of the first step** (p. 580, with the cut-off at `τδ(y)`): if `τ < 1` and
`|x − y| < τδ(y)` (which forces `τ > 0`), then
`{y' : |x − y'| < τδ(y')} ⊆ B(y, 2τ/(1 − τ) · δ(y))`. -/
theorem setOf_dist_lt_subset_ball_of_dist_lt {τ : ℝ} (hτ1 : τ < 1) {x y : E}
    (h : dist x y < τ * bdist Ω y) :
    {y' | dist x y' < τ * bdist Ω y'} ⊆ ball y (2 * τ / (1 - τ) * bdist Ω y) :=
  sorry

end Inclusions

/-! ## §3.5: the approximate solution -/

section Approx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-- `Γ_s(w) = Γ(w) − [n = 2] log s / 2π`; for `n = 2`, `Γ_s(w) = log(‖w‖/s)/2π` (`w ≠ 0`, `s > 0`).
It differs from `Γ` by a constant, so `ΔΓ_s = ΔΓ`. -/
def fundSolLoc (s : ℝ) (w : E) : ℝ :=
  fundSol w - if finrank ℝ E = 2 then Real.log s / (2 * Real.pi) else 0

/-- The kernel of the approximate solution: `ψ((x − y)/(τδ(y))) Γ_{τδ(y)}(x − y)`. -/
def approxKernel (Ω : Set E) (τ : ℝ) (x y : E) : ℝ :=
  unitCut ((τ * bdist Ω y)⁻¹ • (x - y)) * fundSolLoc (τ * bdist Ω y) (x - y)

/-- The remainder kernel `r(x, y) = 2⟨∇_x ψ_s(x − y), ∇Γ(x − y)⟩ + Δ_x ψ_s(x − y) Γ_s(x − y)`,
`ψ_s = ψ(·/s)`, `s = τδ(y)` (p. 579, with `τδ(y)` in place of `τδ(x)`). -/
def remKernel (Ω : Set E) (τ : ℝ) (x y : E) : ℝ :=
  2 * (τ * bdist Ω y)⁻¹ *
      inner ℝ (gradient unitCut ((τ * bdist Ω y)⁻¹ • (x - y))) (gradient fundSol (x - y)) +
    (τ * bdist Ω y)⁻¹ ^ 2 * Δ (unitCut (E := E)) ((τ * bdist Ω y)⁻¹ • (x - y)) *
      fundSolLoc (τ * bdist Ω y) (x - y)

/-- The **approximate solution** `K(μ)(x) = ∫_Ω ψ((x − y)/(τδ(y))) Γ_{τδ(y)}(x − y) dμ(y)`. -/
def approxSol (Ω : Set E) (τ : ℝ) (μ : Measure E) (x : E) : ℝ :=
  ∫ y in Ω, approxKernel Ω τ x y ∂μ

/-- The remainder `R(μ)(x) = ∫_Ω r(x, y) dμ(y)`, so that `ΔK(μ) = μ + R(μ)`. -/
def approxRem (Ω : Set E) (τ : ℝ) (μ : Measure E) (x : E) : ℝ :=
  ∫ y in Ω, remKernel Ω τ x y ∂μ

open Classical in
/-- `log₊(τδ(y)/|x − y|)`, with the value `∞` on the diagonal. -/
def logKernel (Ω : Set E) (τ : ℝ) (x y : E) : ℝ≥0∞ :=
  if x = y then ∞ else ENNReal.ofReal (Real.log (τ * bdist Ω y / dist x y))

/-- The function `Ψ(x) = ∫_{|x − y| < τδ(y)} log(τδ(y)/|x − y|) dμ(y)` of p. 579 (cut-off at the
scale `τδ(y)`). -/
def logPotential (Ω : Set E) (τ : ℝ) (μ : Measure E) (x : E) : ℝ≥0∞ :=
  ∫⁻ y in Ω, logKernel Ω τ x y ∂μ

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- For `n = 2`, `T_λ μ(x) = μ(B(x, λδ(x)))` (`|x − y|^0 = 1`). -/
theorem localPotential_eq_measure_ball (h2 : finrank ℝ E = 2) (Ω : Set E) (lam : ℝ)
    (μ : Measure E) (x : E) : localPotential Ω lam μ x = μ (ball x (lam * bdist Ω x)) :=
  sorry

/-- `∇_x [Γ_s(x − y)] = ∇Γ(x − y)` (`Γ_s − Γ` is constant). -/
theorem gradient_fundSolLoc_comp (s : ℝ) (y x : E) :
    gradient (fun x ↦ fundSolLoc s (x - y)) x = gradient fundSol (x - y) :=
  sorry

theorem measurable_approxKernel (τ : ℝ) : Measurable (Function.uncurry (approxKernel Ω τ)) :=
  sorry

theorem measurable_remKernel (τ : ℝ) : Measurable (Function.uncurry (remKernel Ω τ)) :=
  sorry

theorem measurable_logKernel (τ : ℝ) : Measurable (Function.uncurry (logKernel Ω τ)) :=
  sorry

/-! ### Supports and the Laplacian of the kernel -/

theorem approxKernel_eq_zero {τ : ℝ} {x y : E} (hs : 0 < τ * bdist Ω y)
    (h : τ * bdist Ω y ≤ dist x y) : approxKernel Ω τ x y = 0 :=
  sorry

theorem remKernel_eq_zero {τ : ℝ} {x y : E} (hs : 0 < τ * bdist Ω y)
    (h : dist x y < τ * bdist Ω y / 2 ∨ τ * bdist Ω y < dist x y) : remKernel Ω τ x y = 0 :=
  sorry

/-- `(1 − ψ_s(x − y)) Γ_s(x − y)` is smooth in `x` (it vanishes near `x = y`). -/
theorem contDiff_approxKernel_compl {τ : ℝ} {y : E} (hs : 0 < τ * bdist Ω y) :
    ContDiff ℝ (⊤ : ℕ∞) fun x ↦
      (1 - unitCut ((τ * bdist Ω y)⁻¹ • (x - y))) * fundSolLoc (τ * bdist Ω y) (x - y) :=
  sorry

/-- `Δ_x [(1 − ψ_s(x − y)) Γ_s(x − y)] = −r(x, y)` (product rule, `ΔΓ = 0` off `0`). -/
theorem laplacian_approxKernel_compl {τ : ℝ} {y : E} (hs : 0 < τ * bdist Ω y) (x : E) :
    Δ (fun x ↦ (1 - unitCut ((τ * bdist Ω y)⁻¹ • (x - y))) * fundSolLoc (τ * bdist Ω y) (x - y))
        x = -remKernel Ω τ x y :=
  sorry

/-- **`Δ_x [ψ_s(x − y) Γ_s(x − y)] = δ_y + r(·, y)`** in the sense of distributions on `E`:
`∫ approxKernel(x, y) ΔΦ(x) dx = Φ(y) + ∫ r(x, y) Φ(x) dx` for `Φ ∈ C²_c(E)`. -/
theorem integral_approxKernel_mul_laplacian [Nontrivial E] {τ : ℝ} {y : E}
    (hs : 0 < τ * bdist Ω y) {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hΦc : HasCompactSupport Φ) :
    ∫ x, approxKernel Ω τ x y * Δ Φ x = Φ y + ∫ x, remKernel Ω τ x y * Φ x :=
  sorry

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Localization**: the `y` whose cut-off ball `B̄(y, τδ(y))` meets a compact `K ⊆ Ω` lie in a
compact subset of `Ω` (`δ(y) ≥ min_K δ/(1 + τ)`). -/
theorem exists_isCompact_approx_support [Nontrivial E] (hΩ : IsC2Domain Ω) {τ : ℝ} (hτ0 : 0 ≤ τ)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ L : Set E, IsCompact L ∧ L ⊆ Ω ∧ ∀ y ∈ Ω, ∀ x ∈ K, dist x y ≤ τ * bdist Ω y → y ∈ L :=
  sorry

/-- Fubini integrability for `K(μ)`: `(x, y) ↦ approxKernel(x, y) ΔΦ(x)` on `volume × μ|_Ω`. -/
theorem integrable_approxKernel_mul_laplacian [Nontrivial E] (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {τ : ℝ} (hτ0 : 0 < τ) {Φ : E → ℝ}
    (hΦ : IsTestFunction Ω Φ) :
    Integrable (fun q : E × E ↦ approxKernel Ω τ q.1 q.2 * Δ Φ q.1) (volume.prod (μ.restrict Ω)) :=
  sorry

/-- Fubini integrability for `R(μ)`: `(x, y) ↦ remKernel(x, y) Φ(x)` on `volume × μ|_Ω`. -/
theorem integrable_remKernel_mul (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {τ : ℝ} (hτ0 : 0 < τ) {Φ : E → ℝ}
    (hΦ : IsTestFunction Ω Φ) :
    Integrable (fun q : E × E ↦ remKernel Ω τ q.1 q.2 * Φ q.1) (volume.prod (μ.restrict Ω)) :=
  sorry

/-- **`ΔK(μ) = μ + R(μ)`** weakly on `Ω` (p. 579), for `μ` finite on the compact subsets of `Ω`. -/
theorem integral_approxSol_mul_laplacian (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {τ : ℝ} (hτ0 : 0 < τ) {Φ : E → ℝ}
    (hΦ : IsTestFunction Ω Φ) :
    ∫ x, approxSol Ω τ μ x * Δ Φ x = ∫ x, Φ x ∂μ + ∫ x in Ω, approxRem Ω τ μ x * Φ x :=
  sorry

/-! ### Pointwise bounds of the kernels -/

/-- `|r(x, y)| ≤ C s^{−2} |x − y|^{2−n}` for `|x − y| ≥ s/2`, `s = τδ(y) > 0` (`r = 0` for
`|x − y| > s`). -/
theorem exists_abs_remKernel_le (hn : 2 ≤ finrank ℝ E) :
    ∃ C : ℝ, ∀ (Ω : Set E) (τ : ℝ) (x y : E), 0 < τ * bdist Ω y →
      τ * bdist Ω y / 2 ≤ dist x y →
        |remKernel Ω τ x y| ≤ C * (τ * bdist Ω y)⁻¹ ^ 2 * dist x y ^ (2 - (finrank ℝ E : ℝ)) :=
  sorry

/-- `n ≥ 3`: `|ψ_s(x − y) Γ(x − y)| ≤ |Γ(x − y)| = ((n − 2)σ_n)⁻¹ |x − y|^{2−n}`. -/
theorem abs_approxKernel_le_of_three_le (hn : 3 ≤ finrank ℝ E) (τ : ℝ) (x y : E) :
    |approxKernel Ω τ x y| ≤
      (((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹ * dist x y ^ (2 - (finrank ℝ E : ℝ)) :=
  sorry

/-- `n = 2`: `|ψ_s(x − y) log(|x − y|/s)/2π| ≤ log₊(s/|x − y|)/2π`. -/
theorem abs_approxKernel_le_of_two (h2 : finrank ℝ E = 2) {τ : ℝ} {x y : E}
    (hs : 0 < τ * bdist Ω y) :
    ENNReal.ofReal |approxKernel Ω τ x y| ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ * logKernel Ω τ x y :=
  sorry

/-! ### Pointwise bounds of `K(μ)` and `δ² R(μ)` -/

/-- `n ≥ 3`: `|K(μ)(x)| ≤ ((n − 2)σ_n)⁻¹ T_λ μ(x)` if `τ/(1 − τ) < λ` (p. 579: "pointwise estimated
by `T_λ μ`"). -/
theorem enorm_approxSol_le_of_three_le (hn : 3 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (μ : Measure E) {τ lam : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hτlam : τ / (1 - τ) < lam)
    (x : E) :
    ‖approxSol Ω τ μ x‖ₑ ≤
      ENNReal.ofReal (((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹ * localPotential Ω lam μ x :=
  sorry

/-- `n = 2`: `|K(μ)(x)| ≤ Ψ(x)/2π`. -/
theorem enorm_approxSol_le_of_two (h2 : finrank ℝ E = 2) (hΩ : IsC2Domain Ω) (μ : Measure E)
    {τ : ℝ} (hτ0 : 0 < τ) (x : E) :
    ‖approxSol Ω τ μ x‖ₑ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ * logPotential Ω τ μ x :=
  sorry

/-- `δ(x)² |R(μ)(x)| ≤ C T_λ μ(x)` if `τ/(1 − τ) < λ` (all `n ≥ 2`; for `n = 2`,
`T_λ μ(x) = μ(B(x, λδ(x)))`). -/
theorem exists_enorm_bdist_sq_mul_approxRem_le (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    {τ lam : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hτlam : τ / (1 - τ) < lam) :
    ∃ C : ℝ, ∀ (μ : Measure E) (x : E),
      ‖bdist Ω x ^ 2 * approxRem Ω τ μ x‖ₑ ≤ ENNReal.ofReal C * localPotential Ω lam μ x :=
  sorry

/-! ### The Hölder–Fubini argument (`n = 2`, pp. 579–580) -/

/-- **The polar integral** (`n = 2`): `∫ logKernel(x, y)^p dx = 2π Γ(p + 1) 2^{−p−1} (τδ(y))²`. -/
theorem lintegral_logKernel_rpow (h2 : finrank ℝ E = 2) {τ : ℝ} (hτ0 : 0 ≤ τ) (y : E) {p : ℝ}
    (hp : 0 < p) :
    ∫⁻ x, logKernel Ω τ x y ^ p =
      ENNReal.ofReal (2 * Real.pi * Real.Gamma (p + 1) / 2 ^ (p + 1) * (τ * bdist Ω y) ^ 2) :=
  sorry

/-- **First step** (p. 579–580): `∫_Ω Ψ^p ≤ C_p τ² ∫_Ω μ(B(y, εδ(y)))^{p−1} δ(y)² dμ(y)`,
`ε = 2τ/(1 − τ)`, `C_p = 2π Γ(p + 1) 2^{−p−1}` (Hölder in `y`, Fubini, and the polar integral
`∫_{B(y, s)} log(s/|x − y|)^p dx = C_p s²`). -/
theorem lintegral_logPotential_rpow_le (h2 : finrank ℝ E = 2) (hΩ : IsC2Domain Ω)
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∫⁻ x in Ω, logPotential Ω τ μ x ^ p ≤
      ENNReal.ofReal (2 * Real.pi * Real.Gamma (p + 1) / 2 ^ (p + 1) * τ ^ 2) *
        ∫⁻ y in Ω, μ (ball y (2 * τ / (1 - τ) * bdist Ω y)) ^ (p - 1) *
          ENNReal.ofReal (bdist Ω y ^ 2) ∂μ :=
  sorry

/-- **Second step** (p. 580, "repeat the same argument"): for `λ ≥ 0`, `0 < η < 1`,
`∫_Ω μ(B(y, λδ(y)))^{p−1} δ(y)² dμ(y) ≤ (πη²)⁻¹ ∫_Ω (T_{λ'} μ)^p`, `λ' = (η + λ)/(1 − η)`
(`n = 2`; the paper takes `η = λ = ε`, `λ' = 2ε/(1 − ε)`). -/
theorem lintegral_measure_ball_rpow_mul_sq_le (h2 : finrank ℝ E = 2) (hΩo : IsOpen Ω)
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p)
    {lam η : ℝ} (hlam : 0 ≤ lam) (hη0 : 0 < η) (hη1 : η < 1) :
    ∫⁻ y in Ω, μ (ball y (lam * bdist Ω y)) ^ (p - 1) * ENNReal.ofReal (bdist Ω y ^ 2) ∂μ ≤
      ENNReal.ofReal (Real.pi * η ^ 2)⁻¹ *
        ∫⁻ x in Ω, localPotential Ω ((η + lam) / (1 - η)) μ x ^ p :=
  sorry

/-- **Converse** (`n = 2`, needed for the remark after Theorem 3.4):
`∫_Ω (T_λ μ)^p ≤ π (λ/(1 − λ))² ∫_Ω μ(B(y, 2λ/(1 − λ) · δ(y)))^{p−1} δ(y)² dμ(y)`, `λ < 1` (for
`λ ≤ 0` the left side is `0`). -/
theorem lintegral_localPotential_rpow_le_of_two (h2 : finrank ℝ E = 2) (hΩo : IsOpen Ω)
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p)
    {lam : ℝ} (hlam1 : lam < 1) :
    ∫⁻ x in Ω, localPotential Ω lam μ x ^ p ≤
      ENNReal.ofReal (Real.pi * (lam / (1 - lam)) ^ 2) *
        ∫⁻ y in Ω, μ (ball y (2 * lam / (1 - lam) * bdist Ω y)) ^ (p - 1) *
          ENNReal.ofReal (bdist Ω y ^ 2) ∂μ :=
  sorry

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The integral `∫_Ω μ(B(y, λδ(y)))^{p−1} δ(y)² dμ(y)` is monotone in `λ`. -/
theorem lintegral_measure_ball_rpow_mul_sq_mono (μ : Measure E) {p : ℝ} (hp : 1 ≤ p)
    {lam lam' : ℝ} (h : lam ≤ lam') :
    ∫⁻ y in Ω, μ (ball y (lam * bdist Ω y)) ^ (p - 1) * ENNReal.ofReal (bdist Ω y ^ 2) ∂μ ≤
      ∫⁻ y in Ω, μ (ball y (lam' * bdist Ω y)) ^ (p - 1) * ENNReal.ofReal (bdist Ω y ^ 2) ∂μ :=
  sorry

/-! ### (b) ⇒ (a) -/

/-- The cut-off scale used for a given `λ ∈ (0, 1)`: `τ = ε/(2 + ε)`, `ε = λ/(2 + λ)`, i.e. the
paper's relations `ε = 2τ/(1 − τ)` and `2ε/(1 − ε) = λ` (p. 580). -/
def approxScale (lam : ℝ) : ℝ :=
  lam / (2 + lam) / (2 + lam / (2 + lam))

theorem approxScale_spec {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    0 < approxScale lam ∧ approxScale lam < 1 ∧ approxScale lam / (1 - approxScale lam) < lam ∧
      2 * approxScale lam / (1 - approxScale lam) = lam / (2 + lam) ∧
      0 < lam / (2 + lam) ∧ lam / (2 + lam) < 1 ∧
      (lam / (2 + lam) + lam / (2 + lam)) / (1 - lam / (2 + lam)) = lam :=
  sorry

/-- Under (b), `K(μ) ∈ L^p(Ω)` (`n ≥ 3`: `|K(μ)| ≲ T_λ μ`; `n = 2`: `|K(μ)| ≤ Ψ/2π` and the two
steps of the Hölder–Fubini argument). -/
theorem memLp_approxSol (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hb : ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞) :
    MemLp (approxSol Ω (approxScale lam) μ) (ENNReal.ofReal p) (volume.restrict Ω) :=
  sorry

/-- Under (b), `δ² R(μ) ∈ L^p(Ω)`. -/
theorem memLp_bdist_sq_mul_approxRem (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hb : ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞) :
    MemLp (fun x ↦ bdist Ω x ^ 2 * approxRem Ω (approxScale lam) μ x) (ENNReal.ofReal p)
      (volume.restrict Ω) :=
  sorry

/-- **§3.5, (b) ⇒ (a)** of Theorem 3.1 (p. 579), for `1 ≤ p < ∞`: if `T_λ μ ∈ L^p(Ω)` for some
`λ ∈ (0, 1)`, there is `u ∈ L^p(Ω)` with `Δu = μ` (`u = K(μ) − S(R(μ))`). -/
theorem section35 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hb : ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞) :
    ∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ :=
  sorry

end Approx

end BrOC
