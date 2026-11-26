/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Kernel

/-!
# Theorem 3.3 and the solution operators in `L¹` (M08)

See `blueprint/M08_Kernel.md` §5–§7 (paper pp. 577–578).

* `theorem3_3`: `|Φ(x)| ≤ C δ(x)² ‖ΔΦ‖_∞` for test functions `Φ` on a bounded `C²` domain, from
  `Φ(x) = ∫ k(x, y) ΔΦ(y) dy` and `∫_Ω |k(x, y)| dy ≲ δ(x)²`.
* The **solution operators** `solFun f (y) = ∫_Ω k(x, y) f(x) dx` and
  `solMeasure μ (y) = ∫_Ω k(x, y) dμ(x)`, which replace the duality argument of p. 577–578
  (Hahn–Banach, Riesz, "σ must be absolutely continuous"): `∫ (S f) ΔΦ = ∫_Ω f Φ` and
  `Δ (S μ) = μ` weakly, by Fubini and the representation formula, with
  `‖S f‖_{L¹(Ω)} ≲ ‖δ² f‖_{L¹(Ω)}` and `‖S μ‖_{L¹(Ω)} ≲ ∫ δ² dμ` (Tonelli and
  `∫_Ω |k(x, y)| dy ≲ δ(x)²`).  The `L^p` bound for `S f`, `p > 1`, is in `Theorem34.lean`.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

section SigmaFinite

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Ω : Set E}

/-- A measure with `∫ δ² dμ < ∞` is `σ`-finite on `Ω` (`Ω` open, `Ω ≠ univ`): the sets
`{δ > 1/(k+1)}` exhaust `Ω` and have finite measure. -/
theorem sigmaFinite_restrict_of_lintegral_bdist_sq_lt_top (hΩo : IsOpen Ω) (hne : Ω ≠ univ)
    {μ : Measure E} (hμ : ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞) :
    SigmaFinite (μ.restrict Ω) :=
  sorry

/-- If `δ² f` is a.e. strongly measurable on `Ω` (`Ω` open, `Ω ≠ univ`), so is `f`
(`f = δ⁻² · δ² f` on `Ω`). -/
theorem aestronglyMeasurable_of_bdist_sq_mul (hΩo : IsOpen Ω) (hne : Ω ≠ univ) {ν : Measure E}
    {f : E → ℝ} (hf : AEStronglyMeasurable (fun x ↦ bdist Ω x ^ 2 * f x) (ν.restrict Ω)) :
    AEStronglyMeasurable f (ν.restrict Ω) :=
  sorry

end SigmaFinite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {R₁ : ℝ} {z : E → E}

/-! ## Theorem 3.3 -/

/-- `∫_Ω |k(x, y)| dy ≤ C δ(x)²` for `x ∈ Ω` (p. 578). -/
theorem IsReflection.exists_lintegral_abs_reflKernel_le (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ x ∈ Ω, ∫⁻ y in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y| ≤
      ENNReal.ofReal C * ENNReal.ofReal (bdist Ω x ^ 2) :=
  sorry

/-- **Theorem 3.3** (p. 577). For a bounded `C²` domain there is `C` such that every test function
`Φ` on `Ω` satisfies `|Φ(x)| ≤ C δ(x)² ‖ΔΦ‖_∞` for `x ∈ Ω` (here `‖ΔΦ‖_∞ ≤ M`). -/
theorem theorem3_3 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) :
    ∃ C : ℝ, ∀ Φ : E → ℝ, IsTestFunction Ω Φ → ∀ M : ℝ, (∀ y, |Δ Φ y| ≤ M) →
      ∀ x ∈ Ω, |Φ x| ≤ C * bdist Ω x ^ 2 * M :=
  sorry

/-! ## The solution operators -/

/-- The solution operator for functions: `S f (y) = ∫_Ω k(x, y) f(x) dx`. -/
def solFun (Ω : Set E) (R₁ : ℝ) (z : E → E) (f : E → ℝ) (y : E) : ℝ :=
  ∫ x in Ω, reflKernel Ω R₁ z x y * f x

/-- The solution operator for measures: `S μ (y) = ∫_Ω k(x, y) dμ(x)`. -/
def solMeasure (Ω : Set E) (R₁ : ℝ) (z : E → E) (μ : Measure E) (y : E) : ℝ :=
  ∫ x in Ω, reflKernel Ω R₁ z x y ∂μ

theorem IsReflection.aestronglyMeasurable_solFun (hz : IsReflection Ω R₁ z) {f : E → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    AEStronglyMeasurable (solFun Ω R₁ z f) (volume.restrict Ω) :=
  sorry

/-- `S f ∈ L¹(Ω)` with `‖S f‖₁ ≤ C ‖δ² f‖₁` (Tonelli and `∫_Ω |k(x, y)| dy ≲ δ(x)²`). -/
theorem IsReflection.memLp_one_solFun (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ f : E → ℝ, MemLp (fun x ↦ bdist Ω x ^ 2 * f x) 1 (volume.restrict Ω) →
      MemLp (solFun Ω R₁ z f) 1 (volume.restrict Ω) ∧
        eLpNorm (solFun Ω R₁ z f) 1 (volume.restrict Ω) ≤
          ENNReal.ofReal C * eLpNorm (fun x ↦ bdist Ω x ^ 2 * f x) 1 (volume.restrict Ω) :=
  sorry

/-- **Fubini integrability** for the solution operators: for an s-finite `ν` and `g` with
`∫_Ω δ² |g| dν < ∞`, `(y, x) ↦ k(x, y) g(x) ΔΦ(y)` is integrable on `volume × ν|_Ω`. -/
theorem IsReflection.integrable_reflKernel_mul_laplacian (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) (hz : IsReflection Ω R₁ z) {ν : Measure E} [SFinite ν] {g : E → ℝ}
    (hg : AEStronglyMeasurable g (ν.restrict Ω))
    (hgδ : ∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x ^ 2) * ‖g x‖ₑ ∂ν < ∞) {Φ : E → ℝ}
    (hΦ : IsTestFunction Ω Φ) :
    Integrable (fun q : E × E ↦ reflKernel Ω R₁ z q.2 q.1 * g q.2 * Δ Φ q.1)
      (volume.prod (ν.restrict Ω)) :=
  sorry

/-- **The weak identity for the solution operators** (Fubini and the representation formula):
`∫ (∫_Ω k(x, y) g(x) dν(x)) ΔΦ(y) dy = ∫_Ω g Φ dν`. -/
theorem IsReflection.integral_integral_reflKernel_mul_laplacian (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) (hz : IsReflection Ω R₁ z) {ν : Measure E} [SFinite ν] {g : E → ℝ}
    (hg : AEStronglyMeasurable g (ν.restrict Ω))
    (hgδ : ∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x ^ 2) * ‖g x‖ₑ ∂ν < ∞) {Φ : E → ℝ}
    (hΦ : IsTestFunction Ω Φ) :
    ∫ y, (∫ x in Ω, reflKernel Ω R₁ z x y * g x ∂ν) * Δ Φ y = ∫ x in Ω, g x * Φ x ∂ν :=
  sorry

/-- **`Δ (S f) = f`** in the sense of distributions on `Ω`: `∫ (S f) ΔΦ = ∫_Ω f Φ` for every test
function `Φ` (Fubini and the representation formula), whenever `δ² f ∈ L¹(Ω)`. -/
theorem IsReflection.integral_solFun_mul_laplacian (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) {f : E → ℝ}
    (hf : IntegrableOn (fun x ↦ bdist Ω x ^ 2 * f x) Ω) {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ) :
    ∫ y, solFun Ω R₁ z f y * Δ Φ y = ∫ x in Ω, f x * Φ x :=
  sorry

/-- `S μ ∈ L¹(Ω)` with `‖S μ‖₁ ≤ C ∫ δ² dμ` (p. 577: "`‖u‖₁ ≤ CM`"). -/
theorem IsReflection.integrable_solMeasure (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ μ : Measure E, ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞ →
      Integrable (solMeasure Ω R₁ z μ) (volume.restrict Ω) ∧
        ∫⁻ y in Ω, ‖solMeasure Ω R₁ z μ y‖ₑ ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ :=
  sorry

/-- **`Δ (S μ) = μ`** weakly on `Ω` when `∫ δ² dμ < ∞` (replaces Hahn–Banach and Riesz, p. 578). -/
theorem IsReflection.isWeakLaplacian_solMeasure (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) {μ : Measure E}
    (hμ : ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞) :
    IsWeakLaplacian Ω (solMeasure Ω R₁ z μ) μ :=
  sorry

end BrOC
