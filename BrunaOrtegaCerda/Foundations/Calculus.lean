/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Basic

/-!
# Laplacian calculus on `E`, Green's symmetric identity, Taylor's formula (M01)

See `blueprint/M01_Fundamental.md` §1.

Mathlib's Laplacian `Δ` (`InnerProductSpace.Laplacian`) comes with linearity and the formula in an
orthonormal basis.  Here:

* support: `Δf = 0` off `tsupport f`, `Δ` preserves compact support, `Δ` of a `C^{k+2}` function
  is `C^k`, `Δ` of a `C²` function on an open set is continuous there;
* composition with the affine maps `y ↦ x − y`, `y ↦ y − x` and with `y ↦ c • y`;
* the radial formula `Δ (g ∘ ‖·‖²) = 4 ‖x‖² g'' + 2 n g'` (`n = finrank ℝ E`);
* the product rule `Δ(fg) = f Δg + 2 ⟪∇f, ∇g⟫ + g Δf`;
* **Green's symmetric identity** `∫ f ΔΦ = ∫ Δf Φ` for `f ∈ C²(U)` and `Φ ∈ C²_c` with
  `tsupport Φ ⊆ U`;
* **Taylor's formula** of order two with a bound on the third derivative along a segment.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian ContDiff

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Support and regularity of `Δ f` -/

theorem laplacian_eq_zero_of_notMem_tsupport {f : E → ℝ} {x : E} (hx : x ∉ tsupport f) :
    Δ f x = 0 :=
  sorry

theorem tsupport_laplacian_subset (f : E → ℝ) : tsupport (Δ f) ⊆ tsupport f :=
  sorry

theorem hasCompactSupport_laplacian {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (Δ f) :=
  sorry

/-- `Δ` maps `C^{k+2}` to `C^k`. -/
theorem contDiff_laplacian {f : E → ℝ} {k : ℕ∞} (hf : ContDiff ℝ ((k : WithTop ℕ∞) + 2) f) :
    ContDiff ℝ k (Δ f) :=
  sorry

/-- The Laplacian of a function that is `C²` on an open set is continuous there. -/
theorem continuousOn_laplacian {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f U) : ContinuousOn (Δ f) U :=
  sorry

/-! ## Composition with affine maps -/

/-- `Δ_y [f(x − y)] = (Δf)(x − y)` (no regularity needed). -/
theorem laplacian_comp_sub_left (f : E → ℝ) (x y : E) :
    Δ (fun y ↦ f (x - y)) y = Δ f (x - y) :=
  sorry

/-- `Δ_y [f(y − x)] = (Δf)(y − x)` (no regularity needed). -/
theorem laplacian_comp_sub_right (f : E → ℝ) (x y : E) :
    Δ (fun y ↦ f (y - x)) y = Δ f (y - x) :=
  sorry

/-- `Δ [f(c • ·)](y) = c² (Δf)(c • y)` (no regularity needed). -/
theorem laplacian_comp_smul (f : E → ℝ) (c : ℝ) (y : E) :
    Δ (fun y ↦ f (c • y)) y = c ^ 2 * Δ f (c • y) :=
  sorry

/-! ## Radial functions and products -/

/-- **Radial Laplacian** in the variable `t = ‖x‖²`:
`Δ [g(‖·‖²)](x) = 4 ‖x‖² g''(‖x‖²) + 2 n g'(‖x‖²)`. -/
theorem laplacian_comp_normSq {g : ℝ → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g (‖x‖ ^ 2)) :
    Δ (fun y : E ↦ g (‖y‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * deriv (deriv g) (‖x‖ ^ 2) + 2 * finrank ℝ E * deriv g (‖x‖ ^ 2) :=
  sorry

/-- **Product rule** `Δ(fg) = f Δg + 2 ⟪∇f, ∇g⟫ + g Δf`. -/
theorem laplacian_mul {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ f y * g y) x =
      f x * Δ g x + 2 * inner ℝ (gradient f x) (gradient g x) + g x * Δ f x :=
  sorry

/-- `Δg(x) = ∑ᵢ ∂_{bᵢ}(∂_{bᵢ} g)(x)` for any orthonormal basis `b` and `g` `C²` at `x`. -/
theorem laplacian_eq_sum_fderiv_fderiv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    Δ g x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) :=
  sorry

/-! ## Green's symmetric identity -/

/-- Green's identity in one direction `v`: `∫ f ∂_v∂_vΦ = ∫ ∂_v∂_v f Φ` (two integrations by
parts), for `f ∈ C²(U)`, `Φ ∈ C²_c` with `tsupport Φ ⊆ U`. -/
theorem integral_mul_fderiv_fderiv_eq [MeasurableSpace E] [BorelSpace E] {U : Set E}
    (hU : IsOpen U) {f Φ : E → ℝ} (hf : ContDiffOn ℝ 2 f U) (hΦ : ContDiff ℝ 2 Φ)
    (hΦc : HasCompactSupport Φ) (hΦU : tsupport Φ ⊆ U) (v : E) :
    ∫ x, f x * fderiv ℝ (fun y ↦ fderiv ℝ Φ y v) x v =
      ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v * Φ x :=
  sorry

/-- **Green's symmetric identity.** If `f` is `C²` on an open set `U` and `Φ` is `C²` with compact
support inside `U`, then `∫ f ΔΦ = ∫ Δf Φ` (both integrands are integrable). -/
theorem integral_mul_laplacian_eq [MeasurableSpace E] [BorelSpace E] {U : Set E} (hU : IsOpen U)
    {f Φ : E → ℝ} (hf : ContDiffOn ℝ 2 f U) (hΦ : ContDiff ℝ 2 Φ) (hΦc : HasCompactSupport Φ)
    (hΦU : tsupport Φ ⊆ U) :
    ∫ x, f x * Δ Φ x = ∫ x, Δ f x * Φ x :=
  sorry

/-- Integrability companion of Green's identity: a function continuous on an open set `U` times
a continuous function with compact support in `U` is integrable. -/
theorem integrable_mul_of_continuousOn [MeasurableSpace E] [BorelSpace E] {U : Set E}
    (hU : IsOpen U) {f φ : E → ℝ} (hf : ContinuousOn f U) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) : Integrable fun x ↦ f x * φ x :=
  sorry

end BrOC

/-! ## Second directional derivatives; Taylor's formula of order two -/

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second derivative on the diagonal: `D²g(x)(v, v) = ∂_v(∂_v g)(x)` for `g` `C²` at `x`. -/
theorem iteratedFDeriv_two_apply_same {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) (v : E) :
    iteratedFDeriv ℝ 2 g x ![v, v] = fderiv ℝ (fun y ↦ fderiv ℝ g y v) x v :=
  sorry

/-- **Taylor's formula** with a bound `M` on `‖D³f‖` along the segment `[a, b]`:
`|f(b) − f(a) − Df(a)(b − a) − ½ D²f(a)(b − a, b − a)| ≤ (M / 6) ‖b − a‖³`. -/
theorem abs_sub_taylor_two_le {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ContDiffOn ℝ 3 f U)
    {a b : E} (hab : segment ℝ a b ⊆ U) {M : ℝ}
    (hM : ∀ w ∈ segment ℝ a b, ‖iteratedFDeriv ℝ 3 f w‖ ≤ M) :
    |f b - f a - fderiv ℝ f a (b - a) - 2⁻¹ * iteratedFDeriv ℝ 2 f a (fun _ ↦ b - a)| ≤
      M / 6 * ‖b - a‖ ^ 3 :=
  sorry

end BrOC
