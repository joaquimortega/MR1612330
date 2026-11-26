/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.MeanValue
public import BrunaOrtegaCerda.Domain.Distance

/-!
# Necessity in Theorem 3.5 (M10)

See `blueprint/M10_Theorem35.md` §4–§5.  J. Bruna, J. Ortega-Cerdà, Ann. SNS Pisa (1997), p. 581.

Let `Δu = μ` weakly with `|u| ≤ M` a.e.

**Condition (2)**, on any `Ω` (`exists_cond2_of_bounded`; no openness needed, the left side
vanishes where `δ = 0`): M02's mean-value inequality with `R = √λ δ(x)` gives
`c ∫₀^{λδ(x)} μ(B(x, t)) t^{1−n} dt ≤ u * η_R(x) − u(x) ≤ 2M` for a.e. `x` with `δ(x) > 0`; the
left side is lower semicontinuous in `x` and `{δ > 0}` is open, so the bound holds at every
`x ∈ Ω`.

**Carleson** on the unit ball (`isCarlesonOn_of_bounded`): test functions
`Φ_ε = ε · convexRamp(w_ζ/ε)` built from the superharmonic function
`w_ζ(y) = (1 − ‖y‖²) ‖y − ζ‖^{−n}`, `ζ = (1 + r)ξ` (`Δw_ζ = −2n(‖ζ‖² − 1)‖y − ζ‖^{−n−2}`).
Since `convexRamp` is convex, `ΔΦ_ε ≥ −1_B |Δw_ζ|`; with `∫ ΔΦ_ε = 0` this gives
`∫ |ΔΦ_ε| ≤ 2 ∫_B |Δw_ζ| ≲ 1/r`, hence `∫ Φ_ε dμ = ∫ u ΔΦ_ε ≲ M/r`.  As `ε → 0`,
`Φ_ε ↑ w_ζ ≥ δ(y)(2r)^{−n}` on `B(ξ, r) ∩ B`, so `∫_{B(ξ,r)∩B} δ dμ ≲ M rⁿ⁻¹`.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

/-! ## A convex smooth ramp -/

/-- `convexRamp t = ∫₀ᵗ smoothTransition(s − 1) ds`: smooth, convex, `0` on `(−∞, 1]`, with
slope in `[0, 1]` and slope `1` on `[2, ∞)`. -/
def convexRamp (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition (s - 1)

theorem hasDerivAt_convexRamp (t : ℝ) :
    HasDerivAt convexRamp (Real.smoothTransition (t - 1)) t :=
  sorry

theorem contDiff_convexRamp : ContDiff ℝ (⊤ : ℕ∞) convexRamp :=
  sorry

theorem convexRamp_of_le_one {t : ℝ} (ht : t ≤ 1) : convexRamp t = 0 :=
  sorry

theorem convexRamp_nonneg (t : ℝ) : 0 ≤ convexRamp t :=
  sorry

theorem sub_two_le_convexRamp (t : ℝ) : t - 2 ≤ convexRamp t :=
  sorry

/-- Convexity: `convexRamp'' ≥ 0` (`smoothTransition` is monotone). -/
theorem deriv_deriv_convexRamp_nonneg (t : ℝ) : 0 ≤ deriv (deriv convexRamp) t :=
  sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Calculus -/

/-- **Chain rule for the Laplacian**: `Δ(φ ∘ w) = φ''(w) |∇w|² + φ'(w) Δw`. -/
theorem laplacian_real_comp {φ : ℝ → ℝ} {w : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 2 φ (w x))
    (hw : ContDiffAt ℝ 2 w x) :
    Δ (fun y ↦ φ (w y)) x =
      deriv (deriv φ) (w x) * ‖gradient w x‖ ^ 2 + deriv φ (w x) * Δ w x :=
  sorry

/-- `∫ ΔΦ = 0` for `Φ ∈ C²_c(E)` (Green's identity with `f = 1`). -/
theorem integral_laplacian_eq_zero {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hΦc : HasCompactSupport Φ) :
    ∫ x, Δ Φ x = 0 :=
  sorry

/-- If `∫ f = 0` and `f ≥ −g` with `g ≥ 0` integrable, then `∫ |f| ≤ 2 ∫ g`. -/
theorem integral_abs_le_two_mul_of_integral_eq_zero {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hf0 : ∫ x, f x ∂ν = 0) (hg0 : ∀ x, 0 ≤ g x) (hfg : ∀ x, -g x ≤ f x) :
    ∫ x, |f x| ∂ν ≤ 2 * ∫ x, g x ∂ν :=
  sorry

/-! ## The superharmonic function `w_ζ` -/

/-- `w_ζ(y) = (1 − ‖y‖²) ‖y − ζ‖^{−n}` (for `ζ` on the unit sphere, the Poisson kernel times
`σ_n`; for `‖ζ‖ > 1`, superharmonic). -/
def ballPoissonLike (ζ y : E) : ℝ :=
  (1 - ‖y‖ ^ 2) * ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ))

theorem contDiffOn_ballPoissonLike (ζ : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ballPoissonLike ζ) {ζ}ᶜ :=
  sorry

/-- `Δ ‖y − ζ‖^{−n} = 2n ‖y − ζ‖^{−n−2}` for `y ≠ ζ` (radial formula with `t ↦ t^{−n/2}`). -/
theorem laplacian_norm_sub_rpow_neg {ζ y : E} (hy : y ≠ ζ) :
    Δ (fun y ↦ ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ))) y =
      2 * finrank ℝ E * ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2) :=
  sorry

/-- `⟪∇(1 − ‖·‖²), ∇‖· − ζ‖^{−n}⟫(y) = 2n ‖y − ζ‖^{−n−2} ⟪y, y − ζ⟫` for `y ≠ ζ`. -/
theorem inner_gradient_ballPoissonLike_factors {ζ y : E} (hy : y ≠ ζ) :
    inner ℝ (gradient (fun y : E ↦ 1 - ‖y‖ ^ 2) y)
        (gradient (fun y ↦ ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ))) y) =
      2 * finrank ℝ E * ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2) * inner ℝ y (y - ζ) :=
  sorry

/-- `Δw_ζ(y) = −2n(‖ζ‖² − 1)‖y − ζ‖^{−n−2}` for `y ≠ ζ`. -/
theorem laplacian_ballPoissonLike {ζ y : E} (hy : y ≠ ζ) :
    Δ (ballPoissonLike ζ) y =
      -(2 * finrank ℝ E) * (‖ζ‖ ^ 2 - 1) * ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2) :=
  sorry

/-- Where `w_ζ > ε` (`ζ = (1 + r)ξ`, `‖ξ‖ = 1`), `‖y‖² ≤ 1 − ε rⁿ`. -/
theorem norm_sq_le_of_lt_ballPoissonLike {ξ : E} (hξ : ‖ξ‖ = 1) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) {y : E} (hy : ε < ballPoissonLike ((1 + r) • ξ) y) :
    ‖y‖ ^ 2 ≤ 1 - ε * r ^ finrank ℝ E :=
  sorry

/-- Lower bound on `B(ξ, r) ∩ B`: `δ(y) (2r)^{−n} ≤ w_ζ(y)`, `ζ = (1 + r)ξ`. -/
theorem bdist_mul_le_ballPoissonLike [Nontrivial E] {ξ : E} (hξ : ‖ξ‖ = 1) {r : ℝ}
    (hr : 0 < r) {y : E} (hy : y ∈ ball ξ r ∩ ball (0 : E) 1) :
    bdist (ball (0 : E) 1) y * (2 * r) ^ (-(finrank ℝ E : ℝ)) ≤
      ballPoissonLike ((1 + r) • ξ) y :=
  sorry

/-! ## The test functions -/

/-- `Φ_{ε,r,ξ}(y) = ε · convexRamp(w_ζ(y)/ε)`, `ζ = (1 + r)ξ`. -/
def ballCarlesonTest (ε r : ℝ) (ξ y : E) : ℝ :=
  ε * convexRamp (ballPoissonLike ((1 + r) • ξ) y / ε)

theorem isTestFunction_ballCarlesonTest {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {ξ : E}
    (hξ : ‖ξ‖ = 1) : IsTestFunction (ball (0 : E) 1) (ballCarlesonTest ε r ξ) :=
  sorry

/-- `ΔΦ ≥ φ'(w)Δw ≥ −1_B |Δw|` (convexity of `convexRamp`, `0 ≤ convexRamp' ≤ 1`, and
`convexRamp' (w/ε) = 0` where `w ≤ ε`, in particular off `B`). -/
theorem neg_le_laplacian_ballCarlesonTest {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {ξ : E}
    (hξ : ‖ξ‖ = 1) (y : E) :
    -(ball (0 : E) 1).indicator (fun y ↦ 2 * finrank ℝ E * (2 * r + r ^ 2) *
        ‖y - (1 + r) • ξ‖ ^ (-(finrank ℝ E : ℝ) - 2)) y ≤
      Δ (ballCarlesonTest ε r ξ) y :=
  sorry

/-- `∫ |ΔΦ_{ε,r,ξ}| ≤ 2nσ_n(2 + r)/r`. -/
theorem integral_abs_laplacian_ballCarlesonTest_le [Nontrivial E] {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) {ξ : E} (hξ : ‖ξ‖ = 1) :
    ∫ y, |Δ (ballCarlesonTest ε r ξ) y| ≤ 2 * finrank ℝ E * sphereArea E * (2 + r) / r :=
  sorry

/-! ## Carleson necessity -/

/-- `∫ Φ dμ ≤ M ∫ |ΔΦ|` for a test function `Φ` on `Ω`, when `Δu = μ` weakly on `Ω` and
`|u| ≤ M` a.e. on `Ω`. -/
theorem IsWeakLaplacian.integral_le_mul_integral_abs_laplacian {Ω : Set E} {u : E → ℝ}
    {μ : Measure E} (hΔ : IsWeakLaplacian Ω u μ) {M : ℝ}
    (hM : ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ M) {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ) :
    ∫ x, Φ x ∂μ ≤ M * ∫ x, |Δ Φ x| :=
  sorry

/-- `∫_B w_ζ dμ ≤ 2Mnσ_n(2 + r)/r` (Fatou along `ε_k = 1/(k + 1)`). -/
theorem lintegral_ballPoissonLike_le [Nontrivial E] {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {u : E → ℝ}
    (hΔ : IsWeakLaplacian (ball (0 : E) 1) u μ) {M : ℝ}
    (hM : ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), |u x| ≤ M) {r : ℝ} (hr : 0 < r) {ξ : E}
    (hξ : ‖ξ‖ = 1) :
    ∫⁻ y in ball (0 : E) 1, ENNReal.ofReal (ballPoissonLike ((1 + r) • ξ) y) ∂μ ≤
      ENNReal.ofReal (2 * M * finrank ℝ E * sphereArea E * (2 + r) / r) :=
  sorry

/-- **Carleson necessity**: if `Δu = μ` weakly on the unit ball with `|u| ≤ M` a.e., then
`δ dμ` is a Carleson measure (constant `2^{n+3} M n σ_n`). -/
theorem isCarlesonOn_of_bounded [Nontrivial E] {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {u : E → ℝ}
    (hΔ : IsWeakLaplacian (ball (0 : E) 1) u μ) {M : ℝ}
    (hM : ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), |u x| ≤ M) :
    IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) :=
  sorry

/-! ## Necessity of condition (2) (any set `Ω`) -/

/-- `x ↦ ∫₀^{λδ(x)} μ(B(x, t)) t^{1−n} dt` is lower semicontinuous (any `Ω`, `λ`, `μ`). -/
theorem lowerSemicontinuous_lintegral_measure_ball (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    LowerSemicontinuous fun x ↦
      ∫⁻ t in Ioo 0 (lam * bdist Ω x), μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) :=
  sorry

/-- A lower semicontinuous function bounded a.e. on an open set is bounded everywhere there. -/
theorem forall_le_of_ae_le_of_lowerSemicontinuous {f : E → ℝ≥0∞} (hf : LowerSemicontinuous f)
    {U : Set E} (hU : IsOpen U) {c : ℝ≥0∞} (h : ∀ᵐ x, x ∈ U → f x ≤ c) : ∀ x ∈ U, f x ≤ c :=
  sorry

/-- `u * η_R(x) ≤ M` if `u ≤ M` a.e. on `B̄(x, R)` (`η_R ≥ 0`, `∫ η_R = 1`). -/
theorem mollify_le_of_ae_le {R : ℝ} (hR : 0 < R) {u : E → ℝ} {x : E}
    (hu : IntegrableOn u (closedBall x R)) {M : ℝ}
    (hM : ∀ᵐ y ∂(volume.restrict (closedBall x R)), u y ≤ M) : mollify R u x ≤ M :=
  sorry

/-- **Necessity of (2)** (any `Ω`, open or not): if `Δu = μ` weakly on `Ω` with `|u| ≤ M` a.e.,
then `∫₀^{λδ(x)} μ(B(x, t)) t^{1−n} dt ≤ C` for every `x ∈ Ω` (`C = 2M/c(√λ)`). -/
theorem exists_cond2_of_bounded [Nontrivial E] {Ω : Set E} {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {u : E → ℝ} (hΔ : IsWeakLaplacian Ω u μ)
    {M : ℝ} (hM : ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ M) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ x ∈ Ω,
      ∫⁻ t in Ioo 0 (lam * bdist Ω x), μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) ≤
        ENNReal.ofReal C :=
  sorry

end BrOC
