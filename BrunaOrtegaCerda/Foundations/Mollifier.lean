/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Foundations.Radial

/-!
# Radial mollifiers on `E` (M01)

See `blueprint/M01_Fundamental.md` §3.

Mathlib's `ContDiffBump` is built from `someContDiffBumpBase E`, a `Nonempty.some`, so it is *not*
provably radial.  We use an explicit radial profile in the variable `t = ‖x‖²`:

* `radialCut t = 1 − smoothTransition((4t − 1)/3)`: smooth, antitone, `= 1` for `t ≤ 1/4`,
  `= 0` for `t ≥ 1`, positive for `t < 1`;
* `mollifier R x = η_R(x) = c_E R^{−n} radialCut(‖x‖²/R²)` with `c_E = 1 / ∫ radialCut(‖x‖²) dx`:
  smooth, radial, nonnegative, supported in `closedBall 0 R`, `∫ η_R = 1`,
  `η_R ≤ c_E R^{−n}` with equality on `closedBall 0 (R/2)`;
* `mollify R u x = (u * η_R)(x) = ∫ η_R(x − y) u(y) dy`.

Main facts: Lebesgue differentiation `u * η_r → u` a.e. on `Ω` for `u ∈ L¹_loc(Ω)`, convergence at
continuity points, the bound `|u * η_R(x)| ≤ c_E R^{−n} ∫_{B(x,R)} |u|`, smoothness of `u * η_R`
and `Δ(u * η_R) = u * Δη_R` where `B(x, R) ⊆ Ω`, and `u * η_R(x) → 0` as `R → ∞` for `u ∈ L^p`,
`p < ∞`.
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

/-! ## The radial cut-off profile -/

/-- The profile `radialCut t = 1 − smoothTransition((4t − 1)/3)` (`t` plays the role of `‖x‖²`). -/
def radialCut (t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((4 * t - 1) / 3)

theorem contDiff_radialCut : ContDiff ℝ (⊤ : ℕ∞) radialCut :=
  sorry

theorem radialCut_of_le {t : ℝ} (ht : t ≤ 1 / 4) : radialCut t = 1 :=
  sorry

theorem radialCut_of_ge {t : ℝ} (ht : 1 ≤ t) : radialCut t = 0 :=
  sorry

theorem radialCut_nonneg (t : ℝ) : 0 ≤ radialCut t :=
  sorry

theorem radialCut_le_one (t : ℝ) : radialCut t ≤ 1 :=
  sorry

theorem radialCut_pos {t : ℝ} (ht : t < 1) : 0 < radialCut t :=
  sorry

theorem antitone_radialCut : Antitone radialCut :=
  sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## The mollifier `η_R` -/

variable (E) in
/-- The mass `∫ radialCut(‖x‖²) dx` (so that `c_E = (mollifierMass E)⁻¹`). -/
def mollifierMass : ℝ :=
  ∫ x : E, radialCut (‖x‖ ^ 2)

variable (E) in
/-- The profile of `η_R` in the variable `t = ‖x‖²`: `c_E R^{−n} radialCut(t/R²)`. -/
def mollifierProfile (R t : ℝ) : ℝ :=
  (mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹ * radialCut (t / R ^ 2)

/-- The radial mollifier `η_R(x) = c_E R^{−n} radialCut(‖x‖²/R²)`. -/
def mollifier (R : ℝ) (x : E) : ℝ :=
  mollifierProfile E R (‖x‖ ^ 2)

/-- The mollification `(u * η_R)(x) = ∫ η_R(x − y) u(y) dy`. -/
def mollify (R : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  ∫ y, mollifier R (x - y) * u y

theorem mollifierMass_pos : 0 < mollifierMass E :=
  sorry

theorem contDiff_mollifierProfile (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollifierProfile E R) :=
  sorry

theorem mollifierProfile_nonneg {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : 0 ≤ mollifierProfile E R t :=
  sorry

theorem mollifierProfile_eq_zero {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : R ^ 2 ≤ t) :
    mollifierProfile E R t = 0 :=
  sorry

theorem contDiff_mollifier (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollifier (E := E) R) :=
  sorry

theorem mollifier_nonneg {R : ℝ} (hR : 0 ≤ R) (x : E) : 0 ≤ mollifier R x :=
  sorry

theorem mollifier_eq_zero {R : ℝ} (hR : 0 < R) {x : E} (hx : R ≤ ‖x‖) : mollifier R x = 0 :=
  sorry

theorem mollifier_pos {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ < R) : 0 < mollifier R x :=
  sorry

theorem support_mollifier_subset {R : ℝ} (hR : 0 < R) :
    Function.support (mollifier (E := E) R) ⊆ ball 0 R :=
  sorry

theorem tsupport_mollifier_subset {R : ℝ} (hR : 0 < R) :
    tsupport (mollifier (E := E) R) ⊆ closedBall 0 R :=
  sorry

theorem hasCompactSupport_mollifier {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (mollifier (E := E) R) :=
  sorry

theorem mollifier_neg (R : ℝ) (x : E) : mollifier R (-x) = mollifier R x :=
  sorry

theorem mollifier_sub_comm (R : ℝ) (x y : E) : mollifier R (x - y) = mollifier R (y - x) :=
  sorry

/-- Scaling: `η_R(x) = R^{−n} η_1(x/R)`. -/
theorem mollifier_eq_smul {R : ℝ} (hR : 0 < R) (x : E) :
    mollifier R x = (R ^ finrank ℝ E)⁻¹ * mollifier 1 (R⁻¹ • x) :=
  sorry

/-- `∫ η_R = 1`. -/
theorem integral_mollifier {R : ℝ} (hR : 0 < R) : ∫ x : E, mollifier R x = 1 :=
  sorry

theorem mollifier_le {R : ℝ} (hR : 0 < R) (x : E) :
    mollifier R x ≤ (mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹ :=
  sorry

/-- `η_R` is maximal, `= c_E R^{−n}`, on `closedBall 0 (R/2)`. -/
theorem mollifier_eq_max {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R / 2) :
    mollifier R x = (mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹ :=
  sorry

/-- The bound used for the Lebesgue differentiation theorem:
`η_R ≤ K / vol(B̄(0, R))` with `K = c_E vol(B(0,1))`. -/
theorem mollifier_le_div_volume [Nontrivial E] {R : ℝ} (hR : 0 < R) (x : E) :
    mollifier R x ≤
      (mollifierMass E)⁻¹ * volume.real (ball (0 : E) 1) / volume.real (closedBall (0 : E) R) :=
  sorry

/-! ## Mollification -/

theorem integrable_mollifier_mul {R : ℝ} (hR : 0 < R) {u : E → ℝ} {x : E}
    (hu : IntegrableOn u (closedBall x R)) : Integrable fun y ↦ mollifier R (x - y) * u y :=
  sorry

/-- `u * η_R(x)` only depends on `u` a.e. on `B̄(x, R)`. -/
theorem mollify_congr_ae {R : ℝ} (hR : 0 < R) {u v : E → ℝ} {x : E}
    (h : u =ᵐ[volume.restrict (closedBall x R)] v) : mollify R u x = mollify R v x :=
  sorry

/-- `|u * η_R(x)| ≤ c_E R^{−n} ∫_{B(x,R)} |u|` (no integrability needed in the `ℝ≥0∞` form). -/
theorem enorm_mollify_le {R : ℝ} (hR : 0 < R) (u : E → ℝ) (x : E) :
    ‖mollify R u x‖ₑ ≤
      ENNReal.ofReal ((mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹) * ∫⁻ y in ball x R, ‖u y‖ₑ :=
  sorry

/-- The mollification as a Mathlib convolution `u ⋆ η_R` (with the bilinear map `(a, b) ↦ a b`). -/
theorem mollify_eq_convolution (R : ℝ) (u : E → ℝ) :
    mollify R u = convolution u (mollifier R) (ContinuousLinearMap.mul ℝ ℝ) volume :=
  sorry

/-! ### Convolution with a compactly supported kernel: smoothness, derivatives, Laplacian -/

/-- `x ↦ ∫ φ(x − y) u(y) dy` is `C^k` for `u ∈ L¹_loc(E)` and `φ ∈ C^k_c`. -/
theorem contDiff_integral_kernel_mul {φ u : E → ℝ} {k : ℕ∞} (hφ : ContDiff ℝ k φ)
    (hφc : HasCompactSupport φ) (hu : LocallyIntegrable u) :
    ContDiff ℝ k (fun x ↦ ∫ y, φ (x - y) * u y) :=
  sorry

/-- `∂_v ∫ φ(x − y) u(y) dy = ∫ ∂_vφ(x − y) u(y) dy` for `u ∈ L¹_loc(E)` and `φ ∈ C¹_c`. -/
theorem fderiv_integral_kernel_mul_apply {φ u : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hu : LocallyIntegrable u) (x v : E) :
    fderiv ℝ (fun x ↦ ∫ y, φ (x - y) * u y) x v = ∫ y, fderiv ℝ φ (x - y) v * u y :=
  sorry

/-- `Δ ∫ φ(x − y) u(y) dy = ∫ Δφ(x − y) u(y) dy` for `u ∈ L¹_loc(E)` and `φ ∈ C²_c`. -/
theorem laplacian_integral_kernel_mul {φ u : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hu : LocallyIntegrable u) (x : E) :
    Δ (fun x ↦ ∫ y, φ (x - y) * u y) x = ∫ y, Δ φ (x - y) * u y :=
  sorry

/-- **Lebesgue differentiation** for `L¹_loc(E)`: `u * η_r(x) → u(x)` as `r → 0⁺` for a.e. `x`. -/
theorem ae_tendsto_mollify_of_locallyIntegrable [Nontrivial E] {u : E → ℝ}
    (hu : LocallyIntegrable u) :
    ∀ᵐ x, Tendsto (fun r ↦ mollify r u x) (𝓝[>] 0) (𝓝 (u x)) :=
  sorry

/-- **Lebesgue differentiation** for `L¹_loc(Ω)`, `Ω` open: `u * η_r(x) → u(x)` as `r → 0⁺` for
a.e. `x ∈ Ω`. -/
theorem ae_tendsto_mollify [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω) :
    ∀ᵐ x, x ∈ Ω → Tendsto (fun r ↦ mollify r u x) (𝓝[>] 0) (𝓝 (u x)) :=
  sorry

/-- At a point of continuity, `u * η_r(x) → u(x)` as `r → 0⁺`. -/
theorem tendsto_mollify_of_continuousAt {u : E → ℝ} {x : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hu : IntegrableOn u (closedBall x ρ)) (hc : ContinuousAt u x) :
    Tendsto (fun r ↦ mollify r u x) (𝓝[>] 0) (𝓝 (u x)) :=
  sorry

/-- `u * η_R` is smooth for `u ∈ L¹_loc(E)`. -/
theorem contDiff_mollify {u : E → ℝ} (hu : LocallyIntegrable u) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify R u) :=
  sorry

/-- `Δ(u * η_R) = u * Δη_R` for `u ∈ L¹_loc(E)`. -/
theorem laplacian_mollify_of_locallyIntegrable {u : E → ℝ} (hu : LocallyIntegrable u) {R : ℝ}
    (hR : 0 < R) (x : E) : Δ (mollify R u) x = ∫ y, Δ (mollifier (E := E) R) (x - y) * u y :=
  sorry

/-- `u * η_R` is smooth near `x` when `B̄(x, R) ⊆ Ω` and `u ∈ L¹_loc(Ω)`, `Ω` open. -/
theorem contDiffAt_mollify {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : LocallyIntegrableOn u Ω)
    {R : ℝ} (hR : 0 < R) {x : E} (hx : closedBall x R ⊆ Ω) :
    ContDiffAt ℝ (⊤ : ℕ∞) (mollify R u) x :=
  sorry

/-- `Δ(u * η_R)(x) = ∫ Δη_R(x − y) u(y) dy` when `B̄(x, R) ⊆ Ω` and `u ∈ L¹_loc(Ω)`, `Ω` open. -/
theorem laplacian_mollify {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : LocallyIntegrableOn u Ω)
    {R : ℝ} (hR : 0 < R) {x : E} (hx : closedBall x R ⊆ Ω) :
    Δ (mollify R u) x = ∫ y, Δ (mollifier (E := E) R) (x - y) * u y :=
  sorry

/-- For `u ∈ L^p(E)`, `1 ≤ p < ∞`: `u * η_R(x) → 0` as `R → ∞` (Hölder:
`|u * η_R(x)| ≤ ‖η_R‖_{p'} ‖u‖_p = R^{−n/p} ‖η_1‖_{p'} ‖u‖_p`). -/
theorem tendsto_mollify_atTop_of_memLp [Nontrivial E] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {u : E → ℝ} (hu : MemLp u p) (x : E) :
    Tendsto (fun R ↦ mollify R u x) atTop (𝓝 0) :=
  sorry

end BrOC
