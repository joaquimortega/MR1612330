/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Foundations.Mollifier

/-!
# The fundamental solution of `Δ` on `E` and its radial regularizations (M01)

See `blueprint/M01_Fundamental.md` §4–§6.

* `radialAvg n p t = ½ ∫₀¹ σ^{n−1} p(tσ²) dσ` solves `4t h' + 2n h = p` on all of `ℝ` and is smooth
  when `p` is (the radial ODE in the variable `t = ‖x‖²`; smoothness at `t = 0` is free).
* `fundSol` `= Γ`: `Γ(x) = log‖x‖ / σ₂` (`n = 2`, `σ₂ = 2π`) and `Γ(x) = −‖x‖^{2−n}/((n−2)σ_n)`
  (`n ≠ 2`); `Γ(0) = 0` (junk value).
* `fundSolReg ε` `= Γ_ε = G_ε(‖·‖²)` with `G_ε(t) = G(ε²) − ∫_t^{ε²} radialAvg n η_ε`: smooth,
  `ΔΓ_ε = η_ε`, `Γ_ε = Γ` off `B(0, ε)`, `Γ ≤ Γ_ε ≤ Γ(ε·)` on `B(0, ε)`, nondecreasing in `ε`, and
  the master formula `Γ_ε(x) − Γ(x) = σ_n⁻¹ ∫_{‖x‖}^{ε} s^{1−n} (1 − ∫_{B(0,s)} η_ε) ds`.
* The representation formula `Φ(x) = ∫ Γ(x − y) ΔΦ(y) dy` for `Φ ∈ C²_c(E)`.
* `‖D^k Γ(x)‖ ≤ C_k ‖x‖^{2−n−k}` for `k ≥ 1` (homogeneity and compactness of the sphere).
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

/-! ## The radial ODE `4t h' + 2n h = p` -/

/-- `radialAvg n p t = ½ ∫₀¹ σ^{n−1} p(tσ²) dσ`; for `t > 0` it equals
`½ t^{−n/2} ∫₀^{√t} s^{n−1} p(s²) ds`. -/
def radialAvg (n : ℕ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  2⁻¹ * ∫ σ in (0 : ℝ)..1, σ ^ (n - 1) * p (t * σ ^ 2)

theorem contDiff_radialAvg (n : ℕ) {p : ℝ → ℝ} {k : ℕ∞} (hp : ContDiff ℝ k p) :
    ContDiff ℝ k (radialAvg n p) :=
  sorry

/-- **The radial ODE**: `4t h'(t) + 2n h(t) = p(t)` for every `t ∈ ℝ`. -/
theorem radialAvg_ode {n : ℕ} (hn : 0 < n) {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) (t : ℝ) :
    4 * t * deriv (radialAvg n p) t + 2 * n * radialAvg n p t = p t :=
  sorry

theorem radialAvg_nonneg (n : ℕ) {p : ℝ → ℝ} (hp : ∀ t, 0 ≤ p t) (t : ℝ) :
    0 ≤ radialAvg n p t :=
  sorry

/-- For `t > 0`: `radialAvg n p t = ½ (√t)^{−n} ∫₀^{√t} s^{n−1} p(s²) ds`. -/
theorem radialAvg_eq_of_pos {n : ℕ} (hn : 0 < n) (p : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    radialAvg n p t = 2⁻¹ * (√t ^ n)⁻¹ * ∫ s in (0 : ℝ)..√t, s ^ (n - 1) * p (s ^ 2) :=
  sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## The fundamental solution `Γ` -/

variable (E) in
/-- `Γ` as a function of `t = ‖x‖²`: `G(t) = log t / (2σ₂)` (`n = 2`),
`G(t) = −t^{1−n/2}/((n − 2)σ_n)` (`n ≠ 2`).  For `t > 0`, `G'(t) = t^{−n/2}/(2σ_n)`. -/
def fundProfile (t : ℝ) : ℝ :=
  if finrank ℝ E = 2 then Real.log t / (2 * sphereArea E)
  else -(t ^ (1 - (finrank ℝ E : ℝ) / 2)) / (((finrank ℝ E : ℝ) - 2) * sphereArea E)

/-- The **fundamental solution** of `Δ` on `E`: `Γ(x) = log ‖x‖ / σ₂` if `n = 2` (`σ₂ = 2π`),
`Γ(x) = −‖x‖^{2−n} / ((n − 2) σ_n)` otherwise (`n = finrank ℝ E`, `σ_n = sphereArea E`).
`ΔΓ = δ₀` in the sense of distributions (`integral_fundSol_mul_laplacian`); `Γ(0) = 0`. -/
def fundSol (x : E) : ℝ :=
  if finrank ℝ E = 2 then Real.log ‖x‖ / sphereArea E
  else -(‖x‖ ^ (2 - (finrank ℝ E : ℝ))) / (((finrank ℝ E : ℝ) - 2) * sphereArea E)

theorem fundSol_eq_fundProfile (x : E) : fundSol x = fundProfile E (‖x‖ ^ 2) :=
  sorry

theorem hasDerivAt_fundProfile {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fundProfile E) ((2 * sphereArea E)⁻¹ * t ^ (-(finrank ℝ E : ℝ) / 2)) t :=
  sorry

theorem fundSol_of_finrank_eq_two (h : finrank ℝ E = 2) (x : E) :
    fundSol x = Real.log ‖x‖ / (2 * Real.pi) :=
  sorry

theorem fundSol_neg (x : E) : fundSol (-x) = fundSol x :=
  sorry

theorem fundSol_sub_comm (x y : E) : fundSol (x - y) = fundSol (y - x) :=
  sorry

/-- Homogeneity, `n ≠ 2`: `Γ(c x) = c^{2−n} Γ(x)` for `c > 0`. -/
theorem fundSol_smul_of_ne_two (h : finrank ℝ E ≠ 2) {c : ℝ} (hc : 0 < c) (x : E) :
    fundSol (c • x) = c ^ (2 - (finrank ℝ E : ℝ)) * fundSol x :=
  sorry

/-- Homogeneity, `n = 2`: `Γ(c x) = Γ(x) + log c / (2π)` for `c > 0`, `x ≠ 0`. -/
theorem fundSol_smul_of_eq_two (h : finrank ℝ E = 2) {c : ℝ} (hc : 0 < c) {x : E} (hx : x ≠ 0) :
    fundSol (c • x) = fundSol x + Real.log c / (2 * Real.pi) :=
  sorry

theorem contDiffOn_fundSol : ContDiffOn ℝ (⊤ : ℕ∞) (fundSol (E := E)) {0}ᶜ :=
  sorry

theorem laplacian_fundSol {x : E} (hx : x ≠ 0) : Δ (fundSol (E := E)) x = 0 :=
  sorry

theorem harmonicOnNhd_fundSol : HarmonicOnNhd (fundSol (E := E)) {0}ᶜ :=
  sorry

theorem locallyIntegrable_fundSol [Nontrivial E] : LocallyIntegrable (fundSol (E := E)) :=
  sorry

/-- `‖DΓ(x)‖ = ‖x‖^{1−n} / σ_n` for `x ≠ 0`. -/
theorem norm_fderiv_fundSol [Nontrivial E] {x : E} (hx : x ≠ 0) :
    ‖fderiv ℝ fundSol x‖ = (sphereArea E)⁻¹ * ‖x‖ ^ (1 - (finrank ℝ E : ℝ)) :=
  sorry

/-- Homogeneity of the derivatives of `Γ`: `‖D^kΓ(c y)‖ = c^{2−n−k} ‖D^kΓ(y)‖` for `k ≥ 1`,
`c > 0`, `y ≠ 0` (for `n = 2` the additive constant `log c / 2π` disappears since `k ≥ 1`). -/
theorem norm_iteratedFDeriv_fundSol_smul {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) {y : E}
    (hy : y ≠ 0) :
    ‖iteratedFDeriv ℝ k fundSol (c • y)‖ =
      c ^ (2 - (finrank ℝ E : ℝ) - k) * ‖iteratedFDeriv ℝ k fundSol y‖ :=
  sorry

/-- **Derivative bounds**: for `k ≥ 1` there is `C_k` with `‖D^k Γ(x)‖ ≤ C_k ‖x‖^{2−n−k}`,
`x ≠ 0` (homogeneity of degree `2 − n − k` and compactness of the unit sphere). -/
theorem exists_norm_iteratedFDeriv_fundSol_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ x : E, x ≠ 0 →
      ‖iteratedFDeriv ℝ k fundSol x‖ ≤ C * ‖x‖ ^ (2 - (finrank ℝ E : ℝ) - k) :=
  sorry

/-! ## Ball masses of the mollifier -/

/-- Scaling of the ball masses: `∫_{B(0, εr)} η_ε = ∫_{B(0, r)} η_1`. -/
theorem integral_ball_mollifier_scale {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∫ x in ball (0 : E) (ε * r), mollifier ε x = ∫ x in ball (0 : E) r, mollifier 1 x :=
  sorry

theorem integral_ball_mollifier_nonneg {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    0 ≤ ∫ x in ball (0 : E) r, mollifier ε x :=
  sorry

theorem integral_ball_mollifier_le_one {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∫ x in ball (0 : E) r, mollifier ε x ≤ 1 :=
  sorry

theorem integral_ball_mollifier_of_le {ε r : ℝ} (hε : 0 < ε) (hr : ε ≤ r) :
    ∫ x in ball (0 : E) r, mollifier ε x = 1 :=
  sorry

/-- The ball mass is nonincreasing in the scale: `ε ≤ ε'` ⇒ `∫_{B(0,r)} η_{ε'} ≤ ∫_{B(0,r)} η_ε`. -/
theorem integral_ball_mollifier_antitone {ε ε' : ℝ} (hε : 0 < ε) (hεε' : ε ≤ ε') (r : ℝ) :
    ∫ x in ball (0 : E) r, mollifier ε' x ≤ ∫ x in ball (0 : E) r, mollifier ε x :=
  sorry

/-- `∫_{B(0,τ)} η_1 < 1` for `τ < 1` (`η_1 > 0` on the annulus `τ ≤ ‖x‖ < 1`). -/
theorem integral_ball_mollifier_one_lt_one [Nontrivial E] {τ : ℝ} (hτ : τ < 1) :
    ∫ x in ball (0 : E) τ, mollifier 1 x < 1 :=
  sorry

/-- `radialAvg n h_ε` in terms of the ball mass: for `t > 0`,
`radialAvg n h_ε t = (2σ_n)⁻¹ t^{−n/2} ∫_{B(0,√t)} η_ε` (polar coordinates). -/
theorem radialAvg_mollifierProfile_eq [Nontrivial E] (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    radialAvg (finrank ℝ E) (mollifierProfile E ε) t =
      (2 * sphereArea E)⁻¹ * t ^ (-(finrank ℝ E : ℝ) / 2) * ∫ x in ball (0 : E) √t, mollifier ε x :=
  sorry

/-! ## The regularized fundamental solution `Γ_ε` -/

variable (E) in
/-- `G_ε(t) = G(ε²) − ∫_t^{ε²} radialAvg n h_ε`, `h_ε = mollifierProfile E ε`. -/
def fundSolRegProfile (ε t : ℝ) : ℝ :=
  fundProfile E (ε ^ 2) - ∫ τ in t..ε ^ 2, radialAvg (finrank ℝ E) (mollifierProfile E ε) τ

/-- The **regularized fundamental solution** `Γ_ε(x) = G_ε(‖x‖²)`: smooth, `ΔΓ_ε = η_ε`,
`Γ_ε = Γ` outside `B(0, ε)`. -/
def fundSolReg (ε : ℝ) (x : E) : ℝ :=
  fundSolRegProfile E ε (‖x‖ ^ 2)

theorem contDiff_fundSolRegProfile (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fundSolRegProfile E ε) :=
  sorry

theorem deriv_fundSolRegProfile (ε t : ℝ) :
    deriv (fundSolRegProfile E ε) t = radialAvg (finrank ℝ E) (mollifierProfile E ε) t :=
  sorry

theorem contDiff_fundSolReg (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fundSolReg (E := E) ε) :=
  sorry

/-- `ΔΓ_ε = η_ε`. -/
theorem laplacian_fundSolReg [Nontrivial E] (ε : ℝ) (x : E) :
    Δ (fundSolReg (E := E) ε) x = mollifier ε x :=
  sorry

theorem fundSolReg_neg (ε : ℝ) (x : E) : fundSolReg ε (-x) = fundSolReg ε x :=
  sorry

/-- **Master formula**: for `x ≠ 0`,
`Γ_ε(x) − Γ(x) = σ_n⁻¹ ∫_{‖x‖}^{ε} s^{1−n} (1 − ∫_{B(0,s)} η_ε) ds`. -/
theorem fundSolReg_sub_fundSol_eq [Nontrivial E] {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ≠ 0) :
    fundSolReg ε x - fundSol x =
      (sphereArea E)⁻¹ * ∫ s in ‖x‖..ε,
        s ^ (1 - (finrank ℝ E : ℝ)) * (1 - ∫ y in ball (0 : E) s, mollifier ε y) :=
  sorry

/-- `Γ_ε = Γ` outside `B(0, ε)`. -/
theorem fundSolReg_eq_fundSol [Nontrivial E] {ε : ℝ} (hε : 0 < ε) {x : E} (hx : ε ≤ ‖x‖) :
    fundSolReg ε x = fundSol x :=
  sorry

/-- `Γ ≤ Γ_ε` (off the origin). -/
theorem fundSol_le_fundSolReg [Nontrivial E] {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ≠ 0) :
    fundSol x ≤ fundSolReg ε x :=
  sorry

/-- `Γ_ε ≤ G(ε²)` on `B̄(0, ε)`, `G(ε²)` being the value of `Γ` on the sphere of radius `ε`.
(Outside `B(0, ε)`, `Γ_ε = Γ ≥ G(ε²)`.  For `ε = 0` the hypothesis forces `x = 0` and both sides
are `G(0)`.) -/
theorem fundSolReg_le {ε : ℝ} {x : E} (hx : ‖x‖ ≤ ε) :
    fundSolReg ε x ≤ fundProfile E (ε ^ 2) :=
  sorry

/-- `Γ_ε` is nondecreasing in `ε`. -/
theorem fundSolReg_mono [Nontrivial E] {ε ε' : ℝ} (hε : 0 < ε) (hεε' : ε ≤ ε') (x : E) :
    fundSolReg ε x ≤ fundSolReg ε' x :=
  sorry

/-- Scaling of `Γ_ε − Γ`: `Γ_ε(x) − Γ(x) = ε^{2−n} (Γ_1(x/ε) − Γ(x/ε))`. -/
theorem fundSolReg_sub_fundSol_smul [Nontrivial E] {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ≠ 0) :
    fundSolReg ε x - fundSol x =
      ε ^ (2 - (finrank ℝ E : ℝ)) * (fundSolReg 1 (ε⁻¹ • x) - fundSol (ε⁻¹ • x)) :=
  sorry

/-- `Γ_ε − Γ` is integrable: it vanishes off `B̄(0, ε)`, where `Γ` is integrable and `Γ_ε` is
continuous. -/
theorem integrable_fundSolReg_sub_fundSol [Nontrivial E] {ε : ℝ} (hε : 0 < ε) :
    Integrable fun x : E ↦ fundSolReg ε x - fundSol x :=
  sorry

/-- `‖Γ_ε − Γ‖_{L¹} ≤ ε²` (the integrand vanishes off `B(0, ε)` and is at most `G(ε²) − Γ`
there, whose integral is `ε²/(2n)`). -/
theorem integral_abs_fundSolReg_sub_fundSol_le [Nontrivial E] {ε : ℝ} (hε : 0 < ε) :
    ∫ x : E, |fundSolReg ε x - fundSol x| ≤ ε ^ 2 :=
  sorry

/-! ## The representation formula -/

/-- `∫ Γ_ε(x − y) ΔΦ(y) dy = (Φ * η_ε)(x)` for `Φ ∈ C²_c` (Green's identity and `ΔΓ_ε = η_ε`). -/
theorem integral_fundSolReg_mul_laplacian [Nontrivial E] (ε : ℝ) {Φ : E → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hΦc : HasCompactSupport Φ) (x : E) :
    ∫ y, fundSolReg ε (x - y) * Δ Φ y = mollify ε Φ x :=
  sorry

/-- **Representation formula** `Φ(x) = ∫ Γ(x − y) ΔΦ(y) dy` for `Φ ∈ C²_c(E)`. -/
theorem integral_fundSol_mul_laplacian [Nontrivial E] {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hΦc : HasCompactSupport Φ) (x : E) :
    ∫ y, fundSol (x - y) * Δ Φ y = Φ x :=
  sorry

end BrOC
