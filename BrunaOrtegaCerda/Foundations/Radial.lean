/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Foundations.Calculus

/-!
# Radial integrals on `E` (M01)

See `blueprint/M01_Fundamental.md` §2.

* `sphereArea E = σ_n = n · vol(B(0,1))` (`n = finrank ℝ E`), the area of the unit sphere;
  `σ₂ = 2π`.
* Polar coordinates for radial functions, Bochner and Lebesgue (`ℝ≥0∞`) versions, on `E`, on
  balls `B(x, r)` and on their complements.
* Standard integrals: `∫_{B(x,r)} |x − y|^{−s} dy = σ_n r^{n−s}/(n − s)` (`s < n`),
  `∫_{|x−y| ≥ r} |x − y|^{−s} dy = σ_n r^{n−s}/(s − n)` (`s > n`),
  `∫_{B(x,r)} log(r/|x − y|)^p dy = σ_n Γ(p+1) n^{−p−1} r^n` (`p > −1`).
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- `σ_n = n · vol(B(0,1))`, the surface measure of the unit sphere of `E` (`n = finrank ℝ E`). -/
def sphereArea : ℝ :=
  finrank ℝ E * volume.real (ball (0 : E) 1)

theorem sphereArea_pos [Nontrivial E] : 0 < sphereArea E :=
  sorry

/-- In dimension two, `σ₂ = 2π`. -/
theorem sphereArea_of_finrank_eq_two (h : finrank ℝ E = 2) : sphereArea E = 2 * Real.pi :=
  sorry

/-- `vol(B(x, r)) = (σ_n / n) rⁿ`. -/
theorem volume_real_ball_eq [Nontrivial E] (x : E) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = sphereArea E / finrank ℝ E * r ^ finrank ℝ E :=
  sorry

/-! ## Polar coordinates -/

/-- **Polar coordinates** (Bochner): `∫_E f(‖x‖) dx = σ_n ∫₀^∞ r^{n−1} f(r) dr`. -/
theorem integral_comp_norm [Nontrivial E] (f : ℝ → ℝ) :
    ∫ x : E, f ‖x‖ = sphereArea E * ∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ E - 1) * f r :=
  sorry

/-- **Polar coordinates** (Lebesgue): `∫⁻_E f(‖x‖) dx = σ_n ∫⁻₀^∞ r^{n−1} f(r) dr`. -/
theorem lintegral_comp_norm [Nontrivial E] {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : E, f ‖x‖ =
      ENNReal.ofReal (sphereArea E) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * f r :=
  sorry

/-- Polar coordinates on a ball centred at `x`. -/
theorem lintegral_ball_comp_norm_sub [Nontrivial E] (x : E) (r : ℝ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y in ball x r, f ‖x - y‖ =
      ENNReal.ofReal (sphereArea E) *
        ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (finrank ℝ E - 1)) * f s :=
  sorry

/-- Polar coordinates on the complement of a ball centred at `x`. -/
theorem lintegral_compl_ball_comp_norm_sub [Nontrivial E] (x : E) {r : ℝ} (hr : 0 ≤ r)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in (ball x r)ᶜ, f ‖x - y‖ =
      ENNReal.ofReal (sphereArea E) *
        ∫⁻ s in Ici r, ENNReal.ofReal (s ^ (finrank ℝ E - 1)) * f s :=
  sorry

/-! ## Standard integrals -/

/-- `∫_{B(x,r)} |x − y|^{−s} dy = σ_n r^{n−s} / (n − s)` for `s < n`. -/
theorem lintegral_ball_edist_rpow [Nontrivial E] (x : E) {r s : ℝ} (hr : 0 ≤ r)
    (hs : s < finrank ℝ E) :
    ∫⁻ y in ball x r, edist x y ^ (-s) =
      ENNReal.ofReal (sphereArea E / (finrank ℝ E - s) * r ^ ((finrank ℝ E : ℝ) - s)) :=
  sorry

/-- `∫_{|x−y| ≥ r} |x − y|^{−s} dy = σ_n r^{n−s} / (s − n)` for `s > n`, `r > 0`. -/
theorem lintegral_compl_ball_edist_rpow [Nontrivial E] (x : E) {r s : ℝ} (hr : 0 < r)
    (hs : (finrank ℝ E : ℝ) < s) :
    ∫⁻ y in (ball x r)ᶜ, edist x y ^ (-s) =
      ENNReal.ofReal (sphereArea E / (s - finrank ℝ E) * r ^ ((finrank ℝ E : ℝ) - s)) :=
  sorry

/-- `∫_{B(x,r)} log(r/|x − y|)^p dy = σ_n Γ(p + 1) n^{−(p+1)} rⁿ` for `p > −1`. -/
theorem lintegral_ball_log_rpow [Nontrivial E] (x : E) {r p : ℝ} (hr : 0 ≤ r) (hp : -1 < p) :
    ∫⁻ y in ball x r, ENNReal.ofReal (Real.log (r / ‖x - y‖)) ^ p =
      ENNReal.ofReal (sphereArea E * Real.Gamma (p + 1) / (finrank ℝ E : ℝ) ^ (p + 1) *
        r ^ finrank ℝ E) :=
  sorry

/-- `y ↦ |x − y|^{−s}` is integrable on bounded sets for `s < n`: the locally integrable kernel
`‖·‖^{-s}`. -/
theorem locallyIntegrable_norm_rpow [Nontrivial E] {s : ℝ} (hs : s < finrank ℝ E) :
    LocallyIntegrable fun x : E ↦ ‖x‖ ^ (-s) :=
  sorry

/-- `log ‖x‖` is locally integrable on `E`. -/
theorem locallyIntegrable_log_norm [Nontrivial E] : LocallyIntegrable fun x : E ↦ Real.log ‖x‖ :=
  sorry

end BrOC
