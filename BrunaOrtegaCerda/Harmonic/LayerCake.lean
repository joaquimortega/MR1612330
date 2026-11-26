/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Basic

/-!
# M03 (part 1): one-dimensional power integrals, layer cake, `L^p` duality

Blueprint: `blueprint/M03_Maximal.md`, §§1–3.

* `ENNReal`-valued integrals of `t ^ s` over `(0, b)` and `(d, ∞)` (`lintegral_Ioo_rpow`,
  `lintegral_Ioi_rpow`, `lintegral_Ioo_rpow_eq_top`).  The antitonicity of `x ↦ x ^ z` on `ℝ≥0∞`
  for `z ≤ 0` is `BrOC.ennreal_rpow_le_rpow_of_nonpos` (M00, `Basic.lean`, shared with the module
  files of M07, M10, M11).
* The layer cake formula `∫ f^q = ∫₀^∞ q t^{q-1} μ{f > t} dt` for `ℝ≥0∞`-valued `f` (Mathlib has it
  only for real-valued `f`): `rpow_eq_lintegral_indicator`, `lintegral_rpow_eq_lintegral_meas_lt`.
* `L^p` duality for `ℝ≥0∞`-valued functions, in the form "a bound on all pairings bounds the norm"
  (`lintegral_rpow_le_of_forall_lintegral_mul_le`).

All names live in the namespace `BrOC.Harmonic`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace BrOC.Harmonic

/-! ## §1. `ENNReal` powers and one-dimensional power integrals -/

/-- `∫_0^b t^s dt = b^{s+1}/(s+1)` for `s > -1`, as a lower integral. -/
theorem lintegral_Ioo_rpow {b s : ℝ} (hb : 0 ≤ b) (hs : -1 < s) :
    ∫⁻ t in Ioo 0 b, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (b ^ (s + 1) / (s + 1)) := by
  sorry

/-- `∫_d^∞ t^s dt = d^{s+1}/(-(s+1))` for `d > 0` and `s < -1`, as a lower integral. -/
theorem lintegral_Ioi_rpow {d s : ℝ} (hd : 0 < d) (hs : s < -1) :
    ∫⁻ t in Ioi d, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (d ^ (s + 1) / -(s + 1)) := by
  sorry

/-- `∫_0^b t^s dt = ∞` for `b > 0` and `s ≤ -1`.  (M10 has the same fact with the integrand
`ENNReal.ofReal t ^ s`: `BrOC.lintegral_Ioo_zero_ofReal_rpow_eq_top`, `Ball/Green.lean`.) -/
theorem lintegral_Ioo_rpow_eq_top {b s : ℝ} (hb : 0 < b) (hs : s ≤ -1) :
    ∫⁻ t in Ioo 0 b, ENNReal.ofReal (t ^ s) = ∞ := by
  sorry

/-! ## §2. Layer cake for `ℝ≥0∞`-valued functions -/

/-- The pointwise layer cake identity: `a ^ q = ∫_0^∞ q t^{q-1} 1_{t < a} dt` for `a : ℝ≥0∞`,
`q > 0` (both sides are `∞` when `a = ∞`). -/
theorem rpow_eq_lintegral_indicator {q : ℝ} (hq : 0 < q) (a : ℝ≥0∞) :
    a ^ q = ∫⁻ t in Ioi 0,
      {t : ℝ | ENNReal.ofReal t < a}.indicator (fun t ↦ ENNReal.ofReal (q * t ^ (q - 1))) t := by
  sorry

/-- The truncated power integral `∫_0^∞ t^{q-1} 1_{t < b} dt = b^q / q` for `b : ℝ≥0∞`, `q > 0`
(a restatement of `rpow_eq_lintegral_indicator` with the constant `q` pulled out). -/
theorem lintegral_Ioi_indicator_rpow {q : ℝ} (hq : 0 < q) (b : ℝ≥0∞) :
    ∫⁻ t in Ioi 0,
        {t : ℝ | ENNReal.ofReal t < b}.indicator (fun t ↦ ENNReal.ofReal (t ^ (q - 1))) t =
      ENNReal.ofReal q⁻¹ * b ^ q := by
  sorry

/-- The layer cake formula for an `ℝ≥0∞`-valued measurable function and the power `q > 0`:
`∫ f^q dμ = ∫_0^∞ q t^{q-1} μ{f > t} dt`. -/
theorem lintegral_rpow_eq_lintegral_meas_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {f : α → ℝ≥0∞} (hf : Measurable f) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x, f x ^ q ∂μ =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (q * t ^ (q - 1)) * μ {x | ENNReal.ofReal t < f x} := by
  sorry

/-! ## §3. `L^p` duality for `ℝ≥0∞`-valued functions -/

/-- `L^p` duality, the direction needed: if `∫ h g ≤ K ‖g‖_q` for every measurable `g ≥ 0` with
`‖g‖_q < ∞`, then `‖h‖_p ≤ K` (`1/p + 1/q = 1`).  No finiteness of `‖h‖_p` is assumed: the proof
tests against truncations of `h ^ (p - 1)`. -/
theorem lintegral_rpow_le_of_forall_lintegral_mul_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {p q : ℝ} (hpq : p.HolderConjugate q) {h : α → ℝ≥0∞}
    (hh : Measurable h) {K : ℝ≥0∞}
    (H : ∀ g : α → ℝ≥0∞, Measurable g → ∫⁻ x, g x ^ q ∂μ < ∞ →
      ∫⁻ x, h x * g x ∂μ ≤ K * (∫⁻ x, g x ^ q ∂μ) ^ (1 / q)) :
    (∫⁻ x, h x ^ p ∂μ) ^ (1 / p) ≤ K := by
  sorry

end BrOC.Harmonic
