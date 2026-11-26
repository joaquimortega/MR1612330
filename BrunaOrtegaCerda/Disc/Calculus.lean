/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Defs
import OrtegaCerdaMultipliers.Foundations.Wirtinger

/-!
# Calculus helpers for the disc kernels (M12)

See `blueprint/M12_DiscKernels.md`, §1.0.

* `laplacian_mul`, `laplacian_comp_normSq_mul`: the product rule for the Laplacian, and its radial
  form `Δ(c(|ζ|²) Ψ) = c ΔΨ + 4 (c′ + |ζ|² c″) Ψ + 4 c′ DΨ(ζ)[ζ]`.
* `fderiv_comp_normSq_apply`, `fderiv_log_normSq_apply`, `fderiv_re_apply`: directional derivatives
  of `c(|·|²)`, `log |g|²` and `Re F` (`g`, `F` holomorphic).
* Elementary inequalities: `log(1 − t) + t ≤ −t²/2`, `t²/2 ≤ (1 − t) log(1 − t) + t ≤ t²`,
  `(log s)² ≤ 4/s`, `t |log t| ≤ e⁻¹`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-! ## Product rules -/

/-- **Product rule for the Laplacian** of real functions on `ℂ`:
`Δ(fg) = f Δg + g Δf + 2 ⟨∇f, ∇g⟩`. -/
theorem laplacian_mul {f g : ℂ → ℝ} {ζ : ℂ} (hf : ContDiffAt ℝ 2 f ζ) (hg : ContDiffAt ℝ 2 g ζ) :
    Δ (fun w ↦ f w * g w) ζ =
      f ζ * Δ g ζ + g ζ * Δ f ζ +
        2 * (fderiv ℝ f ζ 1 * fderiv ℝ g ζ 1 + fderiv ℝ f ζ I * fderiv ℝ g ζ I) := by
  sorry

/-- The derivative of `w ↦ c(|w|²)`: `D[c(|·|²)](ζ)[h] = 2 c′(|ζ|²) ⟨ζ, h⟩`. -/
theorem fderiv_comp_normSq_apply {c : ℝ → ℝ} {ζ : ℂ} (hc : DifferentiableAt ℝ c (‖ζ‖ ^ 2))
    (h : ℂ) :
    fderiv ℝ (fun w ↦ c (‖w‖ ^ 2)) ζ h = 2 * deriv c (‖ζ‖ ^ 2) * (ζ.re * h.re + ζ.im * h.im) := by
  sorry

/-- **Radial factor times a function**:
`Δ(c(|ζ|²) Ψ) = c ΔΨ + 4 (c′ + |ζ|² c″) Ψ + 4 c′ DΨ(ζ)[ζ]`. -/
theorem laplacian_comp_normSq_mul {c : ℝ → ℝ} {Ψ : ℂ → ℝ} {ζ : ℂ} (hc : ContDiff ℝ 2 c)
    (hΨ : ContDiffAt ℝ 2 Ψ ζ) :
    Δ (fun w ↦ c (‖w‖ ^ 2) * Ψ w) ζ =
      c (‖ζ‖ ^ 2) * Δ Ψ ζ +
        4 * (deriv c (‖ζ‖ ^ 2) + ‖ζ‖ ^ 2 * deriv (deriv c) (‖ζ‖ ^ 2)) * Ψ ζ +
        4 * deriv c (‖ζ‖ ^ 2) * fderiv ℝ Ψ ζ ζ := by
  sorry

/-- `D(log |g|²)(z)[h] = 2 Re(g′(z) h / g(z))` for `g` holomorphic at `z`, `g z ≠ 0`. -/
theorem fderiv_log_normSq_apply {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z)
    (hz : g z ≠ 0) (h : ℂ) :
    fderiv ℝ (fun w ↦ Real.log (‖g w‖ ^ 2)) z h = 2 * (deriv g z * h / g z).re := by
  sorry

/-- `D(Re F)(z)[h] = Re(F′(z) h)` for `F` holomorphic at `z`. -/
theorem fderiv_re_apply {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z) (h : ℂ) :
    fderiv ℝ (fun w ↦ (F w).re) z h = (deriv F z * h).re := by
  sorry

/-! ## Elementary inequalities -/

/-- `log(1 − t) + t ≤ −t²/2` for `0 ≤ t < 1`. -/
theorem log_one_sub_add_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    Real.log (1 - t) + t ≤ -(t ^ 2 / 2) := by
  sorry

/-- `t²/2 ≤ (1 − t) log(1 − t) + t ≤ t²` for `0 ≤ t ≤ 1` (with `0 · log 0 = 0` at `t = 1`). -/
theorem sq_div_two_le_and_le_sq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    t ^ 2 / 2 ≤ (1 - t) * Real.log (1 - t) + t ∧ (1 - t) * Real.log (1 - t) + t ≤ t ^ 2 := by
  sorry

/-- `(log s)² ≤ 4/s` for `0 < s ≤ 2`. -/
theorem sq_log_le_four_div {s : ℝ} (h0 : 0 < s) (h2 : s ≤ 2) : Real.log s ^ 2 ≤ 4 / s := by
  sorry

/-- `t |log t| ≤ e⁻¹` for `0 ≤ t ≤ 1`. -/
theorem mul_abs_log_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t * |Real.log t| ≤ Real.exp (-1) := by
  sorry

end Disc

end BrOC
