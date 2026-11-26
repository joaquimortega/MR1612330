/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Defs
import OrtegaCerdaMultipliers.Foundations.Polar

/-!
# Zero sequences in the disc, Jensen's formula, circles (M15, §5, pp. 586–587)

See `blueprint/M15_Theorem51.md`, §1.

* Basic facts on `IsZeroSeqOf f a`: `f` is analytic on `𝔻` with finite orders, the fibres of `a`
  are finite and `{i : |a_i| ≤ r}` is finite for `r < 1` (so the hypothesis `hfin` of
  Theorem 5.1 is automatic in the direction "zero sequence ⇒ condition").
* Jensen's formula on `𝔻` (from Mathlib's `MeromorphicOn.circleAverage_log_norm`), in the two
  one-sided forms used in §5: the lower bound `m log R + C ≤ ⨍ log |f|` and the counting bound
  `∑_{0 < |a_i| ≤ R} log (R/|a_i|) + m log R + C ≤ ⨍_{|z| = R} log |f|`.
* Polar coordinates on `𝔻` (from `OC.lintegral_ball_eq_lintegral_circle`): an a.e. property on
  `𝔻` holds a.e. on a.e. circle.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology

noncomputable section

namespace BrOC

variable {ι : Type*} {f : ℂ → ℂ} {a : ι → ℂ}

/-! ## §1 Zero sequences -/

theorem IsZeroSeqOf.analyticOnNhd (h : IsZeroSeqOf f a) : AnalyticOnNhd ℂ f disc := by
  sorry

/-- The order of vanishing of `f` is finite at every point of `𝔻` (`f ≢ 0`, `𝔻` connected). -/
theorem IsZeroSeqOf.analyticOrderAt_ne_top (h : IsZeroSeqOf f a) {z : ℂ} (hz : z ∈ disc) :
    analyticOrderAt f z ≠ ⊤ := by
  sorry

theorem IsZeroSeqOf.finite_setOf_eq (h : IsZeroSeqOf f a) {z : ℂ} (hz : z ∈ disc) :
    {i | a i = z}.Finite := by
  sorry

/-- A zero sequence has finitely many terms in every disc `|z| ≤ r < 1`. -/
theorem IsZeroSeqOf.finite_norm_le (h : IsZeroSeqOf f a) : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite := by
  sorry

namespace Zeros

/-! ## §2 Jensen's formula -/

/-- **Jensen, lower bound.** For `f` holomorphic on `𝔻`, `f ≢ 0`, there are `m ∈ ℕ` (the order
of `f` at `0`) and `C ∈ ℝ` (`log` of the trailing coefficient) with
`m log R + C ≤ ⨍_{|z| = R} log |f|` for `0 < R < 1`. -/
theorem exists_circleAverage_log_norm_ge (hf : DifferentiableOn ℂ f disc)
    (hz : ∃ z ∈ disc, f z ≠ 0) :
    ∃ m : ℕ, ∃ C : ℝ, ∀ R ∈ Ioo (0 : ℝ) 1,
      m * Real.log R + C ≤ Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R := by
  sorry

/-- **Jensen, counting form.** If `a` is the zero sequence of `f`, there are `m ∈ ℕ` and `C ∈ ℝ`
with `∑_{i ∈ s} log (R/|a_i|) + m log R + C ≤ ⨍_{|z| = R} log |f|` for `0 < R < 1` and every
finite set `s` of indices with `0 < |a_i| ≤ R`. -/
theorem exists_jensen (h : IsZeroSeqOf f a) :
    ∃ m : ℕ, ∃ C : ℝ, ∀ R ∈ Ioo (0 : ℝ) 1, ∀ s : Finset ι,
      (∀ i ∈ s, 0 < ‖a i‖ ∧ ‖a i‖ ≤ R) →
        ∑ i ∈ s, Real.log (R / ‖a i‖) + m * Real.log R + C ≤
          Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R := by
  sorry

/-! ## §3 Circles -/

/-- `∫_𝔻 g ≤ ∫₀¹ ∫_{(0, 2π]} g(r e^{it}) dt dr` (polar coordinates, `r ≤ 1`). -/
theorem lintegral_disc_le_lintegral_circle {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in disc, g z ≤
      ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ t in Ioc 0 (2 * Real.pi), g (circleMap 0 r t) := by
  sorry

/-- An a.e. property on `𝔻` holds, for a.e. `r ∈ (0, 1)`, at `r e^{it}` for a.e. `t ∈ (0, 2π]`. -/
theorem ae_circle_of_ae_disc {P : ℂ → Prop} (h : ∀ᵐ z ∂(volume.restrict disc), P z) :
    ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∀ᵐ t ∂(volume.restrict (Ioc 0 (2 * Real.pi))), P (circleMap 0 r t) := by
  sorry

/-- **Circle bridge**: for `g ≥ 0` on the circle `|z| = |r|`, circle integrable,
`ofReal (∫₀^{2π} g(r e^{it}) dt) = ∫⁻_{(0, 2π]} ofReal (g(r e^{it})) dt` (the form of `MemW`). -/
theorem ofReal_intervalIntegral_eq_lintegral_circle {g : ℂ → ℝ} {r : ℝ}
    (hg : CircleIntegrable g 0 r) (hg0 : ∀ z ∈ sphere (0 : ℂ) |r|, 0 ≤ g z) :
    ENNReal.ofReal (∫ t in (0 : ℝ)..2 * Real.pi, g (r * exp (t * I))) =
      ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (g (circleMap 0 r t)) := by
  sorry

/-- `ofReal (∫ f) ≤ ∫⁻ ofReal f` for any real `f` (the Bochner integral is `0` if `f` is not
integrable). -/
theorem ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : α → ℝ) : ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  sorry

end Zeros

end BrOC
