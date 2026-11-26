/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Zeros.Jensen

/-!
# The classes `𝒜_p ⊂ ℬ_p ⊂ 𝒲_p` and `𝒜_1 = 𝒲_1` (M15, §5, p. 586)

See `blueprint/M15_Theorem51.md`, §2.

* `MemA.memB`, `MemB.memW` (`p ≥ 1`): the "obvious inclusions".
* `memW_iff_abs_log`: "`log⁺ |f|` can be replaced by `|log |f||` in the definition of `𝒲_p`"
  (Jensen's lower bound `⨍_{|z|=r} log |f| ≥ m log r + C` and `∫₀¹ log(1/r)^p dr < ∞`).
* `memA_one_iff_memW_one`: `𝒜_1 = 𝒲_1` (the case `p = 1` and polar coordinates).
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology

noncomputable section

namespace BrOC

namespace Zeros

variable {p : ℝ} {f : ℂ → ℂ}

/-- `𝒜_p ⊂ ℬ_p`. -/
theorem MemA.memB (h : MemA p f) : MemB p f := by
  sorry

/-- `ℬ_p ⊂ 𝒲_p` for `p ≥ 1`. -/
theorem MemB.memW (hp : 1 ≤ p) (h : MemB p f) : MemW p f := by
  sorry

/-- `𝒲_p ⊂ 𝒲_1` for `p ≥ 1` (Hölder on `(0, 1)`). -/
theorem MemW.memW_one (hp : 1 ≤ p) (h : MemW p f) : MemW 1 f := by
  sorry

/-- **`log⁺ |f|` can be replaced by `|log |f||` in the definition of `𝒲_p`** (p. 586). -/
theorem memW_iff_abs_log (hp : 0 ≤ p) :
    MemW p f ↔ DifferentiableOn ℂ f disc ∧ (∃ z ∈ disc, f z ≠ 0) ∧
      ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (∫ t in (0 : ℝ)..2 * Real.pi, |Real.log ‖f (r * exp (t * I))‖|) ^ p < ∞ := by
  sorry

/-- `𝒲_1 ⊂ 𝒜_1`. -/
theorem MemW.memA_one (h : MemW 1 f) : MemA 1 f := by
  sorry

/-- **`𝒜_1 = 𝒲_1`** (p. 586). -/
theorem memA_one_iff_memW_one : MemA 1 f ↔ MemW 1 f := by
  sorry

end Zeros

end BrOC
