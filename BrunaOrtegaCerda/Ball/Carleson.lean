/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Domain.Carleson

/-!
# Carleson measures on the unit ball and condition (3) (M10)

See `blueprint/M10_Theorem35.md` §2.  J. Bruna, J. Ortega-Cerdà, Ann. SNS Pisa (1997), p. 581.

`ν = δ dμ` is Carleson on `B = B(0, 1)` (`IsCarlesonOn`) iff condition (3) holds:
`∫_{|x−y| ≥ λδ(x)} δ(x)δ(y)/|x − y|ⁿ dμ(y) ≤ C` for `x ∈ B`.  This is the case of the ball of
`isCarlesonOn_iff_cond3_of_isC2Domain` (`Domain/Carleson.lean`).
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- If `δ dμ` is Carleson on `B`, then `∫_B δ dμ < ∞` (`B ⊆ B(ξ, 2)` for any `ξ ∈ ∂B`). -/
theorem lintegral_bdist_lt_top_of_isCarlesonOn [Nontrivial E] {μ : Measure E}
    (h : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y))) :
    ∫⁻ y in ball (0 : E) 1, ENNReal.ofReal (bdist (ball (0 : E) 1) y) ∂μ < ∞ := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨ξ₀, hξ₀⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  have hξ : ξ₀ ∈ frontier (ball (0 : E) 1) := by
    rw [frontier_ball 0 one_ne_zero]
    simpa using hξ₀
  have hsub : ball (0 : E) 1 ⊆ ball ξ₀ 2 := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball, dist_eq_norm]
    calc ‖y - ξ₀‖ ≤ ‖y‖ + ‖ξ₀‖ := norm_sub_le _ _
      _ < 2 := by linarith
  have := hC ξ₀ hξ 2 two_pos
  rw [inter_eq_right.2 hsub, withDensity_apply _ measurableSet_ball] at this
  exact lt_of_le_of_lt this ENNReal.ofReal_lt_top

/-- **§3.6: (3) holds iff `δ dμ` is a Carleson measure** (unit ball, any `0 < λ < 1`, any
measure `μ`). -/
theorem isCarlesonOn_iff_cond3 [Nontrivial E] {μ : Measure E} {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    IsCarlesonOn (ball (0 : E) 1)
        (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) ↔
      ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
        ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
            ENNReal.ofReal (bdist (ball (0 : E) 1) x) *
              ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
              edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C :=
  isCarlesonOn_iff_cond3_of_isC2Domain (isC2Domain_ball 0 1) hlam

end BrOC
