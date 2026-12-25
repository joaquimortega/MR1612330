/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Foundations.Mollifier

/-!
# The cut-off `ψ` (M09, §2)

`unitCut w = radialCut(‖w‖²)` is smooth, `1` on `‖w‖ ≤ 1/2` and `0` on `‖w‖ ≥ 1`; its gradient and
its Laplacian are bounded, and so are those of `x ↦ unitCut (s⁻¹ (x − y))`, with the factors `s⁻¹`
and `s⁻²`.  It is the `Φ` of p. 579 (used in §3.5, `Section35Kernel.lean`), and it localizes the
defining function of a `C²` domain in Theorem 3.5 (`Domain/Necessity.lean`).
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The cut-off `ψ(w) = radialCut(‖w‖²)` (the `Φ` of p. 579): smooth, `0 ≤ ψ ≤ 1`, `ψ = 1` on
`‖w‖ ≤ 1/2`, `ψ = 0` on `‖w‖ ≥ 1`. -/
def unitCut (w : E) : ℝ :=
  radialCut (‖w‖ ^ 2)

omit [FiniteDimensional ℝ E] in
theorem contDiff_unitCut : ContDiff ℝ (⊤ : ℕ∞) (unitCut (E := E)) := by
  exact contDiff_radialCut.comp (contDiff_norm_sq ℝ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem unitCut_eq_one {w : E} (hw : ‖w‖ ≤ 1 / 2) : unitCut w = 1 := by
  unfold unitCut
  exact radialCut_of_le (by nlinarith [norm_nonneg w])

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem unitCut_eq_zero {w : E} (hw : 1 ≤ ‖w‖) : unitCut w = 0 := by
  unfold unitCut
  exact radialCut_of_ge (by nlinarith [norm_nonneg w])

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem unitCut_mem_Icc (w : E) : unitCut w ∈ Icc (0 : ℝ) 1 := by
  exact ⟨radialCut_nonneg _, radialCut_le_one _⟩

/-- `∇ψ` vanishes off the annulus `1/2 ≤ ‖w‖ ≤ 1` (`ψ` is locally constant there). -/
theorem gradient_unitCut_eq_zero {w : E} (hw : ‖w‖ < 1 / 2 ∨ 1 < ‖w‖) :
    gradient unitCut w = 0 := by
  have hev : ∃ c : ℝ, (unitCut : E → ℝ) =ᶠ[𝓝 w] fun _ ↦ c := by
    rcases hw with hw | hw
    · refine ⟨1, ?_⟩
      filter_upwards [isOpen_ball.mem_nhds (show w ∈ ball (0 : E) (1 / 2) by simpa using hw)]
        with v hv
      exact unitCut_eq_one (by have := mem_ball_zero_iff.1 hv; linarith)
    · refine ⟨0, ?_⟩
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds
        (show w ∈ {v : E | 1 < ‖v‖} from hw)] with v hv
      exact unitCut_eq_zero (le_of_lt hv)
  obtain ⟨c, hc⟩ := hev
  unfold gradient
  rw [hc.fderiv_eq]
  simp

/-- `Δψ` vanishes off the annulus `1/2 ≤ ‖w‖ ≤ 1`. -/
theorem laplacian_unitCut_eq_zero {w : E} (hw : ‖w‖ < 1 / 2 ∨ 1 < ‖w‖) :
    Δ (unitCut (E := E)) w = 0 := by
  have hev : ∃ c : ℝ, (unitCut : E → ℝ) =ᶠ[𝓝 w] fun _ ↦ c := by
    rcases hw with hw | hw
    · refine ⟨1, ?_⟩
      filter_upwards [isOpen_ball.mem_nhds (show w ∈ ball (0 : E) (1 / 2) by simpa using hw)]
        with v hv
      exact unitCut_eq_one (by have := mem_ball_zero_iff.1 hv; linarith)
    · refine ⟨0, ?_⟩
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds
        (show w ∈ {v : E | 1 < ‖v‖} from hw)] with v hv
      exact unitCut_eq_zero (le_of_lt hv)
  obtain ⟨c, hc⟩ := hev
  rw [(laplacian_congr_nhds hc).self_of_nhds]
  simp

theorem exists_unitCut_bound :
    ∃ C : ℝ, ∀ w : E, ‖gradient unitCut w‖ ≤ C ∧ |Δ (unitCut (E := E)) w| ≤ C := by
  have hg : Continuous fun w : E ↦ gradient unitCut w := by
    unfold gradient
    exact (toDual ℝ E).symm.continuous.comp (contDiff_unitCut.continuous_fderiv (by simp))
  have hl : Continuous fun w : E ↦ Δ (unitCut (E := E)) w :=
    (contDiff_laplacian (k := 0) (contDiff_unitCut.of_le (by simp))).continuous
  have hg0 : HasCompactSupport fun w : E ↦ gradient unitCut w := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun w hw ↦ ?_
    exact gradient_unitCut_eq_zero (Or.inr (by simpa using hw))
  have hl0 : HasCompactSupport fun w : E ↦ Δ (unitCut (E := E)) w := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun w hw ↦ ?_
    exact laplacian_unitCut_eq_zero (Or.inr (by simpa using hw))
  obtain ⟨C₁, h₁⟩ := hg.bounded_above_of_compact_support hg0
  obtain ⟨C₂, h₂⟩ := hl.bounded_above_of_compact_support hl0
  refine ⟨max C₁ C₂, fun w ↦ ⟨(h₁ w).trans (le_max_left _ _), ?_⟩⟩
  have := h₂ w
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_right _ _)

theorem continuous_gradient_unitCut : Continuous fun w : E ↦ gradient unitCut w := by
  unfold gradient
  exact (toDual ℝ E).symm.continuous.comp (contDiff_unitCut.continuous_fderiv (by simp))

theorem continuous_laplacian_unitCut : Continuous fun w : E ↦ Δ (unitCut (E := E)) w :=
  (contDiff_laplacian (k := 0) (contDiff_unitCut.of_le (by simp))).continuous

/-- Chain rule: `∇_x [ψ(s⁻¹(x − y))] = s⁻¹ ∇ψ(s⁻¹(x − y))`. -/
theorem gradient_unitCut_comp (s : ℝ) (y x : E) :
    gradient (fun x ↦ unitCut (s⁻¹ • (x - y))) x = s⁻¹ • gradient unitCut (s⁻¹ • (x - y)) := by
  unfold gradient
  have hd : DifferentiableAt ℝ unitCut (s⁻¹ • (x - y)) :=
    contDiff_unitCut.differentiable (by simp) _
  have h2 : HasFDerivAt (fun x ↦ unitCut (s⁻¹ • (x - y)))
      ((fderiv ℝ unitCut (s⁻¹ • (x - y))).comp (s⁻¹ • ContinuousLinearMap.id ℝ E)) x := by
    exact hd.hasFDerivAt.comp x (((hasFDerivAt_id x).sub_const y).const_smul s⁻¹)
  rw [h2.fderiv]
  have : (fderiv ℝ unitCut (s⁻¹ • (x - y))).comp (s⁻¹ • ContinuousLinearMap.id ℝ E) =
      s⁻¹ • fderiv ℝ unitCut (s⁻¹ • (x - y)) := by
    ext v; simp
  rw [this, map_smul]

/-- `Δ_x [ψ(s⁻¹(x − y))] = s⁻² Δψ(s⁻¹(x − y))`. -/
theorem laplacian_unitCut_comp (s : ℝ) (y x : E) :
    Δ (fun x ↦ unitCut (s⁻¹ • (x - y))) x = s⁻¹ ^ 2 * Δ (unitCut (E := E)) (s⁻¹ • (x - y)) := by
  have h1 := laplacian_comp_sub_right (fun w : E ↦ unitCut (s⁻¹ • w)) y x
  have h2 := laplacian_comp_smul (unitCut (E := E)) s⁻¹ (x - y)
  exact h1.trans h2

end BrOC
