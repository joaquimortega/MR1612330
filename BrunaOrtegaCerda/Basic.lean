/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Defs

/-!
# Sanity lemmas for the statement-level definitions (M00)

See `blueprint/M00_Defs.md`.

* `bdist`: `closedBall x r ⊆ Ω` for `r < bdist Ω x`; explicit values on balls and on the disc.
  (Lipschitz continuity, positivity, comparability of `δ`: M05, `Domain/Distance.lean`.)
* `IsC2Domain`: balls (hence the disc) are `C²` domains.  (`IsC2Domain.isOpen`, `.isBounded`,
  `.ne_univ`: M05, `Domain/Balls.lean`.)
* `IsRadonOn`: `μ`-a.e. point lies in `Ω`, `σ`-finiteness on open sets, closed balls inside `Ω`
  have finite measure, restriction, sums.  `sigmaFinite_restrict`: a measure finite on the compact
  subsets of an open `Ω` (the hypothesis of the main statements, README §2.4) has `μ|_Ω`
  `σ`-finite.
* `ennreal_rpow_le_rpow_of_nonpos`: `x ↦ x ^ z` is antitone on `ℝ≥0∞` for `z ≤ 0`.
* Monotonicity in `λ` of `localMaximal` and `localPotential`, pointwise and integrated (shared by
  M06, M09, M13; moved from `Section32.lean`).
* Lower semicontinuity (hence measurability, for an arbitrary measure `μ`) of `rieszPotential`,
  `fracMaximal`, `localMaximal`, `localPotential`, via a Fatou-type lemma
  `lowerSemicontinuous_lintegral`.
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC

/-! ## Powers in `ℝ≥0∞` -/

/-- `x ↦ x ^ z` is antitone on `ℝ≥0∞` for `z ≤ 0` (Mathlib has it only on `ℝ` and `ℝ≥0`).
Shared by M03, M06, M07, M10, M11 (this file is a `module`, so both plain and module files can
import it). -/
theorem ennreal_rpow_le_rpow_of_nonpos {x y : ℝ≥0∞} {z : ℝ} (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z := by
  rw [← neg_neg z, ENNReal.rpow_neg y (-z), ENNReal.rpow_neg x (-z)]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hxy (neg_nonneg.2 hz))

section RadonOn

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A positive Borel measure on `Ω`: it does not charge the complement of `Ω` and it is finite on
the compact subsets of `Ω`.  (Not used in the main statements, which only assume local finiteness;
see `blueprint/README.md` §2.4.) -/
structure IsRadonOn (Ω : Set E) (μ : Measure E) : Prop where
  measure_compl : μ Ωᶜ = 0
  lt_top_of_isCompact : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞

end RadonOn

/-! ## The boundary distance `bdist` -/

section bdist

variable {E : Type*} [NormedAddCommGroup E] {Ω : Set E} {x : E} {r : ℝ}

/-- A closed ball of radius `r < δ(x)` around `x` lies in `Ω` (no hypothesis on `Ω`).
(The general facts on `bdist` — Lipschitz, positivity, comparability — are in M05,
`Domain/Distance.lean`.) -/
theorem closedBall_subset_of_lt_bdist (h : r < bdist Ω x) : closedBall x r ⊆ Ω := by
  intro y hy
  by_contra hyΩ
  have h1 : bdist Ω x ≤ dist x y := Metric.infDist_le_dist_of_mem hyΩ
  have h2 : dist x y ≤ r := by rw [dist_comm]; exact mem_closedBall.1 hy
  linarith

end bdist

section bdistBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- The boundary distance in a ball: `δ(x) = r − |x − c|`. -/
theorem bdist_ball (c : E) {r : ℝ} {x : E} (hx : x ∈ ball c r) :
    bdist (ball c r) x = r - dist x c := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (mem_ball.1 hx)
  have hne : (ball c r)ᶜ.Nonempty := by
    obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ E r
    exact ⟨c + v, by simp [mem_ball, dist_eq_norm, not_lt, hv.le]⟩
  apply le_antisymm
  · obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 ∧ x - c = dist x c • e := by
      by_cases hxc : x = c
      · obtain ⟨e, he⟩ := NormedSpace.sphere_nonempty (E := E) (x := (0 : E)) (r := 1) |>.2
          zero_le_one
        refine ⟨e, by simpa using he, by simp [hxc]⟩
      · refine ⟨‖x - c‖⁻¹ • (x - c), ?_, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hxc))]
        · rw [smul_smul, dist_eq_norm, mul_inv_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hxc)),
            one_smul]
    obtain ⟨he1, he2⟩ := he
    have hy : c + r • e ∉ ball c r := by
      simp [mem_ball, dist_eq_norm, norm_smul, he1, abs_of_pos hr]
    refine (Metric.infDist_le_dist_of_mem hy).trans (le_of_eq ?_)
    have : x - (c + r • e) = (dist x c - r) • e := by
      rw [sub_smul, ← he2]; abel
    rw [dist_eq_norm, this, norm_smul, he1, mul_one, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [mem_ball.1 hx])]
    ring
  · rw [bdist]
    refine (Metric.le_infDist hne).2 fun y hy => ?_
    have h1 : r ≤ dist y c := by simpa [mem_ball, not_lt] using hy
    have := dist_triangle y x c
    rw [dist_comm x y]
    linarith [dist_comm x y, dist_triangle_left y c x, dist_comm y x]

/-- The boundary distance in the unit ball: `δ(x) = 1 − ‖x‖`. -/
theorem bdist_ball_zero_one {x : E} (hx : x ∈ ball (0 : E) 1) :
    bdist (ball (0 : E) 1) x = 1 - ‖x‖ := by
  simpa using bdist_ball (0 : E) hx

end bdistBall

/-- The boundary distance in the unit disc: `δ(z) = 1 − |z|`. -/
theorem bdist_disc {z : ℂ} (hz : z ∈ disc) : bdist disc z = 1 - ‖z‖ := by
  simpa using bdist_ball_zero_one (E := ℂ) hz

/-! ## `C²` domains -/

section C2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A ball is a `C²` domain, with defining function `ρ(x) = ‖x − c‖² − r²` (for `r ≤ 0` the ball
is empty, a `C²` domain with `ρ ≡ 1`). -/
theorem isC2Domain_ball (c : E) (r : ℝ) : IsC2Domain (ball c r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.2 hr]
    refine ⟨Bornology.isBounded_empty, fun _ => 1, contDiff_const, by ext x; simp, ?_⟩
    intro x hx
    simp at hx
  · have hρ : ∀ x : E, HasFDerivAt (fun x : E => ‖x - c‖ ^ 2 - r ^ 2)
        (2 • (innerSL ℝ (x - c))) x := fun x => by
      have := ((hasFDerivAt_id x).sub_const c).norm_sq.sub_const (r ^ 2)
      simpa using this
    refine ⟨Metric.isBounded_ball, fun x => ‖x - c‖ ^ 2 - r ^ 2, ?_, ?_, ?_⟩
    · exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const
    · ext x
      simp only [mem_ball, dist_eq_norm, mem_ofPred_eq, sub_neg]
      exact (sq_lt_sq₀ (norm_nonneg _) hr.le).symm
    · intro x hx h0
      have h1 := (hρ x).fderiv
      rw [h0] at h1
      have h2 := congrArg (fun L : E →L[ℝ] ℝ => L (x - c)) h1
      simp only [zero_apply, smul_apply, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, nsmul_eq_mul] at h2
      have : x = c := sub_eq_zero.1 (norm_eq_zero.1
        (pow_eq_zero_iff two_ne_zero |>.1 (by push_cast at h2; linarith)))
      subst this
      simp at hx
      nlinarith

end C2

/-- The unit disc is a `C²` domain. -/
theorem isC2Domain_disc : IsC2Domain disc := by
  exact isC2Domain_ball 0 1

/-! ## Radon measures on `Ω` -/

section Radon

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {Ω Ω' : Set E} {μ ν : Measure E}

theorem IsRadonOn.ae_mem (h : IsRadonOn Ω μ) : ∀ᵐ x ∂μ, x ∈ Ω := by
  rw [ae_iff]
  exact h.measure_compl

theorem isRadonOn_zero (Ω : Set E) : IsRadonOn Ω (0 : Measure E) := by
  exact ⟨by simp, fun K _ _ => by simp⟩

theorem IsRadonOn.add (hμ : IsRadonOn Ω μ) (hν : IsRadonOn Ω ν) : IsRadonOn Ω (μ + ν) := by
  refine ⟨by simp [hμ.measure_compl, hν.measure_compl], fun K hK hKΩ => ?_⟩
  rw [add_apply]
  exact ENNReal.add_lt_top.2 ⟨hμ.lt_top_of_isCompact K hK hKΩ, hν.lt_top_of_isCompact K hK hKΩ⟩

theorem IsRadonOn.smul (hμ : IsRadonOn Ω μ) (c : ℝ≥0) : IsRadonOn Ω ((c : ℝ≥0∞) • μ) := by
  refine ⟨by simp [hμ.measure_compl], fun K hK hKΩ => ?_⟩
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hμ.lt_top_of_isCompact K hK hKΩ)

/-- Restriction of a Radon measure on `Ω` to a measurable subset `Ω' ⊆ Ω`. -/
theorem IsRadonOn.restrict (h : IsRadonOn Ω μ) (hΩ' : MeasurableSet Ω') (hsub : Ω' ⊆ Ω) :
    IsRadonOn Ω' (μ.restrict Ω') := by
  refine ⟨by rw [Measure.restrict_apply hΩ'.compl]; simp, fun K hK hKΩ => ?_⟩
  exact (Measure.restrict_apply_le _ _).trans_lt (h.lt_top_of_isCompact K hK (hKΩ.trans hsub))

theorem IsRadonOn.measure_closedBall_lt_top [ProperSpace E] (h : IsRadonOn Ω μ) {x : E} {r : ℝ}
    (hx : closedBall x r ⊆ Ω) : μ (closedBall x r) < ∞ := by
  exact h.lt_top_of_isCompact _ (isCompact_closedBall x r) hx

/-- A Radon measure on an open subset of a proper space is `σ`-finite. -/
theorem IsRadonOn.sigmaFinite [ProperSpace E] [OpensMeasurableSpace E] (h : IsRadonOn Ω μ)
    (hΩ : IsOpen Ω) : SigmaFinite μ :=
  sorry

/-- If `μ` is finite on the compact subsets of the open set `Ω` (of a proper space), then `μ|_Ω`
is `σ`-finite.  This is the form used with the local-finiteness hypothesis of the main statements
(README §2.4); shared by M06, M09, M10. -/
theorem sigmaFinite_restrict [ProperSpace E] [OpensMeasurableSpace E] (hΩo : IsOpen Ω)
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) : SigmaFinite (μ.restrict Ω) :=
  sorry

end Radon

/-! ## Monotonicity of `μ*_λ` and `T_λ μ` in `λ` -/

section Mono

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- `μ*_λ(x)` is monotone in `λ` (since `δ(x) ≥ 0`). -/
theorem localMaximal_mono (Ω : Set E) (μ : Measure E) (x : E) {lam lam' : ℝ} (h : lam ≤ lam') :
    localMaximal Ω lam μ x ≤ localMaximal Ω lam' μ x := by
  have : lam * bdist Ω x ≤ lam' * bdist Ω x :=
    mul_le_mul_of_nonneg_right h (Metric.infDist_nonneg)
  exact biSup_mono fun r hr => ⟨hr.1, hr.2.trans this⟩

/-- `T_λ μ(x)` is monotone in `λ` (since `δ(x) ≥ 0`). -/
theorem localPotential_mono (Ω : Set E) (μ : Measure E) (x : E) {lam lam' : ℝ} (h : lam ≤ lam') :
    localPotential Ω lam μ x ≤ localPotential Ω lam' μ x := by
  have : lam * bdist Ω x ≤ lam' * bdist Ω x :=
    mul_le_mul_of_nonneg_right h (Metric.infDist_nonneg)
  exact lintegral_mono_set (Metric.ball_subset_ball this)

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- Integrated monotonicity of `μ*_λ` in `λ`: `∫_Ω (μ*_λ)^p ≤ ∫_Ω (μ*_{λ'})^p` for `λ ≤ λ'`. -/
theorem lintegral_localMaximal_rpow_mono (Ω : Set E) (μ : Measure E) {p : ℝ} (hp : 0 ≤ p)
    {lam lam' : ℝ} (h : lam ≤ lam') :
    ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p ≤ ∫⁻ x in Ω, localMaximal Ω lam' μ x ^ p := by
  exact lintegral_mono fun x => ENNReal.rpow_le_rpow (localMaximal_mono Ω μ x h) hp

/-- Integrated monotonicity of `T_λ μ` in `λ`: `∫_Ω (T_λ μ)^p ≤ ∫_Ω (T_{λ'} μ)^p` for `λ ≤ λ'`. -/
theorem lintegral_localPotential_rpow_mono (Ω : Set E) (μ : Measure E) {p : ℝ} (hp : 0 ≤ p)
    {lam lam' : ℝ} (h : lam ≤ lam') :
    ∫⁻ x in Ω, localPotential Ω lam μ x ^ p ≤ ∫⁻ x in Ω, localPotential Ω lam' μ x ^ p := by
  exact lintegral_mono fun x => ENNReal.rpow_le_rpow (localPotential_mono Ω μ x h) hp

end Mono

/-! ## Lower semicontinuity and measurability of the maximal functions and potentials -/

/-- **Fatou-type lemma.** If `x ↦ f x y` is lower semicontinuous for every `y` and every `f x` is
measurable, then `x ↦ ∫⁻ f x y dμ(y)` is lower semicontinuous. -/
theorem lowerSemicontinuous_lintegral {X α : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace α] (μ : Measure α) {f : X → α → ℝ≥0∞}
    (hf : ∀ y, LowerSemicontinuous fun x ↦ f x y) (hm : ∀ x, Measurable (f x)) :
    LowerSemicontinuous fun x ↦ ∫⁻ y, f x y ∂μ :=
  sorry

section Semicontinuity

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- `x ↦ μ(B(x, r))` is lower semicontinuous, for any measure `μ`. -/
theorem lowerSemicontinuous_measure_ball (μ : Measure E) (r : ℝ) :
    LowerSemicontinuous fun x ↦ μ (ball x r) :=
  sorry

end Semicontinuity

section Potentials

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

theorem lowerSemicontinuous_rieszPotential (α : ℝ) (μ : Measure E) :
    LowerSemicontinuous (rieszPotential α μ) :=
  sorry

theorem measurable_rieszPotential (α : ℝ) (μ : Measure E) : Measurable (rieszPotential α μ) :=
  sorry

theorem lowerSemicontinuous_fracMaximal (α : ℝ) (μ : Measure E) :
    LowerSemicontinuous (fracMaximal α μ) :=
  sorry

theorem measurable_fracMaximal (α : ℝ) (μ : Measure E) : Measurable (fracMaximal α μ) :=
  sorry

theorem lowerSemicontinuous_localMaximal (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    LowerSemicontinuous (localMaximal Ω lam μ) :=
  sorry

theorem measurable_localMaximal (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    Measurable (localMaximal Ω lam μ) :=
  sorry

theorem lowerSemicontinuous_localPotential (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    LowerSemicontinuous (localPotential Ω lam μ) :=
  sorry

theorem measurable_localPotential (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    Measurable (localPotential Ω lam μ) :=
  sorry

end Potentials

end BrOC
