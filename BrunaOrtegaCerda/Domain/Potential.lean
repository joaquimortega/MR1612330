/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Domain.Carleson
public import BrunaOrtegaCerda.Domain.ReflectedKernel

/-!
# Sufficiency in Theorem 3.5 for `C²` domains (M18, §5)

See `blueprint/M18_Theorem35Domains.md` §5.  J. Bruna, J. Ortega-Cerdà, Ann. SNS Pisa (1997),
p. 581.

Let `Ω` be a bounded `C²` domain, `z` a reflection of `Ω` and `k = reflectedKernel z`.  If `δ dμ` is
a Carleson measure on `Ω` and condition (2) holds for some `0 < λ < 1`, then
`u(y) = ∫_Ω k(x, y) dμ(x)` (`reflectedPotential`) is bounded on `Ω` and `Δu = μ` weakly on `Ω`.

* near part (`|x − y| < (λ/2)δ(y)`): the near bound of `k` and the layer-cake identity give (2);
* far part: the far bound of `k`; its first term is condition (3) at `λ/2`, and the second one is
  `∫ |x − y|^{2−n} δ(x) dμ(x)`, bounded because `δ dμ` is Carleson and `n − 2 < n − 1`;
* the bound of `∫_Ω |k(x, y)| dμ(x)`, uniform in `y`, also gives the integrability for Fubini.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {A : ℝ} {z : E → E} {μ : Measure E}

/-- The potential `u(y) = ∫_Ω k(x, y) dμ(x)` of `μ` with the kernel `reflectedKernel z`. -/
def reflectedPotential (Ω : Set E) (z : E → E) (μ : Measure E) (y : E) : ℝ :=
  ∫ x in Ω, reflectedKernel z x y ∂μ

/-- The second term of the far bound: if `δ dμ` is Carleson on a bounded open `Ω ≠ E`, then
`∫_{Ω ∖ B(y, κδ(y))} δ(x) |x − y|^{2−n} dμ(x) ≤ C` for `y ∈ Ω`. -/
theorem IsCarlesonOn.exists_lintegral_edist_rpow_le (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hne : Ω ≠ univ) (hn : 2 ≤ finrank ℝ E)
    (hcarl : IsCarlesonOn Ω (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y))) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ C : ℝ, ∀ y ∈ Ω, ∫⁻ x in Ω \ ball y (κ * bdist Ω y),
      ENNReal.ofReal (bdist Ω x) * edist y x ^ (-((finrank ℝ E : ℝ) - 2)) ∂μ ≤
        ENNReal.ofReal C := by
  obtain ⟨K, hK0, hK⟩ := hcarl.exists_measure_ball_inter_le hΩo hne hκ
  have hn' : (2 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
  set D := diam Ω + 1
  have hD : 0 < D := by have := diam_nonneg (s := Ω); positivity
  set ν := μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)
  set n : ℝ := (finrank ℝ E : ℝ)
  refine ⟨2 ^ (n - 2 + (n - 1)) / (1 - 2 ^ (n - 2 - (n - 1))) * K * D ^ (n - 1 - (n - 2)),
    fun y hy ↦ ?_⟩
  have hρ : 0 < κ * bdist Ω y := mul_pos hκ (bdist_pos hΩo hne hy)
  have hmδ : Measurable fun y : E ↦ ENNReal.ofReal (bdist Ω y) :=
    ENNReal.measurable_ofReal.comp (measurable_bdist _)
  have hmk : Measurable fun x : E ↦ edist y x ^ (-(n - 2)) :=
    (measurable_const.edist measurable_id).pow_const _
  have hF : MeasurableSet (Ω \ ball y (κ * bdist Ω y)) :=
    hΩo.measurableSet.diff measurableSet_ball
  have hsub : Ω \ ball y (κ * bdist Ω y) ⊆ (closedBall y D \ ball y (κ * bdist Ω y)) ∩ Ω :=
    fun x hx ↦ ⟨⟨mem_closedBall.2 ((dist_le_diam_of_mem hΩb hx.1 hy).trans (by linarith)), hx.2⟩,
      hx.1⟩
  calc ∫⁻ x in Ω \ ball y (κ * bdist Ω y),
        ENNReal.ofReal (bdist Ω x) * edist y x ^ (-(n - 2)) ∂μ
      = ∫⁻ x in Ω \ ball y (κ * bdist Ω y), edist y x ^ (-(n - 2)) ∂ν :=
        (setLIntegral_withDensity_eq_setLIntegral_mul μ hmδ hmk hF).symm
    _ ≤ ∫⁻ x in (closedBall y D \ ball y (κ * bdist Ω y)) ∩ Ω,
          edist y x ^ (-(n - 2)) ∂ν := lintegral_mono_set hsub
    _ = ∫⁻ x in closedBall y D \ ball y (κ * bdist Ω y),
          edist y x ^ (-(n - 2)) ∂(ν.restrict Ω) := by
        rw [Measure.restrict_restrict (measurableSet_closedBall.diff measurableSet_ball)]
    _ ≤ _ := lintegral_annulus_edist_rpow_le hρ hD (by linarith)
        (show n - 2 < n - 1 by linarith) hK0 fun t ht ↦ by
          rw [Measure.restrict_apply measurableSet_ball]
          exact hK y hy t ht

/-- **Far part**: if `δ dμ` is Carleson on `Ω` and `0 < λ < 1`, there is `C` with
`∫_{Ω ∖ B(y, (λ/2)δ(y))} |k(x, y)| dμ(x) ≤ C` for `y ∈ Ω`. -/
theorem IsFarReflection.exists_lintegral_compl_ball_le (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) (hz : IsFarReflection Ω A z)
    (hcarl : IsCarlesonOn Ω (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y))) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ≥0, ∀ y ∈ Ω, ∫⁻ x in Ω \ ball y (lam / 2 * bdist Ω y),
      ‖reflectedKernel z x y‖ₑ ∂μ ≤ C := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hl2 : lam / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
  obtain ⟨C, hC0, hC⟩ := hz.exists_abs_reflectedKernel_le_far hΩ.isOpen hΩ.ne_univ hlam.1
  obtain ⟨C₁, hC₁⟩ := hcarl.cond3 hΩ.isOpen hΩ.ne_univ hl2
  obtain ⟨C₂, hC₂⟩ := hcarl.exists_lintegral_edist_rpow_le hΩ.isOpen hΩ.isBounded hΩ.ne_univ hn
    hl2.1
  refine ⟨C.toNNReal * (C₁.toNNReal + C₂.toNNReal), fun y hy ↦ ?_⟩
  set F := Ω \ ball y (lam / 2 * bdist Ω y)
  have hF : MeasurableSet F := hΩ.isOpen.measurableSet.diff measurableSet_ball
  have hδ : Measurable fun x : E ↦ ENNReal.ofReal (bdist Ω x) :=
    ENNReal.measurable_ofReal.comp (measurable_bdist _)
  have hed : ∀ s : ℝ, Measurable fun x : E ↦ edist y x ^ s := fun s ↦
    (measurable_const.edist measurable_id).pow_const _
  have hm : Measurable fun x : E ↦ ENNReal.ofReal (bdist Ω y) * ENNReal.ofReal (bdist Ω x) *
      edist y x ^ (-(finrank ℝ E : ℝ)) := (hδ.const_mul _).mul (hed _)
  have hpt : ∀ x ∈ F, ‖reflectedKernel z x y‖ₑ ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (bdist Ω y) * ENNReal.ofReal (bdist Ω x) *
          edist y x ^ (-(finrank ℝ E : ℝ)) +
        ENNReal.ofReal (bdist Ω x) * edist y x ^ (-((finrank ℝ E : ℝ) - 2))) := by
    intro x hx
    have hd : lam / 2 * bdist Ω y ≤ dist x y := not_lt.1 hx.2
    have hpos : 0 < dist x y := (mul_pos hl2.1 (bdist_pos hΩ.isOpen hΩ.ne_univ hy)).trans_le hd
    have hδx := bdist_nonneg Ω x
    have hδy := bdist_nonneg Ω y
    rw [edist_comm, edist_dist, ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_rpow_of_pos hpos,
      ← ENNReal.ofReal_mul hδy, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hδx,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC0,
      Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((hC x hx.1 y hy hd).trans_eq ?_)
    rw [neg_sub]
    ring
  calc ∫⁻ x in F, ‖reflectedKernel z x y‖ₑ ∂μ
      ≤ ∫⁻ x in F, ENNReal.ofReal C * (ENNReal.ofReal (bdist Ω y) * ENNReal.ofReal (bdist Ω x) *
          edist y x ^ (-(finrank ℝ E : ℝ)) +
        ENNReal.ofReal (bdist Ω x) * edist y x ^ (-((finrank ℝ E : ℝ) - 2))) ∂μ :=
        setLIntegral_mono' hF hpt
    _ = ENNReal.ofReal C * (∫⁻ x in F, ENNReal.ofReal (bdist Ω y) * ENNReal.ofReal (bdist Ω x) *
          edist y x ^ (-(finrank ℝ E : ℝ)) ∂μ +
        ∫⁻ x in F, ENNReal.ofReal (bdist Ω x) * edist y x ^ (-((finrank ℝ E : ℝ) - 2)) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left hm]
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal C₁ + ENNReal.ofReal C₂) :=
        mul_le_mul' le_rfl (add_le_add (hC₁ y hy) (hC₂ y hy))
    _ = _ := by push_cast; rfl

/-- **The potential of `|k|` is bounded**: under the Carleson condition and (2),
`∫_Ω |k(x, y)| dμ(x) ≤ C` for all `y ∈ Ω`. -/
theorem IsFarReflection.exists_lintegral_enorm_reflectedKernel_le (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) (hz : IsFarReflection Ω A z)
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hcarl : IsCarlesonOn Ω (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)))
    (h2 : ∃ C : ℝ, ∀ x ∈ Ω, ∫⁻ r in Ioo 0 (lam * bdist Ω x),
      μ (ball x r) * ENNReal.ofReal r ^ (1 - (finrank ℝ E : ℝ)) ≤ ENNReal.ofReal C) :
    ∃ C : ℝ≥0, ∀ y ∈ Ω, ∫⁻ x in Ω, ‖reflectedKernel z x y‖ₑ ∂μ ≤ C := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C₂, hC₂⟩ := h2
  obtain ⟨Cn, hCn⟩ := hz.exists_enorm_reflectedKernel_le_near hn hΩ.isOpen hΩ.ne_univ hlam
  obtain ⟨Cf, hCf⟩ := hz.exists_lintegral_compl_ball_le hn hΩ hcarl hlam
  refine ⟨Cn.toNNReal * C₂.toNNReal + Cf, fun y hy ↦ ?_⟩
  have hd : 0 < bdist Ω y := bdist_pos hΩ.isOpen hΩ.ne_univ hy
  have hsub : closedBall y (lam * bdist Ω y) ⊆ Ω :=
    closedBall_subset_of_lt_bdist (by nlinarith [hlam.2])
  have hfin : μ (ball y (lam * bdist Ω y)) < ∞ :=
    (measure_mono ball_subset_closedBall).trans_lt (hμ _ (isCompact_closedBall _ _) hsub)
  have hnear := setLIntegral_ball_le_of_le_lintegral_Ioo hfin (hCn y hy)
  rw [show lam * bdist Ω y / 2 = lam / 2 * bdist Ω y by ring] at hnear
  calc ∫⁻ x in Ω, ‖reflectedKernel z x y‖ₑ ∂μ
      ≤ ∫⁻ x in ball y (lam / 2 * bdist Ω y) ∪ (Ω \ ball y (lam / 2 * bdist Ω y)),
          ‖reflectedKernel z x y‖ₑ ∂μ := lintegral_mono_set (by
        rw [union_sdiff_self]
        exact subset_union_right)
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal Cn * ENNReal.ofReal C₂ + Cf :=
        add_le_add (hnear.trans (mul_le_mul' le_rfl (hC₂ y hy))) (hCf y hy)
    _ = _ := by push_cast; rfl

/-- **The potential solves `Δu = μ`** weakly on `Ω`, and it is bounded there, provided
`y ↦ ∫_Ω |k(x, y)| dμ(x)` is bounded on `Ω`. -/
theorem IsFarReflection.isWeakLaplacian_reflectedPotential [Nontrivial E] (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hne : Ω ≠ univ) (hz : IsFarReflection Ω A z)
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {C : ℝ≥0}
    (hC : ∀ y ∈ Ω, ∫⁻ x in Ω, ‖reflectedKernel z x y‖ₑ ∂μ ≤ C) :
    (∀ y ∈ Ω, |reflectedPotential Ω z μ y| ≤ C) ∧
      IsWeakLaplacian Ω (reflectedPotential Ω z μ) μ := by
  have : SigmaFinite (μ.restrict Ω) := sigmaFinite_restrict hΩo hμ
  have hmeas := measurable_reflectedKernel hz.measurable
  have hbound : ∀ y ∈ Ω, |reflectedPotential Ω z μ y| ≤ C := fun y hy ↦ by
    have h : ‖reflectedPotential Ω z μ y‖ₑ ≤ C :=
      (eNorm_integral_le_lintegral_eNorm _).trans (hC y hy)
    rw [← Real.norm_eq_abs]
    exact_mod_cast h
  refine ⟨hbound, ?_, fun Φ hΦ ↦ ?_⟩
  · have hsm : StronglyMeasurable (reflectedPotential Ω z μ) :=
      StronglyMeasurable.integral_prod_left (f := fun x y ↦ reflectedKernel z x y)
        (μ := μ.restrict Ω) hmeas.stronglyMeasurable
    exact (IntegrableOn.of_bound hΩb.measure_lt_top hsm.aestronglyMeasurable C
      (ae_restrict_of_forall_mem hΩo.measurableSet hbound)).locallyIntegrableOn
  · have hΔc : Continuous (Δ Φ) := (hΦ.laplacian.contDiff (k := 0)).continuous
    have hint : Integrable (Function.uncurry fun x y ↦ reflectedKernel z x y * Δ Φ y)
        ((μ.restrict Ω).prod volume) := by
      have hm : Measurable (Function.uncurry fun x y ↦ reflectedKernel z x y * Δ Φ y) :=
        hmeas.mul (hΔc.measurable.comp measurable_snd)
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm.eNorm.aemeasurable]
      calc ∫⁻ y, ∫⁻ x in Ω, ‖reflectedKernel z x y * Δ Φ y‖ₑ ∂μ
          ≤ ∫⁻ y, C * ‖Δ Φ y‖ₑ := by
            refine lintegral_mono fun y ↦ ?_
            simp only [eNorm_mul]
            rw [lintegral_mul_const' _ _ eNorm_ne_top]
            by_cases hy : y ∈ Ω
            · exact mul_le_mul' (hC y hy) le_rfl
            · rw [hΦ.laplacian.eq_zero_of_notMem hy]
              simp
        _ = C * ∫⁻ y, ‖Δ Φ y‖ₑ := lintegral_const_mul' _ _ ENNReal.coe_ne_top
        _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top
            (hΔc.integrable_of_hasCompactSupport hΦ.laplacian.2.1).2
    calc ∫ y, reflectedPotential Ω z μ y * Δ Φ y
        = ∫ y, (∫ x in Ω, reflectedKernel z x y * Δ Φ y ∂μ) := by
          simp only [reflectedPotential, integral_mul_const]
      _ = ∫ x in Ω, (∫ y, reflectedKernel z x y * Δ Φ y) ∂μ := (integral_integral_swap hint).symm
      _ = ∫ x in Ω, Φ x ∂μ := setIntegral_congr_fun hΩo.measurableSet fun x hx ↦
          integral_reflectedKernel_mul_laplacian hΦ (hz.notMem hΩo hne hx)
      _ = ∫ x, Φ x ∂μ :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hΦ.eq_zero_of_notMem hx

end BrOC
