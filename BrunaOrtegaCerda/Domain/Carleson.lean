/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Basic
public import BrunaOrtegaCerda.Domain.Boundary

/-!
# Carleson measures on a domain and condition (3) (M18, §4)

See `blueprint/M18_Theorem35Domains.md` §4.  J. Bruna, J. Ortega-Cerdà, Ann. SNS Pisa (1997),
p. 581.

`Ω` is an open set, `Ω ≠ E`, and `ν = δ dμ`.  Condition (3) of the paper is
`∫_{Ω ∖ B(x, λδ(x))} δ(x)δ(y)/|x − y|ⁿ dμ(y) ≤ C` for `x ∈ Ω`.

* `lintegral_compl_ball_edist_rpow_le`, `lintegral_annulus_edist_rpow_le`: the integrals of
  `|x − y|^{−s}` over `|x − y| ≥ ρ` (`s > a`) and over `ρ ≤ |x − y| ≤ D` (`s < a`), from
  `ν(B(x, t)) ≤ K t^a` for `t ≥ ρ`, by dyadic annuli (any measure `ν`).
* `IsCarlesonOn.exists_measure_ball_inter_le`: Carleson bounds for balls centred at interior
  points of radius `≥ κδ(x)`.
* `IsCarlesonOn.cond3`: Carleson ⇒ (3), for every open `Ω ≠ E`.
* `isCarlesonOn_iff_cond3_of_isC2Domain`: (3) ⟺ Carleson for bounded `C²` domains (the "simple
  doubling argument" of p. 581).  The unit ball is `isCarlesonOn_iff_cond3` (`Ball/Carleson.lean`).
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Tail integral** (dyadic annuli): if `ν(B(x, t)) ≤ K t^a` for all `t ≥ ρ`, with `ρ > 0`,
`a < s`, `0 ≤ s`, `K ≥ 0`, then
`∫_{|x−y| ≥ ρ} |x − y|^{−s} dν(y) ≤ 2^a/(1 − 2^{a−s}) · K ρ^{a−s}`. -/
theorem lintegral_compl_ball_edist_rpow_le {ν : Measure E} {x : E} {ρ K a s : ℝ}
    (hρ : 0 < ρ) (hs : 0 ≤ s) (has : a < s) (hK : 0 ≤ K)
    (h : ∀ t, ρ ≤ t → ν (ball x t) ≤ ENNReal.ofReal (K * t ^ a)) :
    ∫⁻ y in (ball x ρ)ᶜ, edist x y ^ (-s) ∂ν ≤
      ENNReal.ofReal ((2 : ℝ) ^ a / (1 - (2 : ℝ) ^ (a - s)) * K * ρ ^ (a - s)) := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hind : ∀ r : ℝ, (Iio r).indicator (1 : ℝ → ℝ≥0∞) ∘ (fun y ↦ dist x y) =
      (ball x r).indicator 1 := by
    intro r
    ext y
    simp [indicator, mem_ball, dist_comm]
  have hmeas : ∀ r : ℝ, Measurable fun y : E ↦ (Iio r).indicator (1 : ℝ → ℝ≥0∞) (dist x y) := by
    intro r
    have h1 : Measurable ((Iio r).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞))) :=
      measurable_const.indicator measurableSet_Iio
    have h2 : Measurable fun y : E ↦ dist x y := (continuous_const.dist continuous_id).measurable
    exact h1.comp h2
  have key : ∀ k : ℕ, ((2 : ℝ) ^ k * ρ) ^ (-s) * (K * ((2 : ℝ) ^ (k + 1) * ρ) ^ a) =
      K * 2 ^ a * ρ ^ (a - s) * ((2 : ℝ) ^ (a - s)) ^ k := by
    intro k
    have e1 : ((2 : ℝ) ^ k * ρ) ^ (-s) = (2 : ℝ) ^ (-s * k) * ρ ^ (-s) := by
      rw [Real.mul_rpow (by positivity) hρ.le, ← Real.rpow_natCast, ← Real.rpow_mul h2.le]
      ring_nf
    have e2 : ((2 : ℝ) ^ (k + 1) * ρ) ^ a = (2 : ℝ) ^ (a * (k + 1)) * ρ ^ a := by
      rw [Real.mul_rpow (by positivity) hρ.le, ← Real.rpow_natCast, ← Real.rpow_mul h2.le]
      push_cast
      ring_nf
    have e3 : ((2 : ℝ) ^ (a - s)) ^ k = (2 : ℝ) ^ ((a - s) * k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le]
    have e4 : ρ ^ (a - s) = ρ ^ a * ρ ^ (-s) := by
      rw [sub_eq_add_neg, Real.rpow_add hρ]
    have e5 : (2 : ℝ) ^ (-s * k) * 2 ^ (a * (k + 1)) = 2 ^ a * 2 ^ ((a - s) * k) := by
      rw [← Real.rpow_add h2, ← Real.rpow_add h2]
      congr 1
      ring
    rw [e1, e2, e3, e4]
    calc (2 : ℝ) ^ (-s * k) * ρ ^ (-s) * (K * ((2 : ℝ) ^ (a * (k + 1)) * ρ ^ a))
        = K * ((2 : ℝ) ^ (-s * k) * 2 ^ (a * (k + 1))) * ρ ^ (-s) * ρ ^ a := by ring
      _ = _ := by rw [e5]; ring
  have hq1 : (2 : ℝ) ^ (a - s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq0 : 0 ≤ (2 : ℝ) ^ (a - s) := Real.rpow_nonneg h2.le _
  have hA : 0 ≤ K * 2 ^ a * ρ ^ (a - s) :=
    mul_nonneg (mul_nonneg hK (Real.rpow_nonneg h2.le _)) (Real.rpow_nonneg hρ.le _)
  calc ∫⁻ y in (ball x ρ)ᶜ, edist x y ^ (-s) ∂ν
      ≤ ∫⁻ y in (ball x ρ)ᶜ, ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-s)) *
        (Iio ((2 : ℝ) ^ (k + 1) * ρ)).indicator (1 : ℝ → ℝ≥0∞) (dist x y) ∂ν := by
        refine setLIntegral_mono' measurableSet_ball.compl fun y hy ↦ ?_
        have hρd : ρ ≤ dist x y := by
          simpa [mem_ball, dist_comm, not_lt] using hy
        rw [edist_dist]
        exact ofReal_rpow_neg_le_tsum_Iio hs hρ hρd
    _ = ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-s)) *
        ∫⁻ y in (ball x ρ)ᶜ, (Iio ((2 : ℝ) ^ (k + 1) * ρ)).indicator (1 : ℝ → ℝ≥0∞)
          (dist x y) ∂ν := by
        rw [lintegral_tsum fun k ↦ ((hmeas _).const_mul _).aemeasurable]
        exact tsum_congr fun k ↦ lintegral_const_mul _ (hmeas _)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (K * 2 ^ a * ρ ^ (a - s) * ((2 : ℝ) ^ (a - s)) ^ k) := by
        refine tsum_le_tsum fun k ↦ ?_
        have hk : ρ ≤ (2 : ℝ) ^ (k + 1) * ρ :=
          le_mul_of_one_le_left hρ.le (one_le_pow₀ (by norm_num))
        have h1 : ∫⁻ y in (ball x ρ)ᶜ, (Iio ((2 : ℝ) ^ (k + 1) * ρ)).indicator
            (1 : ℝ → ℝ≥0∞) (dist x y) ∂ν ≤ ν (ball x ((2 : ℝ) ^ (k + 1) * ρ)) := by
          calc _ ≤ ∫⁻ y, (Iio ((2 : ℝ) ^ (k + 1) * ρ)).indicator
                (1 : ℝ → ℝ≥0∞) (dist x y) ∂ν := setLIntegral_le_lintegral _ _
            _ = ν (ball x ((2 : ℝ) ^ (k + 1) * ρ)) := by
                have := congrFun (hind ((2 : ℝ) ^ (k + 1) * ρ))
                simp only [Function.comp_apply] at this
                simp_rw [this]
                exact lintegral_indicator_one measurableSet_ball
        calc ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-s)) * ∫⁻ y in (ball x ρ)ᶜ,
              (Iio ((2 : ℝ) ^ (k + 1) * ρ)).indicator (1 : ℝ → ℝ≥0∞) (dist x y) ∂ν
            ≤ ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-s)) *
              ENNReal.ofReal (K * ((2 : ℝ) ^ (k + 1) * ρ) ^ a) :=
              mul_le_mul' le_rfl (h1.trans (h _ hk))
          _ = _ := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), key]
    _ = ENNReal.ofReal (2 ^ a / (1 - 2 ^ (a - s)) * K * ρ ^ (a - s)) := by
        rw [tsum_ofReal_mul_geometric hA hq0 hq1]
        congr 1
        ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Annulus integral** (dyadic annuli): if `ν(B(x, t)) ≤ K t^a` for all `t ≥ ρ`, with `D > 0`,
`0 ≤ κ < a`, `K ≥ 0`, then
`∫_{ρ ≤ |x−y| ≤ D} |x − y|^{−κ} dν(y) ≤ 2^{κ+a}/(1 − 2^{κ−a}) · K D^{a−κ}`. -/
theorem lintegral_annulus_edist_rpow_le {ν : Measure E} {x : E} {ρ D K a κ : ℝ} (hρ : 0 < ρ)
    (hD : 0 < D) (hκ : 0 ≤ κ) (hκa : κ < a) (hK : 0 ≤ K)
    (h : ∀ t, ρ ≤ t → ν (ball x t) ≤ ENNReal.ofReal (K * t ^ a)) :
    ∫⁻ y in closedBall x D \ ball x ρ, edist x y ^ (-κ) ∂ν ≤
      ENNReal.ofReal ((2 : ℝ) ^ (κ + a) / (1 - (2 : ℝ) ^ (κ - a)) * K * D ^ (a - κ)) := by
  have h2 : (0 : ℝ) < 2 := two_pos
  set S : Set E := closedBall x D \ ball x ρ
  have hS : MeasurableSet S := measurableSet_closedBall.diff measurableSet_ball
  have hdist : Measurable fun y : E ↦ dist x y := (continuous_const.dist continuous_id).measurable
  have hmeas : ∀ r : ℝ, Measurable fun y : E ↦ (Iic r).indicator (1 : ℝ → ℝ≥0∞) (dist x y) :=
    fun r ↦ (measurable_const.indicator measurableSet_Iic : Measurable
      ((Iic r).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)))).comp hdist
  have hq1 : (2 : ℝ) ^ (κ - a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq0 : 0 ≤ (2 : ℝ) ^ (κ - a) := Real.rpow_nonneg h2.le _
  have hA : 0 ≤ 2 ^ (κ + a) * K * D ^ (a - κ) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg h2.le _) hK) (Real.rpow_nonneg hD.le _)
  have key : ∀ k : ℕ, ((2 : ℝ)⁻¹ ^ (k + 1) * D) ^ (-κ) * (K * (2 * ((2 : ℝ)⁻¹ ^ k * D)) ^ a) =
      2 ^ (κ + a) * K * D ^ (a - κ) * ((2 : ℝ) ^ (κ - a)) ^ k := by
    intro k
    have hp : ∀ m : ℕ, (2 : ℝ)⁻¹ ^ m = (2 : ℝ) ^ (-(m : ℝ)) := fun m ↦ by
      rw [Real.rpow_neg h2.le, Real.rpow_natCast, inv_pow]
    have e1 : ((2 : ℝ)⁻¹ ^ (k + 1) * D) ^ (-κ) = (2 : ℝ) ^ (κ * (k + 1)) * D ^ (-κ) := by
      rw [Real.mul_rpow (by positivity) hD.le, hp, ← Real.rpow_mul h2.le]
      push_cast
      ring_nf
    have e2 : (2 * ((2 : ℝ)⁻¹ ^ k * D)) ^ a = (2 : ℝ) ^ (a - a * k) * D ^ a := by
      have e0 : 2 * (2 : ℝ)⁻¹ ^ k = (2 : ℝ) ^ (1 + -(k : ℝ)) := by
        rw [Real.rpow_add h2, Real.rpow_one, hp]
      rw [← mul_assoc, Real.mul_rpow (by positivity) hD.le, e0, ← Real.rpow_mul h2.le]
      ring_nf
    have e3 : ((2 : ℝ) ^ (κ - a)) ^ k = (2 : ℝ) ^ ((κ - a) * k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le]
    have e4 : D ^ (a - κ) = D ^ a * D ^ (-κ) := by rw [sub_eq_add_neg, Real.rpow_add hD]
    have e5 : (2 : ℝ) ^ (κ * (k + 1)) * 2 ^ (a - a * k) = 2 ^ (κ + a) * 2 ^ ((κ - a) * k) := by
      rw [← Real.rpow_add h2, ← Real.rpow_add h2]
      congr 1
      ring
    rw [e1, e2, e3, e4]
    calc (2 : ℝ) ^ (κ * (k + 1)) * D ^ (-κ) * (K * (2 ^ (a - a * k) * D ^ a))
        = K * ((2 : ℝ) ^ (κ * (k + 1)) * 2 ^ (a - a * k)) * D ^ (-κ) * D ^ a := by ring
      _ = _ := by rw [e5]; ring
  have hterm : ∀ k : ℕ, ∫⁻ y in S, (Iic ((2 : ℝ)⁻¹ ^ k * D)).indicator (1 : ℝ → ℝ≥0∞)
      (dist x y) ∂ν ≤ ENNReal.ofReal (K * (2 * ((2 : ℝ)⁻¹ ^ k * D)) ^ a) := by
    intro k
    have hDk : 0 < (2 : ℝ)⁻¹ ^ k * D := by positivity
    by_cases hk : (2 : ℝ)⁻¹ ^ k * D < ρ
    · refine (le_of_eq ?_).trans bot_le
      refine (setLIntegral_congr_fun hS fun y hy ↦ ?_).trans lintegral_zero
      refine indicator_of_notMem (fun hy' ↦ hy.2 ?_) _
      rw [mem_ball, dist_comm]
      exact lt_of_le_of_lt hy' hk
    · rw [not_lt] at hk
      refine le_trans ?_ (h (2 * ((2 : ℝ)⁻¹ ^ k * D)) (by linarith))
      rw [← lintegral_indicator_one measurableSet_ball]
      refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y ↦ ?_)
      by_cases hy : dist x y ≤ (2 : ℝ)⁻¹ ^ k * D
      · have hy' : y ∈ ball x (2 * ((2 : ℝ)⁻¹ ^ k * D)) := by
          rw [mem_ball, dist_comm]
          linarith
        rw [indicator_of_mem hy', indicator_of_mem (mem_Iic.2 hy)]
        rfl
      · rw [indicator_of_notMem (fun hy' ↦ hy (mem_Iic.1 hy'))]
        exact bot_le
  calc ∫⁻ y in S, edist x y ^ (-κ) ∂ν
      ≤ ∫⁻ y in S, ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * D) ^ (-κ)) *
        (Iic ((2 : ℝ)⁻¹ ^ k * D)).indicator (1 : ℝ → ℝ≥0∞) (dist x y) ∂ν := by
        refine setLIntegral_mono' hS fun y hy ↦ ?_
        have h1 : dist x y ≤ D := by simpa [dist_comm] using hy.1
        have h0 : ρ ≤ dist x y := by simpa [mem_ball, dist_comm, not_lt] using hy.2
        rw [edist_dist]
        exact ofReal_rpow_neg_le_tsum_Iic hκ (hρ.trans_le h0) h1
    _ = ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * D) ^ (-κ)) *
        ∫⁻ y in S, (Iic ((2 : ℝ)⁻¹ ^ k * D)).indicator (1 : ℝ → ℝ≥0∞) (dist x y) ∂ν := by
        rw [lintegral_tsum fun k ↦ ((hmeas _).const_mul _).aemeasurable]
        exact tsum_congr fun k ↦ lintegral_const_mul _ (hmeas _)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal
        (2 ^ (κ + a) * K * D ^ (a - κ) * ((2 : ℝ) ^ (κ - a)) ^ k) := by
        refine tsum_le_tsum fun k ↦ ?_
        rw [← key, ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
        exact mul_le_mul' le_rfl (hterm k)
    _ = _ := by
        rw [tsum_ofReal_mul_geometric hA hq0 hq1]
        congr 1
        ring

omit [BorelSpace E] in
/-- Carleson bounds for balls centred at interior points: if `ν` is Carleson on `Ω` and
`κ > 0`, then `ν(B(x, t) ∩ Ω) ≤ C tⁿ⁻¹` for `x ∈ Ω` and `t ≥ κδ(x)`
(`B(x, t) ⊆ B(ξ, (1 + κ⁻¹) t)` for a nearest boundary point `ξ`). -/
theorem IsCarlesonOn.exists_measure_ball_inter_le {Ω : Set E} {ν : Measure E}
    (hΩo : IsOpen Ω) (hne : Ω ≠ univ) (h : IsCarlesonOn Ω ν) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ω, ∀ t : ℝ, κ * bdist Ω x ≤ t →
      ν (ball x t ∩ Ω) ≤ ENNReal.ofReal (C * t ^ ((finrank ℝ E : ℝ) - 1)) := by
  obtain ⟨C₀, hC₀⟩ := h
  refine ⟨max C₀ 0 * (1 + κ⁻¹) ^ ((finrank ℝ E : ℝ) - 1), by positivity, ?_⟩
  intro x hx t ht
  have hd : 0 < bdist Ω x := bdist_pos hΩo hne hx
  have ht0 : 0 < t := lt_of_lt_of_le (mul_pos hκ hd) ht
  obtain ⟨ξ, hξ, hdist⟩ := exists_mem_frontier_dist_eq_bdist hne hx
  have h1 : bdist Ω x ≤ κ⁻¹ * t := by
    calc bdist Ω x = κ⁻¹ * (κ * bdist Ω x) := by field_simp
      _ ≤ κ⁻¹ * t := mul_le_mul_of_nonneg_left ht (inv_nonneg.2 hκ.le)
  have hsub : ball x t ⊆ ball ξ ((1 + κ⁻¹) * t) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    calc dist y ξ ≤ dist y x + dist x ξ := dist_triangle _ _ _
      _ < t + bdist Ω x := by rw [hdist]; linarith
      _ ≤ t + κ⁻¹ * t := by linarith
      _ = (1 + κ⁻¹) * t := by ring
  calc ν (ball x t ∩ Ω) ≤ ν (ball ξ ((1 + κ⁻¹) * t) ∩ Ω) :=
        measure_mono (inter_subset_inter_left _ hsub)
    _ ≤ ENNReal.ofReal (C₀ * ((1 + κ⁻¹) * t) ^ ((finrank ℝ E : ℝ) - 1)) :=
        hC₀ ξ hξ _ (by positivity)
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow (by positivity) ht0.le, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
          (Real.rpow_nonneg ht0.le _)

/-- **Carleson ⇒ (3)**: if `δ dμ` is Carleson on `Ω` and `0 < λ < 1`, then
`∫_{Ω ∖ B(x, λδ(x))} δ(x) δ(y) |x − y|^{−n} dμ(y) ≤ C` for all `x ∈ Ω`. -/
theorem IsCarlesonOn.cond3 [Nontrivial E] {Ω : Set E} {μ : Measure E} (hΩo : IsOpen Ω)
    (hne : Ω ≠ univ)
    (hcarl : IsCarlesonOn Ω
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)))
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ x ∈ Ω,
      ∫⁻ y in Ω \ ball x (lam * bdist Ω x),
          ENNReal.ofReal (bdist Ω x) * ENNReal.ofReal (bdist Ω y) *
            edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C := by
  obtain ⟨hl0, hl1⟩ := hlam
  obtain ⟨Cg, hCg0, hCg⟩ := hcarl.exists_measure_ball_inter_le hΩo hne hl0
  have hn1 : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast Module.finrank_pos
  refine ⟨2 ^ finrank ℝ E * Cg / lam, fun x hx ↦ ?_⟩
  set ν := μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y) with hν
  set d := bdist Ω x
  have hd0 : 0 < d := bdist_pos hΩo hne hx
  have hmδ : Measurable fun y : E ↦ ENNReal.ofReal (bdist Ω y) :=
    ENNReal.measurable_ofReal.comp (measurable_bdist _)
  have hmk : Measurable fun y : E ↦ edist x y ^ (-(finrank ℝ E : ℝ)) :=
    (measurable_const.edist measurable_id).pow_const _
  have hstep1 : ∫⁻ y in Ω \ ball x (lam * d),
      ENNReal.ofReal d * ENNReal.ofReal (bdist Ω y) *
        edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ =
      ENNReal.ofReal d * ∫⁻ y in (ball x (lam * d))ᶜ, edist x y ^ (-(finrank ℝ E : ℝ))
        ∂(ν.restrict Ω) := by
    have e1 : ∫⁻ y in (ball x (lam * d))ᶜ, edist x y ^ (-(finrank ℝ E : ℝ))
        ∂(ν.restrict Ω) = ∫⁻ y in Ω \ ball x (lam * d),
          ENNReal.ofReal (bdist Ω y) * edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ := by
      rw [Measure.restrict_restrict measurableSet_ball.compl, hν,
        setLIntegral_withDensity_eq_setLIntegral_mul μ hmδ hmk
          (measurableSet_ball.compl.inter hΩo.measurableSet)]
      rw [sdiff_eq, inter_comm]
      rfl
    rw [e1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [mul_assoc]
  have hstep2 : ∫⁻ y in (ball x (lam * d))ᶜ, edist x y ^ (-(finrank ℝ E : ℝ))
      ∂(ν.restrict Ω) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((finrank ℝ E : ℝ) - 1) /
        (1 - (2 : ℝ) ^ ((finrank ℝ E : ℝ) - 1 - finrank ℝ E)) * Cg *
          (lam * d) ^ ((finrank ℝ E : ℝ) - 1 - finrank ℝ E)) := by
    refine lintegral_compl_ball_edist_rpow_le (mul_pos hl0 hd0) (by linarith) (by linarith) hCg0
      fun t ht ↦ ?_
    rw [Measure.restrict_apply measurableSet_ball]
    exact hCg x hx t ht
  have hexp : (finrank ℝ E : ℝ) - 1 - finrank ℝ E = -1 := by ring
  rw [hstep1]
  refine (mul_le_mul' le_rfl hstep2).trans ?_
  rw [← ENNReal.ofReal_mul hd0.le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hexp, Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_sub_one (by norm_num),
    Real.rpow_natCast]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
/-- Basic consequence of (3): the `ν`-mass of a subset `S` of `(Ω ∖ B(p, λδ(p))) ∩ B(p, R)` is
at most `C / (δ(p) R^{−n})`. -/
theorem withDensity_le_of_cond3 {Ω : Set E} (hΩo : IsOpen Ω)
    (hne : Ω ≠ univ) {μ : Measure E} {lam : ℝ} {C : ℝ}
    (hC : ∀ x ∈ Ω,
      ∫⁻ y in Ω \ ball x (lam * bdist Ω x),
          ENNReal.ofReal (bdist Ω x) * ENNReal.ofReal (bdist Ω y) *
            edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C)
    {p : E} (hp : p ∈ Ω) {R : ℝ} (hR : 0 < R) {S : Set E}
    (hS : S ⊆ (Ω \ ball p (lam * bdist Ω p)) ∩ ball p R) :
    (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)) S ≤
      ENNReal.ofReal (C / (bdist Ω p * R ^ (-(finrank ℝ E : ℝ)))) := by
  set T := (Ω \ ball p (lam * bdist Ω p)) ∩ ball p R
  have hT : MeasurableSet T :=
    (hΩo.measurableSet.diff measurableSet_ball).inter measurableSet_ball
  have hd : 0 < bdist Ω p := bdist_pos hΩo hne hp
  have hpos : 0 < bdist Ω p * R ^ (-(finrank ℝ E : ℝ)) :=
    mul_pos hd (Real.rpow_pos_of_pos hR _)
  have h1 : ENNReal.ofReal (bdist Ω p * R ^ (-(finrank ℝ E : ℝ))) *
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)) T ≤ ENNReal.ofReal C := by
    rw [withDensity_apply _ hT, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ y in T, ENNReal.ofReal (bdist Ω p * R ^ (-(finrank ℝ E : ℝ))) *
            ENNReal.ofReal (bdist Ω y) ∂μ
        ≤ ∫⁻ y in T, ENNReal.ofReal (bdist Ω p) *
            ENNReal.ofReal (bdist Ω y) * edist p y ^ (-(finrank ℝ E : ℝ)) ∂μ := by
          refine setLIntegral_mono' hT fun y hy ↦ ?_
          have hedist : edist p y ≤ ENNReal.ofReal R := by
            have : dist y p < R := mem_ball.1 hy.2
            rw [edist_dist, dist_comm]
            exact ENNReal.ofReal_le_ofReal this.le
          have hle := ennreal_rpow_le_rpow_of_nonpos hedist
            (neg_nonpos.2 (Nat.cast_nonneg (finrank ℝ E)))
          rw [ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_rpow_of_pos hR, mul_right_comm]
          exact mul_le_mul' le_rfl hle
      _ ≤ ∫⁻ y in Ω \ ball p (lam * bdist Ω p),
            ENNReal.ofReal (bdist Ω p) * ENNReal.ofReal (bdist Ω y) *
              edist p y ^ (-(finrank ℝ E : ℝ)) ∂μ := lintegral_mono_set inter_subset_left
      _ ≤ ENNReal.ofReal C := hC p hp
  have hne0 : ENNReal.ofReal (bdist Ω p * R ^ (-(finrank ℝ E : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hpos).ne'
  calc (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)) S
      ≤ (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)) T := measure_mono hS
    _ = (ENNReal.ofReal (bdist Ω p * R ^ (-(finrank ℝ E : ℝ))))⁻¹ *
        (ENNReal.ofReal (bdist Ω p * R ^ (-(finrank ℝ E : ℝ))) *
          (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)) T) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal (bdist Ω p * R ^ (-(finrank ℝ E : ℝ))))⁻¹ *
        ENNReal.ofReal C := mul_le_mul' le_rfl h1
    _ = ENNReal.ofReal (C / (bdist Ω p * R ^ (-(finrank ℝ E : ℝ)))) := by
        rw [← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le),
          inv_mul_eq_div, mul_comm]

omit [FiniteDimensional ℝ E] in
/-- The two points behind (3) ⇒ Carleson: let (3) hold with the constant `C ≥ 0`, and let
`B(ξ − Rn, R) ⊆ Ω` with `ξ ∈ ∂Ω`, `|n| = 1`.  For `0 < r ≤ R`, `κ = (1 − λ)/(1 + λ)`, `r ≤ T` and
`S ⊆ Ω ∩ B(ξ, T)`: `ν(S) ≤ (1 + κ⁻¹) C (2T)ⁿ/r`.  Condition (3) at `x₁ = ξ − rn` controls
`S ∖ B(x₁, λr)`, and at `x₂ = ξ − κrn` it controls `B(x₁, λr)`. -/
theorem withDensity_le_of_cond3_of_ball_subset {Ω : Set E} (hΩo : IsOpen Ω) (hne : Ω ≠ univ)
    {μ : Measure E} {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ Ω, ∫⁻ y in Ω \ ball x (lam * bdist Ω x),
      ENNReal.ofReal (bdist Ω x) * ENNReal.ofReal (bdist Ω y) *
        edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C)
    {ξ n : E} {R r T : ℝ} (hξ : ξ ∈ frontier Ω) (hn : ‖n‖ = 1) (hin : ball (ξ - R • n) R ⊆ Ω)
    (hr : 0 < r) (hrR : r ≤ R) (hrT : r ≤ T) {S : Set E} (hSΩ : S ⊆ Ω) (hST : S ⊆ ball ξ T) :
    (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)) S ≤
      ENNReal.ofReal ((1 + ((1 - lam) / (1 + lam))⁻¹) * C * (2 * T) ^ finrank ℝ E / r) := by
  obtain ⟨hl0, hl1⟩ := hlam
  set κ := (1 - lam) / (1 + lam) with hκdef
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  have hκ1 : κ < 1 := by rw [hκdef, div_lt_one (by linarith)]; linarith
  have hκid : 1 - κ - lam = lam * κ := by rw [hκdef]; field_simp; ring
  have hκr : κ * r < r := by nlinarith
  have hκr0 : 0 < κ * r := mul_pos hκ0 hr
  have hT : 0 < T := hr.trans_le hrT
  set x₁ : E := ξ - r • n
  set x₂ : E := ξ - (κ * r) • n
  have hδ₁ : bdist Ω x₁ = r := bdist_sub_smul hΩo hξ hn hin hr.le hrR
  have hδ₂ : bdist Ω x₂ = κ * r := bdist_sub_smul hΩo hξ hn hin hκr0.le (by linarith)
  have hx₁ : x₁ ∈ Ω := (bdist_pos_iff hΩo hne).1 (by rw [hδ₁]; exact hr)
  have hx₂ : x₂ ∈ Ω := (bdist_pos_iff hΩo hne).1 (by rw [hδ₂]; exact hκr0)
  have hd : ∀ u v : ℝ, dist (ξ - u • n) (ξ - v • n) = |u - v| := fun u v ↦ by
    have := dist_add_smul_add_smul ξ n hn (-u) (-v)
    rw [neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    rw [this, ← abs_neg]
    congr 1
    ring
  have h12 : dist x₁ x₂ = (1 - κ) * r := by
    rw [hd, abs_of_nonneg (by linarith)]
    ring
  have hξ₁ : dist ξ x₁ = r := by
    have := hd 0 r
    rwa [zero_smul, sub_zero, zero_sub, abs_neg, abs_of_pos hr] at this
  have hpow : ∀ d : ℝ, C / (d * (2 * T) ^ (-(finrank ℝ E : ℝ))) =
      C * (2 * T) ^ finrank ℝ E / d := fun d ↦ by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_mul_eq_div_div, div_inv_eq_mul]
    ring
  have hS₁ := withDensity_le_of_cond3 hΩo hne hC hx₁ (R := 2 * T) (by linarith)
    (S := S \ ball x₁ (lam * bdist Ω x₁)) (by
      refine fun y hy ↦ ⟨⟨hSΩ hy.1, hy.2⟩, ?_⟩
      have h2 := mem_ball.1 (hST hy.1)
      rw [mem_ball]
      linarith [dist_triangle y ξ x₁])
  have hS₂ := withDensity_le_of_cond3 hΩo hne hC hx₂ (R := 2 * T) (by linarith)
    (S := ball x₁ (lam * bdist Ω x₁)) (by
      intro y hy
      refine ⟨⟨ball_subset_of_le_one hl1.le x₁ hy, fun hy2 ↦ ?_⟩, ?_⟩
      · rw [mem_ball, hδ₁] at hy
        rw [mem_ball, hδ₂] at hy2
        have := dist_triangle_left x₁ x₂ y
        rw [h12] at this
        nlinarith
      · rw [mem_ball, hδ₁] at hy
        rw [mem_ball]
        have := dist_triangle y x₁ x₂
        rw [h12] at this
        nlinarith)
  rw [hpow] at hS₁
  rw [hpow, hδ₂] at hS₂
  calc (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)) S
      ≤ (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y))
          ((S \ ball x₁ (lam * bdist Ω x₁)) ∪ ball x₁ (lam * bdist Ω x₁)) :=
        measure_mono (by rw [sdiff_union_self]; exact subset_union_left)
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C * (2 * T) ^ finrank ℝ E / r) +
          ENNReal.ofReal (C * (2 * T) ^ finrank ℝ E / (κ * r)) :=
        add_le_add (hS₁.trans_eq (by rw [hδ₁])) hS₂
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp

/-- **(3) ⇒ Carleson** (the "simple doubling argument" of p. 581) for a bounded `C²` domain. -/
theorem isCarlesonOn_of_cond3 [Nontrivial E] {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (h3 : ∃ C : ℝ, ∀ x ∈ Ω, ∫⁻ y in Ω \ ball x (lam * bdist Ω x),
      ENNReal.ofReal (bdist Ω x) * ENNReal.ofReal (bdist Ω y) *
        edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C) :
    IsCarlesonOn Ω (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)) := by
  obtain ⟨C₃, hC₃⟩ := h3
  have hC' := fun x hx ↦ (hC₃ x hx).trans (ENNReal.ofReal_le_ofReal (le_max_left C₃ 0))
  obtain ⟨R, hR, hb⟩ := hΩ.exists_hasUniformBalls
  have hn1 : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast Module.finrank_pos
  set c := (1 + ((1 - lam) / (1 + lam))⁻¹) * max C₃ 0
  have hc : 0 ≤ c := by
    have : 0 < (1 - lam) / (1 + lam) := div_pos (by linarith [hlam.2]) (by linarith [hlam.1])
    have : 0 ≤ max C₃ 0 := le_max_right _ _
    positivity
  set T := max R (diam Ω + 1)
  have hq : 0 < R ^ ((finrank ℝ E : ℝ) - 1) := Real.rpow_pos_of_pos hR _
  refine ⟨max (c * 2 ^ finrank ℝ E) (c * (2 * T) ^ finrank ℝ E / R / R ^ ((finrank ℝ E : ℝ) - 1)),
    fun ξ hξ r hr ↦ ?_⟩
  obtain ⟨n, hn, hin, -⟩ := hb ξ hξ
  rcases le_total r R with hrR | hRr
  · refine (withDensity_le_of_cond3_of_ball_subset hΩ.isOpen hΩ.ne_univ hlam (le_max_right _ _) hC'
      hξ hn hin hr hrR le_rfl inter_subset_right inter_subset_left).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have e : (2 * r) ^ finrank ℝ E / r = 2 ^ finrank ℝ E * r ^ ((finrank ℝ E : ℝ) - 1) := by
      rw [mul_pow, Real.rpow_sub_one hr.ne', Real.rpow_natCast, mul_div_assoc]
    rw [mul_div_assoc, e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _)
  · refine (withDensity_le_of_cond3_of_ball_subset (T := T) hΩ.isOpen hΩ.ne_univ hlam
      (le_max_right _ _) hC' hξ hn hin hR le_rfl (le_max_left _ _) inter_subset_right
      fun y hy ↦ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [mem_ball]
      have hd : dist y ξ ≤ diam (closure Ω) := dist_le_diam_of_mem hΩ.isBounded.closure
        (subset_closure hy.2) (frontier_subset_closure hξ)
      rw [diam_closure] at hd
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · calc c * (2 * T) ^ finrank ℝ E / R
          = c * (2 * T) ^ finrank ℝ E / R / R ^ ((finrank ℝ E : ℝ) - 1) *
              R ^ ((finrank ℝ E : ℝ) - 1) := (div_mul_cancel₀ _ hq.ne').symm
        _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow hR.le hRr (by linarith)) hq.le
            (le_trans (by positivity) (le_max_left _ _))

/-- **§3.6: (3) holds iff `δ dμ` is a Carleson measure**, for a bounded `C²` domain `Ω`, any
`0 < λ < 1` and any measure `μ`. -/
theorem isCarlesonOn_iff_cond3_of_isC2Domain [Nontrivial E] {Ω : Set E} (hΩ : IsC2Domain Ω)
    {μ : Measure E} {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    IsCarlesonOn Ω (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)) ↔
      ∃ C : ℝ, ∀ x ∈ Ω,
        ∫⁻ y in Ω \ ball x (lam * bdist Ω x),
            ENNReal.ofReal (bdist Ω x) * ENNReal.ofReal (bdist Ω y) *
              edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C :=
  ⟨fun h ↦ h.cond3 hΩ.isOpen hΩ.ne_univ hlam, isCarlesonOn_of_cond3 hΩ hlam⟩

end BrOC
