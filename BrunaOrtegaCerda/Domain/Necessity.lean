/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Ball.Necessity
public import BrunaOrtegaCerda.Domain.Balls
public import BrunaOrtegaCerda.Foundations.UnitCut

/-!
# Necessity of the Carleson condition in Theorem 3.5 for `C²` domains (M18, §6)

See `blueprint/M18_Theorem35Domains.md` §6.  J. Bruna, J. Ortega-Cerdà, Ann. SNS Pisa (1997),
p. 581.

Let `Δu = μ` weakly on `Ω` with `|u| ≤ M` a.e.

* `IsWeakLaplacian.lintegral_le_of_contDiff_two`: `∫ Φ dμ ≤ M ∫ |ΔΦ|` for `Φ ≥ 0` in `C²_c(Ω)`
  (mollification and Fatou).
* `IsWeakLaplacian.lintegral_le_of_nonpos_compl`: `∫ w⁺ dμ ≤ 2M ∫_Ω |Δw|` for `w ∈ C²(E)`
  with `w ≤ 0` off `Ω` (the ramps `ε convexRamp(w/ε)` of `Ball/Necessity.lean`; `∫ ΔΦ = 0`).
* `exists_mul_bdist_le_neg`: `c δ ≤ −ρ` on `Ω` for the defining function `ρ`.
* `IsC2Domain.isCarlesonOn_of_bounded`: `δ dμ` is a Carleson measure (for `r ≤ 1`, `w = −χρ`
  with `χ` a cut-off of `B(ξ, 2r)`, for which `∫_Ω |Δw| ≤ C r^{n−1}`; for `r ≥ 1`, `w = −ρ`).
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-! ## Mollification of `C²` functions of compact support -/

/-- `Φ * η_h` is a test function on `Ω` if the closed `h`-neighbourhood of `supp Φ` is in `Ω`. -/
theorem isTestFunction_mollify {Φ : E → ℝ} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) {h : ℝ}
    (hh : 0 < h) (hsub : cthickening h (tsupport Φ) ⊆ Ω) : IsTestFunction Ω (mollify h Φ) := by
  have hsupp : tsupport (mollify h Φ) ⊆ cthickening h (tsupport Φ) := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_cthickening
    by_contra hx'
    refine hx (integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_))
    by_cases hy : y ∈ tsupport Φ
    · have : h ≤ ‖x - y‖ := by
        by_contra hlt
        exact hx' (mem_cthickening_of_dist_le x y h _ hy (by rw [dist_eq_norm]; linarith))
      simp [mollifier_eq_zero hh this]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  exact ⟨contDiff_mollify hΦ.locallyIntegrable hh,
    IsCompact.of_isClosed_subset hΦc.isCompact.cthickening (isClosed_tsupport _) hsupp,
    hsupp.trans hsub⟩

/-- `Δ(Φ * η_h) = (ΔΦ) * η_h` for `Φ ∈ C²_c(E)`. -/
theorem laplacian_mollify_of_contDiff_two {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hΦc : HasCompactSupport Φ) (h : ℝ) (x : E) :
    Δ (mollify h Φ) x = ∫ y, Δ Φ (x - y) * mollifier h y := by
  have e : mollify h Φ = fun x ↦ ∫ y, Φ (x - y) * mollifier h y := by
    funext x
    rw [mollify, ← integral_sub_left_eq_self _ volume x]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [sub_sub_cancel, mul_comm]
  rw [e]
  exact laplacian_integral_kernel_mul hΦ hΦc (contDiff_mollifier h).continuous.locallyIntegrable x

/-- `∫ |Δ(Φ * η_h)| ≤ ∫ |ΔΦ|` for `Φ ∈ C²_c(E)` (Tonelli). -/
theorem lintegral_enorm_laplacian_mollify_le {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hΦc : HasCompactSupport Φ) {h : ℝ} (hh : 0 < h) :
    ∫⁻ x, ‖Δ (mollify h Φ) x‖ₑ ≤ ∫⁻ x, ‖Δ Φ x‖ₑ := by
  have hΔ : Measurable (Δ Φ) :=
    (contDiff_laplacian (k := 0) (by simpa using hΦ)).continuous.measurable
  have hη : Measurable (mollifier (E := E) h) := (contDiff_mollifier h).continuous.measurable
  have hη1 : ∫⁻ y : E, ‖mollifier h y‖ₑ = 1 := by
    have hi : Integrable (mollifier (E := E) h) :=
      (contDiff_mollifier h).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_mollifier hh)
    have h1 := ofReal_integral_norm_eq_lintegral_eNorm hi
    rw [← h1]
    simp only [Real.norm_of_nonneg (mollifier_nonneg hh.le _), integral_mollifier hh,
      ENNReal.ofReal_one]
  calc ∫⁻ x, ‖Δ (mollify h Φ) x‖ₑ
      ≤ ∫⁻ x, ∫⁻ y, ‖Δ Φ (x - y)‖ₑ * ‖mollifier h y‖ₑ := by
        refine lintegral_mono fun x ↦ ?_
        rw [laplacian_mollify_of_contDiff_two hΦ hΦc]
        simpa only [eNorm_mul] using eNorm_integral_le_lintegral_eNorm (μ := volume)
          fun y ↦ Δ Φ (x - y) * mollifier h y
    _ = ∫⁻ y, ∫⁻ x, ‖Δ Φ (x - y)‖ₑ * ‖mollifier h y‖ₑ :=
        lintegral_lintegral_swap (((hΔ.comp (measurable_fst.sub measurable_snd)).eNorm.mul
          (hη.comp measurable_snd).eNorm).aemeasurable)
    _ = ∫⁻ y, (∫⁻ x, ‖Δ Φ x‖ₑ) * ‖mollifier h y‖ₑ := by
        refine lintegral_congr fun y ↦ ?_
        rw [lintegral_mul_const' _ _ eNorm_ne_top,
          lintegral_sub_right_eq_self (fun x ↦ ‖Δ Φ x‖ₑ) y]
    _ = _ := by rw [lintegral_const_mul _ hη.eNorm, hη1, mul_one]

/-! ## Test functions of class `C²` -/

variable {u : E → ℝ} {μ : Measure E}

/-- `∫ Φ dμ ≤ M ∫ |ΔΦ|` for `0 ≤ Φ ∈ C²` with compact support in `Ω`, when `Δu = μ` weakly on `Ω`
and `|u| ≤ M` a.e. on `Ω`. -/
theorem IsWeakLaplacian.lintegral_le_of_contDiff_two (hΩo : IsOpen Ω)
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) (hΔ : IsWeakLaplacian Ω u μ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ M) {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hΦc : HasCompactSupport Φ) (hΦΩ : tsupport Φ ⊆ Ω) (hΦ0 : ∀ x, 0 ≤ Φ x) :
    ∫⁻ x, ENNReal.ofReal (Φ x) ∂μ ≤ ENNReal.ofReal (M * ∫ x, |Δ Φ x|) := by
  obtain ⟨h₀, hh₀, hsub⟩ := hΦc.isCompact.exists_cthickening_subset_open hΩo hΦΩ
  set h : ℕ → ℝ := fun k ↦ h₀ * (1 / ((k : ℝ) + 1))
  have hh : ∀ k, 0 < h k := fun k ↦ by positivity
  have hle : ∀ k, h k ≤ h₀ := fun k ↦ mul_le_of_le_one_right hh₀.le (by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k])
  have hlim : Tendsto h atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hh⟩
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul h₀
    rwa [mul_zero] at h1
  have hT : ∀ k, IsTestFunction Ω (mollify (h k) Φ) := fun k ↦
    isTestFunction_mollify hΦ.continuous hΦc (hh k) ((cthickening_mono (hle k) _).trans hsub)
  have hT0 : ∀ k x, 0 ≤ mollify (h k) Φ x := fun k x ↦
    integral_nonneg fun y ↦ mul_nonneg (mollifier_nonneg (hh k).le _) (hΦ0 y)
  have hΔi : ∀ {Ψ : E → ℝ}, ContDiff ℝ 2 Ψ → HasCompactSupport Ψ → Integrable (Δ Ψ) :=
    fun hΨ hΨc ↦ (contDiff_laplacian (k := 0) (by simpa using hΨ)).continuous
      |>.integrable_of_hasCompactSupport (hasCompactSupport_laplacian hΨc)
  have hint : ∀ k, ∫ x, |Δ (mollify (h k) Φ) x| ≤ ∫ x, |Δ Φ x| := fun k ↦ by
    have h1 := ofReal_integral_norm_eq_lintegral_eNorm (hΔi (hT k).contDiff (hT k).2.1)
    have h2 := ofReal_integral_norm_eq_lintegral_eNorm (hΔi hΦ hΦc)
    have h3 := lintegral_enorm_laplacian_mollify_le hΦ hΦc (hh k)
    rw [← h1, ← h2] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦ norm_nonneg _)).1 h3
  have hbd : ∀ k, ∫⁻ x, ENNReal.ofReal (mollify (h k) Φ x) ∂μ ≤
      ENNReal.ofReal (M * ∫ x, |Δ Φ x|) := fun k ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hT k).integrable hμ)
      (Eventually.of_forall (hT0 k))]
    exact ENNReal.ofReal_le_ofReal ((hΔ.integral_le_mul_integral_abs_laplacian hM (hT k)).trans
      (mul_le_mul_of_nonneg_left (hint k) hM0))
  have hpt : ∀ x, Tendsto (fun k ↦ ENNReal.ofReal (mollify (h k) Φ x)) atTop
      (𝓝 (ENNReal.ofReal (Φ x))) := fun x ↦
    (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_mollify_of_continuousAt one_pos
      (hΦ.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x 1))
      hΦ.continuous.continuousAt).comp hlim)
  calc ∫⁻ x, ENNReal.ofReal (Φ x) ∂μ
      = ∫⁻ x, liminf (fun k ↦ ENNReal.ofReal (mollify (h k) Φ x)) atTop ∂μ :=
        lintegral_congr fun x ↦ (hpt x).liminf_eq.symm
    _ ≤ liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (mollify (h k) Φ x) ∂μ) atTop :=
        lintegral_liminf_le fun k ↦
          ENNReal.measurable_ofReal.comp ((hT k).contDiff (k := 0)).continuous.measurable
    _ ≤ _ := Filter.liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall hbd))

/-- **The basic inequality**: if `Δu = μ` weakly on the bounded open set `Ω`, `|u| ≤ M` a.e., and
`w ∈ C²(E)` is `≤ 0` off `Ω`, then `∫ w⁺ dμ ≤ 2M ∫_Ω |Δw|`. -/
theorem IsWeakLaplacian.lintegral_le_of_nonpos_compl (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞)
    (hΔ : IsWeakLaplacian Ω u μ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ M) {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    (hw0 : ∀ x ∉ Ω, w x ≤ 0) :
    ∫⁻ x, ENNReal.ofReal (w x) ∂μ ≤ ENNReal.ofReal (2 * M * ∫ x in Ω, |Δ w x|) := by
  have hΔw : Continuous fun x ↦ |Δ w x| :=
    (contDiff_laplacian (k := 0) (by simpa using hw)).continuous.abs
  have hgi : Integrable (Ω.indicator fun x ↦ |Δ w x|) :=
    ((hΔw.continuousOn.integrableOn_compact hΩb.isCompact_closure).mono_set
      subset_closure).integrable_indicator hΩo.measurableSet
  set ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k ↦ by positivity
  set Φ : ℕ → E → ℝ := fun k x ↦ ε k * convexRamp (w x / ε k)
  have hΦ : ∀ k, ContDiff ℝ 2 (Φ k) := fun k ↦ (contDiff_scaledRamp (ε := ε k) 2).comp hw
  have hΦ0 : ∀ k x, 0 ≤ Φ k x := fun k x ↦ mul_nonneg (hε k).le (convexRamp_nonneg _)
  have hsupp : ∀ k, tsupport (Φ k) ⊆ {x | ε k ≤ w x} := fun k ↦ by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_le continuous_const hw.continuous)
    by_contra hlt
    refine hx ?_
    simp only [Φ]
    rw [convexRamp_of_le_one ((div_le_one (hε k)).2 (not_le.1 hlt).le), mul_zero]
  have hsub : ∀ k, tsupport (Φ k) ⊆ Ω := fun k x hx ↦ by
    by_contra h
    exact absurd ((hε k).trans_le (hsupp k hx)) (not_lt.2 (hw0 x h))
  have hcs : ∀ k, HasCompactSupport (Φ k) := fun k ↦
    IsCompact.of_isClosed_subset hΩb.isCompact_closure (isClosed_tsupport _)
      ((hsub k).trans subset_closure)
  have hlow : ∀ k x, -(Ω.indicator (fun x ↦ |Δ w x|) x) ≤ Δ (Φ k) x := fun k x ↦ by
    have e : Δ (Φ k) x = _ :=
      laplacian_real_comp (φ := fun s ↦ ε k * convexRamp (s / ε k)) (w := w) (x := x)
        (contDiff_scaledRamp 2).contDiffAt hw.contDiffAt
    have h2 : 0 ≤ deriv (deriv fun s : ℝ ↦ ε k * convexRamp (s / ε k)) (w x) *
        ‖gradient w x‖ ^ 2 :=
      mul_nonneg (deriv_deriv_scaledRamp_nonneg (hε k) _) (sq_nonneg _)
    rw [e]
    refine le_trans ?_ (le_add_of_nonneg_left h2)
    rw [deriv_scaledRamp (hε k)]
    beta_reduce
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      have h3 := Real.smoothTransition.nonneg (w x / ε k - 1)
      have h4 := Real.smoothTransition.le_one (w x / ε k - 1)
      have h5 := neg_abs_le (Δ w x)
      have h6 := abs_nonneg (Δ w x)
      nlinarith
    · have : w x / ε k - 1 ≤ 0 := by
        have := div_nonpos_of_nonpos_of_nonneg (hw0 x hx) (hε k).le
        linarith
      rw [indicator_of_notMem hx, Real.smoothTransition.zero_of_nonpos this]
      simp
  have hbd : ∀ k, ∫⁻ x, ENNReal.ofReal (Φ k x) ∂μ ≤
      ENNReal.ofReal (2 * M * ∫ x in Ω, |Δ w x|) := fun k ↦ by
    refine (hΔ.lintegral_le_of_contDiff_two hΩo hμ hM0 hM (hΦ k) (hcs k) (hsub k) (hΦ0 k)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 := integral_abs_le_two_mul_of_integral_eq_zero
      ((contDiff_laplacian (k := 0) (by simpa using hΦ k)).continuous
        |>.integrable_of_hasCompactSupport (hasCompactSupport_laplacian (hcs k)))
      hgi (integral_laplacian_eq_zero (hΦ k) (hcs k))
      (indicator_nonneg fun x _ ↦ abs_nonneg _) (hlow k)
    rw [integral_indicator hΩo.measurableSet] at h1
    calc M * ∫ x, |Δ (Φ k) x| ≤ M * (2 * ∫ x in Ω, |Δ w x|) := mul_le_mul_of_nonneg_left h1 hM0
      _ = _ := by ring
  have hpt : ∀ x, ENNReal.ofReal (w x) ≤ liminf (fun k ↦ ENNReal.ofReal (Φ k x)) atTop := by
    intro x
    have hlim : Tendsto (fun k ↦ ENNReal.ofReal (w x - 2 * ε k)) atTop
        (𝓝 (ENNReal.ofReal (w x))) := by
      have h1 : Tendsto (fun k ↦ w x - 2 * ε k) atTop (𝓝 (w x - 2 * 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2)
      rw [mul_zero, sub_zero] at h1
      exact (ENNReal.continuous_ofReal.tendsto _).comp h1
    rw [← hlim.liminf_eq]
    refine Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ ENNReal.ofReal_le_ofReal ?_)
    calc w x - 2 * ε k = ε k * (w x / ε k - 2) := by have := (hε k).ne'; field_simp
      _ ≤ Φ k x := mul_le_mul_of_nonneg_left (sub_two_le_convexRamp _) (hε k).le
  calc ∫⁻ x, ENNReal.ofReal (w x) ∂μ
      ≤ ∫⁻ x, liminf (fun k ↦ ENNReal.ofReal (Φ k x)) atTop ∂μ := lintegral_mono hpt
    _ ≤ liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (Φ k x) ∂μ) atTop := lintegral_liminf_le fun k ↦
        ENNReal.measurable_ofReal.comp (hΦ k).continuous.measurable
    _ ≤ _ := Filter.liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall hbd))

/-! ## The defining function and the distance to the boundary -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- `c δ ≤ −ρ` on the bounded set `Ω = {ρ < 0}`, `ρ ∈ C²`, `∇ρ ≠ 0` on `{ρ = 0}`: near the
boundary, where `‖∇ρ‖ ≥ m > 0`, `ρ ≥ 0` after a step of length `2|ρ(y)|/m` in the direction of
`∇ρ(y)`. -/
theorem exists_mul_bdist_le_neg {ρ : E → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hΩb : Bornology.IsBounded {x | ρ x < 0}) (hgrad : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ y, ρ y < 0 → c * bdist {x | ρ x < 0} y ≤ -ρ y := by
  set Ω : Set E := {x | ρ x < 0}
  have hK : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hΩ' : Ω ⊆ {y | ρ y ≤ 0} := fun x (hx : ρ x < 0) ↦ show ρ x ≤ 0 from hx.le
  have hρK : ∀ y ∈ closure Ω, ρ y ≤ 0 := fun y hy ↦
    closure_minimal hΩ' (isClosed_le hρ.continuous continuous_const) hy
  -- a lower bound of the gradient where `ρ` is small
  obtain ⟨m₀, hm₀, hm⟩ := hK.exists_forall_le' (f := fun y ↦ -ρ y + ‖fderiv ℝ ρ y‖) (a := 0)
    (hρ.continuous.neg.add (hρ.continuous_fderiv (by norm_num)).norm).continuousOn fun y hy ↦ by
      rcases (hρK y hy).lt_or_eq with h | h
      · linarith [norm_nonneg (fderiv ℝ ρ y)]
      · have := norm_pos_iff.2 (hgrad y h)
        linarith
  obtain ⟨N, hN0, hN⟩ := exists_taylor_bound hρ hK
  set m := m₀ / 2
  have hm0 : 0 < m := half_pos hm₀
  set s := min (m / 2) (m ^ 2 / (4 * (N + 1)))
  have : 0 < s := by positivity
  set D := diam Ω + 1
  have hD : 0 < D := by have := diam_nonneg (s := Ω); positivity
  refine ⟨min (m / 2) (s / D), by positivity, fun y hy ↦ ?_⟩
  have hδ := bdist_nonneg Ω y
  set τ := -ρ y
  have hτ0 : 0 < τ := neg_pos.2 hy
  rcases le_or_gt τ s with hτs | hτs
  · -- a step in the direction of the gradient
    have hτm : τ ≤ m / 2 := hτs.trans (min_le_left _ _)
    have hτN : τ * (4 * (N + 1)) ≤ m ^ 2 :=
      (le_div_iff₀ (by positivity)).1 (hτs.trans (min_le_right _ _))
    set g := gradient ρ y with hg
    have hgn : ‖g‖ = ‖fderiv ℝ ρ y‖ := LinearIsometryEquiv.norm_map _ _
    have hgm : m ≤ ‖g‖ := by
      have := hm y (subset_closure hy)
      rw [hgn]
      simp only [m] at hτm ⊢
      linarith
    have hg0 : 0 < ‖g‖ := hm0.trans_le hgm
    set h := 2 * τ / m
    have hh0 : 0 ≤ h := by positivity
    have hh1 : h ≤ 1 := by rw [div_le_one hm0]; linarith
    set v : E := (h / ‖g‖) • g
    have hv : ‖v‖ = h := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hg0.ne']
    have hDv : fderiv ℝ ρ y v = h * ‖g‖ := by
      have h1 : fderiv ℝ ρ y g = ‖g‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hg, inner_gradient_left]
      rw [map_smul, h1, smul_eq_mul]
      field_simp
    have hyv : dist (y + v) y = h := by rw [dist_self_add_left, hv]
    have hT := (abs_le.1 (hN y (subset_closure hy) (y + v) (by rw [hyv]; exact hh1))).1
    rw [add_sub_cancel_left, hDv, hv] at hT
    have hpos : 0 ≤ ρ (y + v) := by
      have h1 : h * m ≤ h * ‖g‖ := mul_le_mul_of_nonneg_left hgm hh0
      have h2 : h * m = 2 * τ := div_mul_cancel₀ _ hm0.ne'
      have h3 : N * h ^ 2 ≤ τ := by
        rw [show N * h ^ 2 = τ * (4 * N * τ) / m ^ 2 by simp only [h]; field_simp; ring,
          div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hτ0.le
      linarith
    have hb : bdist Ω y ≤ h := by
      rw [← hyv, dist_comm]
      exact bdist_le_dist_of_notMem (fun h' ↦ absurd (show ρ (y + v) < 0 from h') hpos.not_gt) y
    calc min (m / 2) (s / D) * bdist Ω y ≤ m / 2 * h :=
          mul_le_mul (min_le_left _ _) hb hδ (by positivity)
      _ = τ := by simp only [h]; field_simp
  · have hb : bdist Ω y ≤ D := (bdist_le_diam hΩb y).trans (by linarith)
    calc min (m / 2) (s / D) * bdist Ω y ≤ s / D * D :=
          mul_le_mul (min_le_right _ _) hb hδ (by positivity)
      _ = s := div_mul_cancel₀ _ hD.ne'
      _ ≤ τ := hτs.le

/-! ## The Carleson condition -/

/-- `∫_Ω |Δ(χg)| ≤ C r^{n−1}` for the cut-off `χ` of the ball `B(ξ, 2r)`, `r ≤ 1`, if
`|g| ≤ 2Lr`, `‖∇g‖ ≤ L` and `|Δg| ≤ L` on `Ω ∩ B̄(ξ, 2r)`. -/
theorem exists_setIntegral_abs_laplacian_cut_le (hΩo : IsOpen Ω)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : E → ℝ, ContDiff ℝ 2 g → ∀ (ξ : E) (r : ℝ), 0 < r → r ≤ 1 →
      (∀ y ∈ Ω, dist y ξ ≤ 2 * r → |g y| ≤ 2 * L * r ∧ ‖gradient g y‖ ≤ L ∧ |Δ g y| ≤ L) →
      ∫ y in Ω, |Δ (fun y ↦ unitCut ((2 * r)⁻¹ • (y - ξ)) * g y) y| ≤
        C * r ^ ((finrank ℝ E : ℝ) - 1) := by
  obtain ⟨C₀, hC₀⟩ := exists_unitCut_bound (E := E)
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0).1
  set V := volume.real (ball (0 : E) 1)
  refine ⟨(L + 2 * C₀ * L) * (2 ^ finrank ℝ E * V), by positivity, ?_⟩
  intro g hg ξ r hr hr1 hgb
  have h2r : 0 < 2 * r := by positivity
  set χ : E → ℝ := fun y ↦ unitCut ((2 * r)⁻¹ • (y - ξ))
  have hχ : ContDiff ℝ 2 χ := (contDiff_unitCut.of_le (by simp)).comp (by fun_prop)
  set c := (L + 2 * C₀ * L) / r
  have hc : 0 ≤ c := by positivity
  have hpt : ∀ y ∈ Ω, |Δ (fun y ↦ χ y * g y) y| ≤
      (closedBall ξ (2 * r)).indicator (fun _ ↦ c) y := by
    intro y hy
    have hgr : gradient χ y = (2 * r)⁻¹ • gradient unitCut ((2 * r)⁻¹ • (y - ξ)) :=
      gradient_unitCut_comp _ _ _
    have hla : Δ χ y = (2 * r)⁻¹ ^ 2 * Δ (unitCut (E := E)) ((2 * r)⁻¹ • (y - ξ)) :=
      laplacian_unitCut_comp _ _ _
    rw [laplacian_mul hχ.contDiffAt hg.contDiffAt]
    by_cases hyb : y ∈ closedBall ξ (2 * r)
    · rw [indicator_of_mem hyb]
      obtain ⟨h1, h2, h3⟩ := hgb y hy (mem_closedBall.1 hyb)
      have hχ1 : |χ y| ≤ 1 := by
        have := unitCut_mem_Icc ((2 * r)⁻¹ • (y - ξ))
        rw [abs_of_nonneg this.1]
        exact this.2
      have hgr' : ‖gradient χ y‖ ≤ (2 * r)⁻¹ * C₀ := by
        rw [hgr, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hC₀ _).1 (by positivity)
      have hla' : |Δ χ y| ≤ (2 * r)⁻¹ ^ 2 * C₀ := by
        rw [hla, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hC₀ _).2 (by positivity)
      have hin : |inner ℝ (gradient χ y) (gradient g y)| ≤ (2 * r)⁻¹ * C₀ * L :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hgr' h2 (norm_nonneg _) (by positivity))
      calc |χ y * Δ g y + 2 * inner ℝ (gradient χ y) (gradient g y) + g y * Δ χ y|
          ≤ |χ y| * |Δ g y| + 2 * |inner ℝ (gradient χ y) (gradient g y)| + |g y| * |Δ χ y| := by
            refine (abs_add_three _ _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_mul, abs_two]
        _ ≤ 1 * L + 2 * ((2 * r)⁻¹ * C₀ * L) + 2 * L * r * ((2 * r)⁻¹ ^ 2 * C₀) := by gcongr
        _ = L + 3 / 2 * C₀ * L / r := by field_simp; ring
        _ ≤ L / r + 2 * C₀ * L / r := by
            gcongr
            · exact (le_div_iff₀ hr).2 (mul_le_of_le_one_right hL hr1)
            · norm_num
        _ = c := by simp only [c]; ring
    · have h1 : 1 < ‖(2 * r)⁻¹ • (y - ξ)‖ := by
        rw [mem_closedBall, not_le, dist_eq_norm] at hyb
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, one_lt_div h2r]
        exact hyb
      have h2 : χ y = 0 := unitCut_eq_zero h1.le
      rw [indicator_of_notMem hyb, hgr, hla, gradient_unitCut_eq_zero (Or.inr h1),
        laplacian_unitCut_eq_zero (Or.inr h1), h2]
      simp
  have hi : Integrable ((closedBall ξ (2 * r)).indicator fun _ : E ↦ c) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hr' : c * (2 * r) ^ finrank ℝ E =
      (L + 2 * C₀ * L) * 2 ^ finrank ℝ E * r ^ ((finrank ℝ E : ℝ) - 1) := by
    rw [Real.rpow_sub_one hr.ne', Real.rpow_natCast, mul_pow]
    simp only [c]
    ring
  calc ∫ y in Ω, |Δ (fun y ↦ χ y * g y) y|
      ≤ ∫ y in Ω, (closedBall ξ (2 * r)).indicator (fun _ ↦ c) y :=
        integral_mono_of_nonneg (Eventually.of_forall fun y ↦ abs_nonneg _) hi.integrableOn
          (ae_restrict_of_forall_mem hΩo.measurableSet hpt)
    _ ≤ ∫ y, (closedBall ξ (2 * r)).indicator (fun _ ↦ c) y :=
        setIntegral_le_integral hi (Eventually.of_forall
          (indicator_nonneg fun _ _ ↦ hc))
    _ = (2 * r) ^ finrank ℝ E * V * c := by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
          Measure.addHaar_real_closedBall _ _ h2r.le]
    _ = _ := by rw [mul_right_comm, mul_comm _ c, hr']; ring

/-- **Necessity of the Carleson condition** for a bounded `C²` domain: if `Δu = μ` weakly on `Ω`
with `|u| ≤ M` a.e., then `δ dμ` is a Carleson measure on `Ω`. -/
theorem IsC2Domain.isCarlesonOn_of_bounded [Nontrivial E] (hΩ : IsC2Domain Ω)
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) (hΔ : IsWeakLaplacian Ω u μ) {M : ℝ}
    (hM : ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ M) :
    IsCarlesonOn Ω (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)) := by
  have hΩo := hΩ.isOpen
  have hΩb := hΩ.isBounded
  obtain ⟨-, ρ, hρ, hΩρ, hgrad⟩ := hΩ
  obtain ⟨c, hc, hcρ⟩ := exists_mul_bdist_le_neg hρ (hΩρ ▸ hΩb) hgrad
  rw [← hΩρ] at hcρ
  -- `g = −ρ`
  set g : E → ℝ := fun x ↦ -ρ x
  have hg : ContDiff ℝ 2 g := hρ.neg
  have hg0 : ∀ x ∉ Ω, g x ≤ 0 := fun x hx ↦ by
    rw [hΩρ] at hx
    exact neg_nonpos.2 (not_lt.1 hx)
  have hcg : ∀ y ∈ Ω, c * bdist Ω y ≤ g y := fun y hy ↦ hcρ y (by rwa [hΩρ] at hy)
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hM' : ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ max M 0 :=
    hM.mono fun x hx ↦ hx.trans (le_max_left _ _)
  -- bounds of `g` on a ball that contains `Ω`
  obtain ⟨R₀, hR₀⟩ := hΩb.subset_closedBall (0 : E)
  have hB : IsCompact (closedBall (0 : E) R₀) := isCompact_closedBall _ _
  obtain ⟨L₁, hL₁⟩ := hB.exists_bound_of_continuousOn
    (hg.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨L₂, hL₂⟩ := hB.exists_bound_of_continuousOn
    (contDiff_laplacian (k := 0) (by simpa using hg)).continuous.continuousOn
  set L := max (max L₁ L₂) 0
  have hL0 : 0 ≤ L := le_max_right _ _
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hL2 : L₂ ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hfr : ∀ ξ ∈ frontier Ω, ξ ∈ closedBall (0 : E) R₀ ∧ g ξ = 0 := fun ξ hξ ↦ by
    refine ⟨closure_minimal hR₀ isClosed_closedBall (frontier_subset_closure hξ), le_antisymm
      (hg0 ξ (hΩo.frontier_eq ▸ hξ).2) ?_⟩
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_le continuous_const hg.continuous)
      (frontier_subset_closure hξ)
    exact (mul_nonneg hc.le (bdist_nonneg Ω x)).trans (hcg x hx)
  -- the Carleson bound from a function `w`
  have key : ∀ (S : Set E) (w : E → ℝ), MeasurableSet S → ContDiff ℝ 2 w → (∀ x ∉ Ω, w x ≤ 0) →
      (∀ y ∈ S, c * bdist Ω y ≤ w y) →
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)) S ≤
        ENNReal.ofReal (c⁻¹ * (2 * max M 0 * ∫ x in Ω, |Δ w x|)) := by
    intro S w hS hw hw0 hSw
    rw [withDensity_apply _ hS, ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
    calc ∫⁻ y in S, ENNReal.ofReal (bdist Ω y) ∂μ
        ≤ ∫⁻ y in S, ENNReal.ofReal c⁻¹ * ENNReal.ofReal (w y) ∂μ := by
          refine setLIntegral_mono' hS fun y hy ↦ ?_
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
          exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hc).2 (hSw y hy))
      _ = ENNReal.ofReal c⁻¹ * ∫⁻ y in S, ENNReal.ofReal (w y) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul' le_rfl ((setLIntegral_le_lintegral _ _).trans
          (hΔ.lintegral_le_of_nonpos_compl hΩo hΩb hμ hM0 hM' hw hw0))
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_setIntegral_abs_laplacian_cut_le hΩo hL0
  set I := ∫ x in Ω, |Δ g x|
  have : 0 ≤ I := integral_nonneg fun x ↦ abs_nonneg _
  have hn1 : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast Module.finrank_pos
  refine ⟨c⁻¹ * (2 * max M 0 * max C₁ I), fun ξ hξ r hr ↦ ?_⟩
  obtain ⟨hξB, hξ0⟩ := hfr ξ hξ
  have hS : MeasurableSet (ball ξ r ∩ Ω) := measurableSet_ball.inter hΩo.measurableSet
  rcases le_total r 1 with hr1 | hr1
  · refine (key _ (fun y ↦ unitCut ((2 * r)⁻¹ • (y - ξ)) * g y) hS
      (((contDiff_unitCut.of_le (by simp)).comp (by fun_prop)).mul hg)
      (fun x hx ↦ mul_nonpos_of_nonneg_of_nonpos (unitCut_mem_Icc _).1 (hg0 x hx))
      fun y hy ↦ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · have h1 : ‖(2 * r)⁻¹ • (y - ξ)‖ ≤ 1 / 2 := by
        have := mem_ball.1 hy.1
        rw [dist_eq_norm] at this
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
          div_le_iff₀ (by positivity)]
        linarith
      rw [unitCut_eq_one h1, one_mul]
      exact hcg y hy.2
    · have hb := hC₁ g hg ξ r hr hr1 fun y hy hyξ ↦ by
        have hyB := hR₀ hy
        refine ⟨?_, ?_, (hL₂ y hyB).trans hL2⟩
        · have h1 := (convex_closedBall (0 : E) R₀).norm_image_sub_le_of_norm_fderiv_le
            (𝕜 := ℝ) (f := g) (fun x _ ↦ (hg.differentiable (by norm_num)) x)
            (fun x hx ↦ (hL₁ x hx).trans hL1) hξB hyB
          rw [hξ0, sub_zero, Real.norm_eq_abs, ← dist_eq_norm] at h1
          exact h1.trans (by nlinarith)
        · have h1 : ‖gradient g y‖ = ‖fderiv ℝ g y‖ := LinearIsometryEquiv.norm_map _ _
          rw [h1]
          exact (hL₁ y hyB).trans hL1
      have := Real.rpow_nonneg hr.le ((finrank ℝ E : ℝ) - 1)
      calc _ ≤ c⁻¹ * (2 * max M 0 * (C₁ * r ^ ((finrank ℝ E : ℝ) - 1))) := by gcongr
        _ ≤ c⁻¹ * (2 * max M 0 * (max C₁ I * r ^ ((finrank ℝ E : ℝ) - 1))) := by
            gcongr
            exact le_max_left _ _
        _ = _ := by ring
  · refine (key _ g hS hg hg0 fun y hy ↦ hcg y hy.2).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 1 ≤ r ^ ((finrank ℝ E : ℝ) - 1) := Real.one_le_rpow hr1 (by linarith)
    have h2 : I ≤ max C₁ I := le_max_right _ _
    calc c⁻¹ * (2 * max M 0 * I) ≤ c⁻¹ * (2 * max M 0 * max C₁ I) := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h1

end BrOC
