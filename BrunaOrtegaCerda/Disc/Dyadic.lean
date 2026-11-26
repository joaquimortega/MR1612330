/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Theorem42
import OrtegaCerdaMultipliers.Foundations.Polar

/-!
# The dyadic form of `μ*_λ ∈ L^p(𝔻)` (M14, §4.4, p. 585)

See `blueprint/M14_Theorem44.md`, §§1–5.  For `0 < λ < 1`, `1 ≤ p` and `μ` locally finite on `𝔻`,
`∫_𝔻 (μ*_λ)^p < ∞` iff `∑_k 2^{−2k} ∑_{j=1}^{2^k} μ(T_{kj})^p < ∞` (`BrOC.dyadic_iff`).

The proof is direct, for each fixed `λ` (the paper's "using the independence in `λ`" is not
needed):
* the dyadic regions `T_{kj}` partition `𝔻 ∖ {0}`; in polar coordinates
  (`OC.lintegral_ball_eq_lintegral_circle`, whose angular range `(0, 2π]` is the range of
  `arg02pi`) `|T_{kj}| = π 2^{−k}((1 − 2^{−k−1})² − (1 − 2^{−k})²) ≥ (π/4) 2^{−2k}`, and
  `diam T_{kj} ≤ 7 · 2^{−k}` (chord ≤ arc);
* packing: at most `3364/(1 − λ)²` regions meet a disc `D(z, λ(1 − |z|))`;
* `(⇐)`: `μ*_λ(z)^p ≤ M^{p−1} ∑ μ(T_{kj})^p 1_{U_{kj}}(z)` with `|U_{kj}| ≲ 2^{−2k}`;
* `(⇒)`: Tonelli gives `μ(T_{kj}) ≲ 2^{2k} ∫_{U_{kj}} μ*_λ`, then Hölder and the bounded overlap
  of the neighbourhoods `U_{kj}`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology

noncomputable section

namespace BrOC

namespace Disc

/-! ## §1 The argument in `(0, 2π]` and polar coordinates -/

/-- `arg02pi z ∈ (0, 2π]`. -/
theorem arg02pi_mem_Ioc (z : ℂ) : arg02pi z ∈ Ioc 0 (2 * Real.pi) := by
  sorry

/-- `z = |z| e^{i arg02pi z}`. -/
theorem norm_mul_exp_arg02pi_mul_I (z : ℂ) : (‖z‖ : ℂ) * exp (arg02pi z * I) = z := by
  sorry

/-- On the circle of radius `s > 0`, `arg02pi (s e^{iθ}) = θ` for `θ ∈ (0, 2π]`. -/
theorem arg02pi_circleMap {s θ : ℝ} (hs : 0 < s) (hθ : θ ∈ Ioc 0 (2 * Real.pi)) :
    arg02pi (circleMap 0 s θ) = θ := by
  sorry

theorem measurable_arg02pi : Measurable arg02pi := by
  sorry

theorem measurableSet_dyadicRegion (k j : ℕ) : MeasurableSet (dyadicRegion k j) := by
  sorry

theorem measurableSet_dyadicAnnulus (k : ℕ) : MeasurableSet (dyadicAnnulus k) := by
  sorry

/-! ## §2 The partition of `𝔻 ∖ {0}` -/

theorem dyadicRegion_subset_dyadicAnnulus (k j : ℕ) : dyadicRegion k j ⊆ dyadicAnnulus k := by
  sorry

theorem dyadicAnnulus_subset_disc (k : ℕ) : dyadicAnnulus k ⊆ disc := by
  sorry

/-- On the annulus of index `k`, `2^{−k−1} ≤ 1 − |z| < 2^{−k}`. -/
theorem one_sub_norm_mem_of_mem_dyadicAnnulus {k : ℕ} {z : ℂ} (hz : z ∈ dyadicAnnulus k) :
    (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - ‖z‖ ∧ 1 - ‖z‖ < (2 : ℝ)⁻¹ ^ k := by
  sorry

/-- The origin lies in no dyadic annulus (hence in no dyadic region). -/
theorem zero_notMem_dyadicAnnulus (k : ℕ) : (0 : ℂ) ∉ dyadicAnnulus k := by
  sorry

/-- Every `z ∈ 𝔻 ∖ {0}` lies in some dyadic annulus. -/
theorem exists_mem_dyadicAnnulus {z : ℂ} (hz : z ∈ disc) (hz0 : z ≠ 0) :
    ∃ k, z ∈ dyadicAnnulus k := by
  sorry

/-- `T_{kj} = ∅` unless `1 ≤ j ≤ 2^k`. -/
theorem dyadicRegion_eq_empty {k j : ℕ} (hj : j ∉ Finset.Icc 1 (2 ^ k)) :
    dyadicRegion k j = ∅ := by
  sorry

/-- The annulus of index `k` is the union of the `2^k` regions `T_{kj}`. -/
theorem dyadicAnnulus_eq_biUnion (k : ℕ) :
    dyadicAnnulus k = ⋃ j ∈ Finset.Icc 1 (2 ^ k), dyadicRegion k j := by
  sorry

theorem disjoint_dyadicAnnulus {k k' : ℕ} (h : k ≠ k') :
    Disjoint (dyadicAnnulus k) (dyadicAnnulus k') := by
  sorry

theorem disjoint_dyadicRegion {k j k' j' : ℕ} (h : (k, j) ≠ (k', j')) :
    Disjoint (dyadicRegion k j) (dyadicRegion k' j') := by
  sorry

/-! ## §3 Size of the regions and their neighbourhoods -/

/-- `diam T_{kj} ≤ 7 · 2^{−k}` (chord ≤ arc). -/
theorem norm_sub_le_of_mem_dyadicRegion {k j : ℕ} {w w' : ℂ} (hw : w ∈ dyadicRegion k j)
    (hw' : w' ∈ dyadicRegion k j) : ‖w - w'‖ ≤ 7 * (2 : ℝ)⁻¹ ^ k := by
  sorry

/-- On the circle of radius `s > 0`, membership in `T_{kj}` is a product condition on `(s, θ)`. -/
theorem circleMap_mem_dyadicRegion_iff {s θ : ℝ} (hs : 0 < s) (hθ : θ ∈ Ioc 0 (2 * Real.pi))
    (k j : ℕ) :
    circleMap 0 s θ ∈ dyadicRegion k j ↔
      s ∈ Ioc (1 - (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ (k + 1)) ∧
        θ ∈ Ioc (((j : ℝ) - 1) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi)
          ((j : ℝ) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi) := by
  sorry

/-- The area of a dyadic region (polar coordinates). -/
theorem volume_dyadicRegion {k j : ℕ} (hj : j ∈ Finset.Icc 1 (2 ^ k)) :
    volume (dyadicRegion k j) = ENNReal.ofReal (Real.pi * (2 : ℝ)⁻¹ ^ k *
      ((1 - (2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 - (1 - (2 : ℝ)⁻¹ ^ k) ^ 2)) := by
  sorry

/-- `|T_{kj}| ≥ (π/4) 2^{−2k}`. -/
theorem volume_dyadicRegion_ge {k j : ℕ} (hj : j ∈ Finset.Icc 1 (2 ^ k)) :
    ENNReal.ofReal (Real.pi / 4 * (2 : ℝ)⁻¹ ^ (2 * k)) ≤ volume (dyadicRegion k j) := by
  sorry

/-- The `c 2^{−k}`-neighbourhood `⋃_{w ∈ T_{kj}} D(w, c 2^{−k})` of a dyadic region. -/
def dyadicNbhd (c : ℝ) (k j : ℕ) : Set ℂ :=
  ⋃ w ∈ dyadicRegion k j, ball w (c * (2 : ℝ)⁻¹ ^ k)

theorem isOpen_dyadicNbhd (c : ℝ) (k j : ℕ) : IsOpen (dyadicNbhd c k j) := by
  sorry

/-- `|U| ≤ π (7 + c)² 2^{−2k}` for the `c 2^{−k}`-neighbourhood `U` of `T_{kj}`. -/
theorem volume_dyadicNbhd_le (c : ℝ) (k j : ℕ) :
    volume (dyadicNbhd c k j) ≤ ENNReal.ofReal (Real.pi * (7 + c) ^ 2 * (2 : ℝ)⁻¹ ^ (2 * k)) := by
  sorry

/-- For `c < 1/2` the neighbourhood stays inside `𝔻`. -/
theorem dyadicNbhd_subset_disc {c : ℝ} (hc : c < 1 / 2) (k j : ℕ) : dyadicNbhd c k j ⊆ disc := by
  sorry

/-- `D(w, c(1 − |w|)) ⊆ U` for `w ∈ T_{kj}`. -/
theorem ball_subset_dyadicNbhd (c : ℝ) {k j : ℕ} {w : ℂ} (hw : w ∈ dyadicRegion k j) :
    ball w (c * (1 - ‖w‖)) ⊆ dyadicNbhd c k j := by
  sorry

/-- A point of the `c 2^{−k}`-neighbourhood of `T_{kj}`, `c ≤ 1`, has `(1 − |z|)/2 < 2^{−k}`. -/
theorem half_one_sub_norm_lt_of_mem_dyadicNbhd {c : ℝ} (hc : c ≤ 1) {k j : ℕ} {z : ℂ}
    (hz : z ∈ dyadicNbhd c k j) : (1 - ‖z‖) / 2 < (2 : ℝ)⁻¹ ^ k := by
  sorry

/-- If `T_{kj}` meets `D(z, λ(1 − |z|))`, then `z` lies in the `(1 − λ)⁻¹ 2^{−k}`-neighbourhood
of `T_{kj}`. -/
theorem mem_dyadicNbhd_of_nonempty {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {k j : ℕ} {z : ℂ}
    (h : (dyadicRegion k j ∩ ball z (lam * (1 - ‖z‖))).Nonempty) :
    z ∈ dyadicNbhd (1 - lam)⁻¹ k j := by
  sorry

/-- If `z` lies in the `λ/(2(1 + λ)) 2^{−k}`-neighbourhood of `T_{kj}`, then `T_{kj}` meets
`D(z, λ(1 − |z|))`. -/
theorem nonempty_of_mem_dyadicNbhd {lam : ℝ} (hlam : 0 < lam) {k j : ℕ} {z : ℂ}
    (hz : z ∈ dyadicNbhd (lam / (2 * (1 + lam))) k j) :
    (dyadicRegion k j ∩ ball z (lam * (1 - ‖z‖))).Nonempty := by
  sorry

/-! ## §4 Bounded overlap -/

/-- **Packing.** At most `3364/(1 − λ)²` dyadic regions meet a disc `D(z, λ(1 − |z|))`. -/
theorem card_le_of_nonempty_inter_ball {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (s : Finset (ℕ × ℕ))
    (hs : ∀ kj ∈ s, (dyadicRegion kj.1 kj.2 ∩ ball z (lam * (1 - ‖z‖))).Nonempty) :
    (s.card : ℝ) ≤ 3364 / (1 - lam) ^ 2 := by
  sorry

/-- **Bounded overlap** of the neighbourhoods `U_{kj} = dyadicNbhd (λ/(2(1 + λ))) k j`. -/
theorem tsum_indicator_dyadicNbhd_le {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (z : ℂ) :
    ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (2 ^ k),
        (dyadicNbhd (lam / (2 * (1 + lam))) k j).indicator (1 : ℂ → ℝ≥0∞) z ≤
      ENNReal.ofReal (3364 / (1 - lam) ^ 2) := by
  sorry

/-! ## §5 The two inequalities -/

/-- **Finite covering.** For `1/2 ≤ |z| < 1`, the disc `D(z, λ(1 − |z|))` is covered by the
finitely many dyadic regions that meet it. -/
theorem exists_finset_dyadicRegion_cover {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ disc) (hz2 : 1 / 2 ≤ ‖z‖) :
    ∃ S : Finset (ℕ × ℕ), (∀ kj ∈ S, kj.2 ∈ Finset.Icc 1 (2 ^ kj.1) ∧
        (dyadicRegion kj.1 kj.2 ∩ ball z (lam * (1 - ‖z‖))).Nonempty) ∧
      ball z (lam * (1 - ‖z‖)) ⊆ ⋃ kj ∈ S, dyadicRegion kj.1 kj.2 := by
  sorry

/-- **`(⇐)`, pointwise.** For `1/2 ≤ |z| < 1`,
`μ*_λ(z)^p ≤ M^{p−1} ∑_{k,j} μ(T_{kj})^p 1_{U'_{kj}}(z)`, `M = 3364/(1 − λ)²`,
`U'_{kj} = dyadicNbhd ((1 − λ)⁻¹) k j`. -/
theorem localMaximal_rpow_le_tsum {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ} (hp : 1 ≤ p)
    (μ : Measure ℂ) {z : ℂ} (hz : z ∈ disc) (hz2 : 1 / 2 ≤ ‖z‖) :
    localMaximal disc lam μ z ^ p ≤ ENNReal.ofReal ((3364 / (1 - lam) ^ 2) ^ (p - 1)) *
      ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (2 ^ k),
        μ (dyadicRegion k j) ^ p * (dyadicNbhd (1 - lam)⁻¹ k j).indicator (1 : ℂ → ℝ≥0∞) z := by
  sorry

/-- **`(⇐)`, the compact part.** `∫_{|z| < 1/2} (μ*_λ)^p < ∞` for `μ` locally finite on `𝔻`. -/
theorem lintegral_localMaximal_rpow_ball_half_lt_top {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {p : ℝ} (hp : 0 ≤ p) {μ : Measure ℂ} (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∫⁻ z in ball (0 : ℂ) (1 / 2), localMaximal disc lam μ z ^ p < ∞ := by
  sorry

/-- **`(⇐)`, the boundary part.**
`∫_{1/2 ≤ |z| < 1} (μ*_λ)^p ≤ C ∑_k 2^{−2k} ∑_j μ(T_{kj})^p`. -/
theorem lintegral_localMaximal_rpow_le_dyadic {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ}
    (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ,
      ∫⁻ z in disc \ ball (0 : ℂ) (1 / 2), localMaximal disc lam μ z ^ p ≤
        ENNReal.ofReal C * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
          ∑ j ∈ Finset.Icc 1 (2 ^ k), μ (dyadicRegion k j) ^ p := by
  sorry

/-- **`(⇒)`, one region (Tonelli).**
`μ(T_{kj}) ≤ 16(1 + λ)²/(πλ²) · 2^{2k} ∫_{U_{kj}} μ*_λ`. -/
theorem measure_dyadicRegion_le_lintegral {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) (k j : ℕ) :
    μ (dyadicRegion k j) ≤ ENNReal.ofReal (16 * (1 + lam) ^ 2 / (Real.pi * lam ^ 2)) *
      (2 : ℝ≥0∞) ^ (2 * k) *
        ∫⁻ z in dyadicNbhd (lam / (2 * (1 + lam))) k j, localMaximal disc lam μ z := by
  sorry

/-- **`(⇒)`, one region with the power `p` (Hölder).**
`2^{−2k} μ(T_{kj})^p ≤ C ∫_{U_{kj}} (μ*_λ)^p`. -/
theorem rpow_measure_dyadicRegion_le {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ, (∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) →
      ∀ k j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) * μ (dyadicRegion k j) ^ p ≤
        ENNReal.ofReal C *
          ∫⁻ z in dyadicNbhd (lam / (2 * (1 + lam))) k j, localMaximal disc lam μ z ^ p := by
  sorry

/-- **`(⇒)`.** `∑_k 2^{−2k} ∑_j μ(T_{kj})^p ≤ C ∫_𝔻 (μ*_λ)^p`. -/
theorem dyadic_le_lintegral_localMaximal {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ}
    (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ,
      ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) * ∑ j ∈ Finset.Icc 1 (2 ^ k), μ (dyadicRegion k j) ^ p ≤
        ENNReal.ofReal C * ∫⁻ z in disc, localMaximal disc lam μ z ^ p := by
  sorry

end Disc

/-- **§4.4** (p. 585). For `0 < λ < 1`, `1 ≤ p` and a positive measure `μ` on `𝔻` (finite on
compact subsets of `𝔻`), `μ*_λ ∈ L^p(𝔻)` iff `∑_k 2^{−2k} ∑_{j=1}^{2^k} μ(T_{kj})^p < ∞`. -/
theorem dyadic_iff {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∫⁻ z in disc, localMaximal disc lam μ z ^ p < ∞ ↔
      ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        ∑ j ∈ Finset.Icc 1 (2 ^ k), μ (dyadicRegion k j) ^ p < ∞ := by
  sorry

end BrOC
