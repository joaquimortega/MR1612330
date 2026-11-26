/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Decomposition
import OrtegaCerdaMultipliers.Foundations.LocalEstimates

/-!
# Theorem 4.2 (M13, p. 583)

See `blueprint/M13_Section42.md`, §§1–3.  For `1 < p < ∞`, `λ > 0` and a positive Borel measure `μ`
with `μ*_λ ∈ L^p(𝔻)`, the integral defining `𝕂[μ]` converges absolutely a.e., `𝕂[μ] ∈ L^p(𝔻)`
(even `∫_𝔻 |K(z, ·)| dμ ∈ L^p`), and `Δ 𝕂[μ] = μ` on `𝔻`.

The proof is the paper's, done directly in the disc: by (5),
`∫ |K(z, ζ)| dμ(ζ) ≲ u₁(z) + u₂(z)` with
`u₁(z) = ∫_{D(z, ε(1−|z|))} (1 + log (ε(1−|z|)/|ζ − z|)) dμ(ζ)` (Hölder–Fubini as in §3.5, p. 579)
and `u₂(z) = ∫_𝔻 (1 − |ζ|²)²/|1 − ζ̄ z|² dμ(ζ)` (sub-mean value of `|1 − w̄ z|⁻²`, the sets `E_w`,
Lemma 4.1), with `ε = λ/8` after reducing to `λ ≤ 1/2`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-! ## §1 `μ*_λ` in the disc -/

/-- `δ(z) = 1 − |z|` in the disc (local copy; M00 states `BrOC.bdist_disc`). -/
theorem bdist_disc_eq {z : ℂ} (hz : z ∈ disc) : bdist disc z = 1 - ‖z‖ := by
  sorry

/-- In the plane, `μ*_λ(z) = μ(D(z, λ(1 − |z|)))` (§4, p. 582). -/
theorem localMaximal_disc_eq {lam : ℝ} (hlam : 0 < lam) (μ : Measure ℂ) {z : ℂ}
    (hz : z ∈ disc) : localMaximal disc lam μ z = μ (ball z (lam * (1 - ‖z‖))) := by
  sorry

/-- `w ↦ μ(D(w, r(w)))` is lower semicontinuous for continuous `r` (open balls). -/
theorem lowerSemicontinuous_measure_ball {r : ℂ → ℝ} (hr : Continuous r) (μ : Measure ℂ) :
    LowerSemicontinuous fun w ↦ μ (ball w (r w)) := by
  sorry

/-- `μ*_λ` is a.e.-measurable on `𝔻` (for `λ > 0` it agrees there with
`w ↦ μ(D(w, λ(1 − |w|)))`; for `λ ≤ 0` it is `0`). -/
theorem aemeasurable_localMaximal_disc (lam : ℝ) (μ : Measure ℂ) :
    AEMeasurable (localMaximal disc lam μ) (volume.restrict disc) := by
  sorry

/-- `μ*_λ` is monotone in `λ`. -/
theorem localMaximal_mono {lam lam' : ℝ} (h : lam ≤ lam') (μ : Measure ℂ) (z : ℂ) :
    localMaximal disc lam μ z ≤ localMaximal disc lam' μ z := by
  sorry

/-- If `μ*_λ < ∞` a.e. on `𝔻`, then `μ` is finite on compact subsets of `𝔻`. -/
theorem measure_lt_top_of_ae_localMaximal_lt_top {lam : ℝ} (hlam : 0 < lam) {μ : Measure ℂ}
    (h : ∀ᵐ z ∂(volume.restrict disc), localMaximal disc lam μ z < ∞) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞ := by
  sorry

/-- `μ*_λ ∈ L^p(𝔻)` (`p ≥ 1`) implies `∫_𝔻 (1 − |ζ|²)² dμ < ∞`. -/
theorem lintegral_one_sub_sq_lt_top_of_localMaximal {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {μ : Measure ℂ} (hμ : ∫⁻ z in disc, localMaximal disc lam μ z ^ p < ∞) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞ := by
  sorry

/-! ## §2 Geometry and the pointwise splitting of `K` -/

/-- If `|w − ζ| < ε (1 − |ζ|)`, `0 ≤ ε < 1`, then `|w − ζ| < ε/(1 − ε) · (1 − |w|)`
(this is `E_w ⊂ D(w, λ(1 − |w|))`, p. 583). -/
theorem norm_sub_lt_of_norm_sub_lt {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {w ζ : ℂ}
    (h : ‖w - ζ‖ < ε * (1 - ‖ζ‖)) : ‖w - ζ‖ < ε / (1 - ε) * (1 - ‖w‖) := by
  sorry

/-- If `|ζ − z| < ε (1 − |z|)`, `0 ≤ ε < 1`, then
`D(z, ε(1 − |z|)) ⊂ D(ζ, 2ε/(1 − ε) · (1 − |ζ|))`. -/
theorem ball_subset_ball_of_norm_sub_lt {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {z ζ : ℂ}
    (h : ‖ζ - z‖ < ε * (1 - ‖z‖)) :
    ball z (ε * (1 - ‖z‖)) ⊆ ball ζ (2 * ε / (1 - ε) * (1 - ‖ζ‖)) := by
  sorry

/-- **Sub-mean value property** of `w ↦ |1 − w̄ z|⁻² = |(1 − z̄ w)⁻¹|²` on a disc inside `𝔻`
(from `OC.norm_sq_le_lintegral_ball`). -/
theorem inv_normSq_le_setLIntegral {z ζ : ℂ} (hz : z ∈ disc) {R : ℝ} (hR : 0 < R)
    (hball : ball ζ R ⊆ disc) :
    ENNReal.ofReal (Real.pi * R ^ 2 * ‖1 - conj ζ * z‖⁻¹ ^ 2) ≤
      ∫⁻ w in ball ζ R, ENNReal.ofReal (‖1 - conj w * z‖⁻¹ ^ 2) := by
  sorry

/-- **The splitting of (5)** (p. 583): for `0 < ε ≤ 1/2` there is `C` with
`|K(z, ζ)| ≤ C (1_{D(z, ε(1−|z|))}(ζ) (1 + log (ε(1−|z|)/|ζ − z|)) + (1 − |ζ|²)²/|1 − ζ̄ z|²)`
on `𝔻 × 𝔻`. -/
theorem enorm_discKernel_le_split {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ disc, ∀ ζ ∈ disc,
      ‖discKernel z ζ‖ₑ ≤ ENNReal.ofReal C *
        ((ball z (ε * (1 - ‖z‖))).indicator
            (fun ζ ↦ ENNReal.ofReal (1 + Real.log (ε * (1 - ‖z‖) / ‖ζ - z‖))) ζ +
          ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2)) := by
  sorry

/-- `∫_{D(a, R)} (1 + log (R/|z − a|))^p dA(z) ≤ 2π (1 + 2p)^p R²` (polar coordinates). -/
theorem setLIntegral_one_add_log_rpow_le {p : ℝ} (hp : 0 < p) (a : ℂ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ z in ball a R, ENNReal.ofReal (1 + Real.log (R / ‖z - a‖)) ^ p ≤
      ENNReal.ofReal (2 * Real.pi * (1 + 2 * p) ^ p * R ^ 2) := by
  sorry

/-- **Hölder in `ζ`** (§3.5 of the paper): `(∫_B g dμ)^p ≤ μ(B)^{p−1} ∫_B g^p dμ`, `p ≥ 1`. -/
theorem rpow_setLIntegral_le {p : ℝ} (hp : 1 ≤ p) (μ : Measure ℂ) (B : Set ℂ) {g : ℂ → ℝ≥0∞}
    (hg : AEMeasurable g (μ.restrict B)) :
    (∫⁻ x in B, g x ∂μ) ^ p ≤ μ B ^ (p - 1) * ∫⁻ x in B, g x ^ p ∂μ := by
  sorry

/-! ## §3 The two terms -/

/-- **`u₂`, pointwise step**: for `z, ζ ∈ 𝔻` and `0 < ε < 1`,
`(1 − |ζ|²)²/|1 − ζ̄ z|² ≤ 4/(π ε²) ∫_{D(ζ, ε(1 − |ζ|))} |1 − w̄ z|⁻² dA(w)`. -/
theorem ofReal_div_le_setLIntegral {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {z ζ : ℂ}
    (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ≤
      ENNReal.ofReal (4 / (Real.pi * ε ^ 2)) *
        ∫⁻ w in ball ζ (ε * (1 - ‖ζ‖)), ENNReal.ofReal (‖1 - conj w * z‖⁻¹ ^ 2) := by
  sorry

/-- **`μ(E_w) ≤ μ*_λ(w)`** (p. 583): for `w ∈ 𝔻`, `0 < ε < 1`, `ε/(1 − ε) ≤ λ`,
`μ{ζ ∈ 𝔻 : |w − ζ| < ε(1 − |ζ|)} ≤ μ*_λ(w)`. -/
theorem measure_Ew_le_localMaximal {ε lam : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlam : ε / (1 - ε) ≤ lam) (μ : Measure ℂ) {w : ℂ} (hw : w ∈ disc) :
    μ.restrict disc {ζ | ‖w - ζ‖ < ε * (1 - ‖ζ‖)} ≤ localMaximal disc lam μ w := by
  sorry

/-- **`u₁`, inner integral** (step 3 of `lintegral_u1_le`): for `ζ ∈ 𝔻`, `0 < ε ≤ 1/16`,
`∫_{z ∈ 𝔻, |ζ − z| < ε(1 − |z|)} μ(D(z, ε(1 − |z|)))^{p−1} (1 + log(ε(1 − |z|)/|ζ − z|))^p dA(z)
  ≤ μ(D(ζ, ε₂(1 − |ζ|)))^{p−1} · 2π(1 + 2p)^p ε′² (1 − |ζ|)²`,
with `ε′ = ε/(1 − ε)`, `ε₂ = 2ε/(1 − ε)`. -/
theorem lintegral_inner_u1_le {p ε : ℝ} (hp : 1 ≤ p) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (μ : Measure ℂ) {ζ : ℂ} (hζ : ζ ∈ disc) :
    ∫⁻ z in disc, {z | ‖ζ - z‖ < ε * (1 - ‖z‖)}.indicator
        (fun z ↦ μ (ball z (ε * (1 - ‖z‖))) ^ (p - 1) *
          ENNReal.ofReal (1 + Real.log (ε * (1 - ‖z‖) / ‖ζ - z‖)) ^ p) z ≤
      μ (ball ζ (2 * ε / (1 - ε) * (1 - ‖ζ‖))) ^ (p - 1) *
        ENNReal.ofReal (2 * Real.pi * (1 + 2 * p) ^ p * (ε / (1 - ε)) ^ 2 * (1 - ‖ζ‖) ^ 2) := by
  sorry

/-- **`u₁`, second Tonelli step** (steps 4–5 of `lintegral_u1_le`, "repeat the same argument",
p. 580): for `0 < ε₂ < 1` with `2ε₂/(1 − ε₂) ≤ λ`,
`∫_𝔻 μ(D(ζ, ε₂(1 − |ζ|)))^{p−1} |D(ζ, ε₂(1 − |ζ|))| dμ(ζ) ≤ ∫_𝔻 (μ*_λ)^p dA`. -/
theorem lintegral_measure_ball_rpow_mul_volume_le {p ε₂ lam : ℝ} (hp : 1 ≤ p) (hε0 : 0 < ε₂)
    (hε1 : ε₂ < 1) (hlam : 2 * ε₂ / (1 - ε₂) ≤ lam) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∫⁻ ζ in disc, μ (ball ζ (ε₂ * (1 - ‖ζ‖))) ^ (p - 1) * volume (ball ζ (ε₂ * (1 - ‖ζ‖))) ∂μ ≤
      ∫⁻ w in disc, localMaximal disc lam μ w ^ p := by
  sorry

/-- **The term `u₂`** (p. 583): sub-mean value, `E_w ⊂ D(w, λ(1 − |w|))`, Lemma 4.1. -/
theorem lintegral_u2_le {p lam : ℝ} (hp : 1 < p) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ, (∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) →
      ∫⁻ z in disc,
          (∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂μ) ^ p ≤
        ENNReal.ofReal C * ∫⁻ z in disc, localMaximal disc lam μ z ^ p := by
  sorry

/-- **The term `u₁`** (p. 583, "estimated as `Ψ` was in Section 3.5"): Hölder, Fubini and
`setLIntegral_one_add_log_rpow_le`, with `ε = λ/8`. -/
theorem lintegral_u1_le {p lam : ℝ} (hp : 1 ≤ p) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ, (∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) →
      ∫⁻ z in disc,
          (∫⁻ ζ in ball z (lam / 8 * (1 - ‖z‖)),
              ENNReal.ofReal (1 + Real.log (lam / 8 * (1 - ‖z‖) / ‖ζ - z‖)) ∂μ) ^ p ≤
        ENNReal.ofReal C * ∫⁻ z in disc, localMaximal disc lam μ z ^ p := by
  sorry

/-- **Theorem 4.2, absolute form**: `∫_𝔻 |K(z, ζ)| dμ(ζ) ∈ L^p(𝔻)`. -/
theorem theorem4_2_abs {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam) {μ : Measure ℂ}
    (hμ : ∫⁻ z in disc, localMaximal disc lam μ z ^ p < ∞) :
    ∫⁻ z in disc, (∫⁻ ζ in disc, ‖discKernel z ζ‖ₑ ∂μ) ^ p < ∞ := by
  sorry

end Disc

/-- **Theorem 4.2** (p. 583). Let `1 < p < ∞`, `λ > 0`, and `μ` a positive Borel measure with
`μ*_λ ∈ L^p(𝔻)`.  Then the integral defining `𝕂[μ](z)` converges absolutely for a.e. `z ∈ 𝔻`,
`𝕂[μ] ∈ L^p(𝔻)`, and `Δ 𝕂[μ] = μ` on `𝔻`. -/
theorem theorem4_2 {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam) {μ : Measure ℂ}
    (hμ : ∫⁻ z in disc, localMaximal disc lam μ z ^ p < ∞) :
    (∀ᵐ z ∂(volume.restrict disc), Integrable (discKernel z) (μ.restrict disc)) ∧
      MemLp (discSolution μ) (ENNReal.ofReal p) (volume.restrict disc) ∧
        IsWeakLaplacian disc (discSolution μ) μ := by
  sorry

end BrOC
