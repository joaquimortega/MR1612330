/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Zeros.Jensen
import BrunaOrtegaCerda.WeakLaplacian
import OrtegaCerdaMultipliers.LogModulusWeak

/-!
# `Δ log |f| = 2π ∑ δ_{a_i}` and its converse on `𝔻` (M15, §5, p. 586)

See `blueprint/M15_Theorem51.md`, §3.  "If `Z = {a_n}` has no accumulation points in `𝔻` and
`μ = 2π ∑ δ_{a_n}`, the fact that a holomorphic `f` vanishes exactly at `Z` is equivalent to
`Δ log |f| = μ`."

* `zeroMeasure a = 2π ∑_i δ_{a_i}` and `zeroMult a z = #{i : a_i = z}`;
* `isWeakLaplacian_log_norm`: `Δ log |f| = zeroMeasure a` weakly on `𝔻` if `a` is the zero
  sequence of `f` (local factorization `f = ∏ (z − u)^{d(u)} g`, Mathlib's
  `MeromorphicOn.extract_zeros_poles_log`, and `Δ log |z − u| = 2π δ_u`);
* `exists_isZeroSeqOf_of_isWeakLaplacian`: conversely, `u ∈ L¹_loc(𝔻)` with
  `Δu = zeroMeasure a` weakly is `log |f|` a.e. for a holomorphic `f` with zero sequence `a`
  (Weyl's lemma on discs `|z| < r`, a good representative of `u`, and the vendored
  `OC.exists_analytic_norm_eq_exp_disc`).
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian

noncomputable section

namespace BrOC

namespace Zeros

variable {ι : Type*}

/-- The multiplicity `#{i : a_i = z}` of `z` in the sequence `a` (`0` if infinite). -/
def zeroMult (a : ι → ℂ) (z : ℂ) : ℕ :=
  {i | a i = z}.ncard

/-- The measure `μ = 2π ∑_i δ_{a_i}` of §5. -/
def zeroMeasure (a : ι → ℂ) : Measure ℂ :=
  Measure.sum fun i ↦ ENNReal.ofReal (2 * Real.pi) • Measure.dirac (a i)

theorem zeroMeasure_apply (a : ι → ℂ) {s : Set ℂ} (hs : MeasurableSet s) :
    zeroMeasure a s = ENNReal.ofReal (2 * Real.pi) * ({i | a i ∈ s}.encard : ℝ≥0∞) := by
  sorry

theorem lintegral_zeroMeasure (a : ι → ℂ) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂(zeroMeasure a) = ENNReal.ofReal (2 * Real.pi) * ∑' i, g (a i) := by
  sorry

/-- `2π ∑ δ_{a_i}` is finite on compact subsets of `𝔻` when `a` has finitely many terms in each
disc `|z| ≤ r < 1`. -/
theorem zeroMeasure_lt_top {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → zeroMeasure a K < ∞ := by
  sorry

theorem zeroMeasure_compl_disc {a : ι → ℂ} (ha : ∀ i, a i ∈ disc) : zeroMeasure a discᶜ = 0 := by
  sorry

/-- `∫ χ d(2π ∑ δ_{a_i}) = 2π ∑ᶠ_z #{i : a_i = z} χ(z)` for a test function `χ` on `𝔻`. -/
theorem integral_zeroMeasure {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) {χ : ℂ → ℝ}
    (hχ : IsTestFunction disc χ) :
    ∫ z, χ z ∂(zeroMeasure a) = 2 * Real.pi * ∑ᶠ z, (zeroMult a z : ℝ) * χ z := by
  sorry

/-- `log |∏_{ζ ∈ F} (z − ζ)^{n(ζ)}|` is locally integrable on `ℂ`. -/
theorem locallyIntegrable_log_norm_zeroProd (n : ℂ → ℕ) (F : Finset ℂ) :
    LocallyIntegrable fun z ↦ Real.log ‖OC.zeroProd n F z‖ := by
  sorry

/-- `Δ log |∏_{ζ ∈ F} (z − ζ)^{n(ζ)}| = 2π ∑_{ζ ∈ F} n(ζ) δ_ζ` (from
`OC.integral_log_norm_sub_mul_laplacian`). -/
theorem integral_log_norm_zeroProd_mul_laplacian (n : ℂ → ℕ) (F : Finset ℂ) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∫ z, Real.log ‖OC.zeroProd n F z‖ * Δ χ z = 2 * Real.pi * ∑ ζ ∈ F, (n ζ : ℝ) * χ ζ := by
  sorry

/-- **`Δ log |f| = 2π ∑ δ_{a_i}`** weakly on `𝔻` when `a` is the zero sequence of `f`. -/
theorem isWeakLaplacian_log_norm {f : ℂ → ℂ} {a : ι → ℂ} (hf : IsZeroSeqOf f a) :
    IsWeakLaplacian disc (fun z ↦ Real.log ‖f z‖) (zeroMeasure a) := by
  sorry

/-- **Weyl on `|z| < r`.** If `Δu = 2π ∑ δ_{a_i}` on `𝔻` and `r < 1`, then on `D(0, r)`,
`u = H + log |∏_{ζ ∈ F} (z − ζ)^{#{i : a_i = ζ}}|` a.e., with `H` harmonic and `F` a finite set
containing the points of `a` in `D(0, r)`. -/
theorem exists_harmonic_ae_eq_ball {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite)
    {u : ℂ → ℝ} (hu : IsWeakLaplacian disc u (zeroMeasure a)) {r : ℝ} (hr1 : r < 1) :
    ∃ F : Finset ℂ, (∀ z ∈ ball (0 : ℂ) r, zeroMult a z ≠ 0 → z ∈ F) ∧
      ∃ H : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd H (ball (0 : ℂ) r) ∧
        ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) r)),
          u z = H z + Real.log ‖OC.zeroProd (zeroMult a) F z‖ := by
  sorry

/-- **A good representative.** If `Δu = 2π ∑ δ_{a_i}` on `𝔻`, there is `v = u` a.e. on `𝔻`
satisfying the ball-wise hypothesis of the vendored `LogModulus` construction. -/
theorem exists_logModulusBallwise {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite)
    {u : ℂ → ℝ} (hu : IsWeakLaplacian disc u (zeroMeasure a)) :
    ∃ v : ℂ → ℝ, OC.LogModulusBallwise disc 0 (zeroMult a) v ∧ v =ᵐ[volume.restrict disc] u := by
  sorry

/-- **The converse** (p. 586): if `u ∈ L¹_loc(𝔻)` and `Δu = 2π ∑ δ_{a_i}` weakly on `𝔻`, where
`a_i ∈ 𝔻` has no accumulation point in `𝔻`, then `u = log |f|` a.e. on `𝔻` for a holomorphic `f`
whose zero sequence is `a`. -/
theorem exists_isZeroSeqOf_of_isWeakLaplacian {a : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) {u : ℂ → ℝ}
    (hu : IsWeakLaplacian disc u (zeroMeasure a)) :
    ∃ f : ℂ → ℂ, IsZeroSeqOf f a ∧ (fun z ↦ Real.log ‖f z‖) =ᵐ[volume.restrict disc] u := by
  sorry

end Zeros

end BrOC
