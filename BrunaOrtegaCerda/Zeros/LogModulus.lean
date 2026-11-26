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

* `zeroMeasure a = 2π ∑_i δ_{a_i}` and `zeroCount a z = #{i : a_i = z}` (the same bodies as M17's
  `Stab.diracSum`, `Stab.zeroCount`);
* `IsZeroSeqOf.isWeakLaplacian_log_norm`: `Δ log |f| = zeroMeasure a` weakly on `𝔻` if `a` is the
  zero sequence of `f` (local factorization `f = ∏ (z − u)^{d(u)} g` from Mathlib's
  `MeromorphicOn.extract_zeros_poles_log`, and `Δ log |z − u| = 2π δ_u`);
* `exists_isZeroSeqOf_log_norm_ae_eq`: conversely, if `Δv = zeroMeasure a` weakly on `𝔻`, then
  `v = log |g|` a.e. on `𝔻` for a holomorphic `g` with zero sequence `a` (Weyl's lemma on discs
  `|z| < r < 1`, a representative of `v` continuous off the points `a_i` glued from the local forms,
  and the vendored `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus`).  Statement and route as
  in M17's §7a (request of the coordinator: the converse lives here).
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian

noncomputable section

namespace BrOC

variable {ι : Type*}

/-- The measure `μ = 2π ∑_i δ_{a_i}` of §5. -/
def zeroMeasure (a : ι → ℂ) : Measure ℂ :=
  Measure.sum fun i ↦ ENNReal.ofReal (2 * Real.pi) • Measure.dirac (a i)

/-- The multiplicity `#{i : a_i = z}` of `z` in the sequence `a` (`0` if infinite). -/
def zeroCount (a : ι → ℂ) (z : ℂ) : ℕ :=
  {i | a i = z}.ncard

namespace Zeros

/-! ## §1 The measure `2π ∑ δ_{a_i}` -/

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

/-- `∫ Φ d(2π ∑ δ_{a_i}) = 2π ∑_{i ∈ F} Φ(a_i)` for a test function `Φ` on `𝔻` and any finite `F`
containing the indices with `a_i ∈ tsupport Φ`. -/
theorem integral_zeroMeasure_eq_sum {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite)
    {Φ : ℂ → ℝ} (hΦ : IsTestFunction disc Φ) {F : Finset ι}
    (hF : ∀ i, a i ∈ tsupport Φ → i ∈ F) :
    ∫ z, Φ z ∂(zeroMeasure a) = 2 * Real.pi * ∑ i ∈ F, Φ (a i) := by
  sorry

/-- `∫ Φ d(2π ∑ δ_{a_i}) = 2π ∑ᶠ_z #{i : a_i = z} Φ(z)` (the form of `OC.IsWeakLogModulus`). -/
theorem integral_zeroMeasure_eq_finsum {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite)
    {Φ : ℂ → ℝ} (hΦ : IsTestFunction disc Φ) :
    ∫ z, Φ z ∂(zeroMeasure a) = 2 * Real.pi * ∑ᶠ z, (zeroCount a z : ℝ) * Φ z := by
  sorry

/-- The points of a sequence with finitely many terms in each disc `|z| ≤ r < 1` form a Lebesgue
null set in `𝔻`. -/
theorem volume_range_inter_disc {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) :
    volume (range a ∩ disc) = 0 := by
  sorry

/-! ## §2 `Δ log |f| = 2π ∑ δ_{a_i}` -/

/-- **Local factorization.** If `a` is the zero sequence of `f` and `R < 1`, then on `D(0, R)`,
`log |f| = ∑_{u ∈ F} #{i : a_i = u} log |z − u| + log |g|` a.e., with `F` finite and `g`
holomorphic and zero-free on `D(0, R)`. -/
theorem exists_log_norm_ae_eq_ball {f : ℂ → ℂ} {a : ι → ℂ} (hf : IsZeroSeqOf f a) {R : ℝ}
    (hR : R < 1) :
    ∃ F : Finset ℂ, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 R) ∧ (∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) ∧
      ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) R)),
        Real.log ‖f z‖ = ∑ u ∈ F, (zeroCount a u : ℝ) * Real.log ‖z - u‖ + Real.log ‖g z‖ := by
  sorry

end Zeros

/-- **`Δ log |f| = 2π ∑ δ_{a_i}`** weakly on `𝔻` when `a` is the zero sequence of `f`. -/
theorem IsZeroSeqOf.isWeakLaplacian_log_norm {f : ℂ → ℂ} {a : ι → ℂ} (hf : IsZeroSeqOf f a) :
    IsWeakLaplacian disc (fun z ↦ Real.log ‖f z‖) (zeroMeasure a) := by
  sorry

namespace Zeros

/-! ## §3 The converse -/

/-- **Weyl on `|z| < r`.** On `D(0, r)`, `r < 1`, `v − ∑_{|a_i| ≤ r} log |z − a_i|` is a.e. a
harmonic function. -/
theorem exists_harmonicOnNhd_ae_eq {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite)
    {v : ℂ → ℝ} (hv : IsWeakLaplacian disc v (zeroMeasure a)) {r : ℝ} (hr : r < 1) {F : Finset ι}
    (hF : ∀ i, i ∈ F ↔ ‖a i‖ ≤ r) :
    ∃ h : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd h (ball 0 r) ∧
      ∀ᵐ z ∂(volume.restrict (ball 0 r)), v z = h z + ∑ i ∈ F, Real.log ‖z - a i‖ := by
  sorry

/-- Two local representatives `h + ∑ log |· − a_i|` of the same `v` agree off the points `a_i`. -/
theorem eqOn_harmonic_add_sum_log {a : ι → ℂ} {v h₁ h₂ : ℂ → ℝ} {r : ℝ} {F G : Finset ι}
    (hh₁ : InnerProductSpace.HarmonicOnNhd h₁ (ball 0 r))
    (hh₂ : InnerProductSpace.HarmonicOnNhd h₂ (ball 0 r))
    (hv₁ : ∀ᵐ z ∂(volume.restrict (ball 0 r)), v z = h₁ z + ∑ i ∈ F, Real.log ‖z - a i‖)
    (hv₂ : ∀ᵐ z ∂(volume.restrict (ball 0 r)), v z = h₂ z + ∑ i ∈ G, Real.log ‖z - a i‖) :
    EqOn (fun z ↦ h₁ z + ∑ i ∈ F, Real.log ‖z - a i‖)
      (fun z ↦ h₂ z + ∑ i ∈ G, Real.log ‖z - a i‖) (ball 0 r \ range a) := by
  sorry

/-- **A representative of `v` continuous off the points `a_i`** (gluing the local representatives
of `exists_harmonicOnNhd_ae_eq`). -/
theorem exists_continuousOn_ae_eq {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite)
    {v : ℂ → ℝ} (hv : IsWeakLaplacian disc v (zeroMeasure a)) :
    ∃ w : ℂ → ℝ, w =ᵐ[volume.restrict disc] v ∧ ContinuousOn w (disc \ range a) := by
  sorry

end Zeros

/-- **The converse** (p. 586): if `Δv = 2π ∑ δ_{a_i}` weakly on `𝔻` (in particular
`v ∈ L¹_loc(𝔻)`), where `a_i ∈ 𝔻` has no accumulation point in `𝔻`, then `v = log |g|` a.e. on `𝔻`
for a holomorphic `g` whose zero sequence is `a`. -/
theorem exists_isZeroSeqOf_log_norm_ae_eq {a : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) {v : ℂ → ℝ}
    (hv : IsWeakLaplacian disc v (zeroMeasure a)) :
    ∃ g : ℂ → ℂ, IsZeroSeqOf g a ∧ ∀ᵐ z ∂(volume.restrict disc), Real.log ‖g z‖ = v z := by
  sorry

end BrOC
