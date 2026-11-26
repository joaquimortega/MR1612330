/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Decomposition
import BrunaOrtegaCerda.Zeros.Stability
import OrtegaCerdaMultipliers.LogModulusWeak

/-!
# Theorem 5.3: subsequences of zero sequences of `ℬ_p` (M17, pp. 589–590)

See `blueprint/M17_Theorem53.md`, §§4–6.

* `qOp u z = π⁻¹ ∫_𝔻 ((1 − |z|²)/|1 − ζ̄z|²)² u(ζ) dA(ζ)` is the paper's `Q[u]`, and
  `psiKernel z ζ = (4π)⁻¹ |z|² ((1 − |ζ|²)/|1 − ζ̄z|)²` the last term of `K(z, ζ)`.
* `harmonicProj_add_integral_psiKernel`: **`Q[u](z) = ℙ[u](z) + ∫_𝔻 psiKernel z dμ` for every
  `z ∈ 𝔻`** (corrected constant `1/4π`, missing in print, NOTEBOOK E-01/E-18), proved with the
  extended Green identity for the flat function `psiKernel z`, whose Laplacian is
  `π⁻¹ (Q-kernel − ℙ-kernel)` (`laplacian_psiKernel`).  No automorphism and no pointwise value
  `v(0)` is used (NOTEBOOK S-entry).
* `exists_isWeakLaplacian_posPart_memLp`: if `u ∈ L¹(𝔻)`, `Δu = μ ≥ 0`, `u⁺ ∈ L^p`, `1 < p`, and
  `ν ≤ μ`, then `v = 𝕂[ν] + ℙ[u]` solves `Δv = ν` with `v⁺ ≤ Q[u⁺] ≲ T(u⁺)` (`T` the operator
  of Lemma 4.1), so `v⁺ ∈ L^p` (p. 589).
* `BrOC.theorem5_3`; the case `p = 1` (where the Schur argument fails, NOTEBOOK E-08) goes through
  `ℬ_1 = 𝒜_1` and `zeroSeq_A_subtype`.

The `M15` facts used by the proofs (`Δ log |f| = 2π Σ δ_{a_i}`, its converse, class inclusions,
`IsZeroSeqOf` ⇒ no accumulation point) are listed in the blueprint ("Requests").
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Stab

/-! ## The kernels -/

/-- The kernel of `Q`: `((1 − |z|²)/|1 − ζ̄z|²)²`. -/
def qKernel (z ζ : ℂ) : ℝ :=
  ((1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2) ^ 2

/-- The operator `Q[u](z) = π⁻¹ ∫_𝔻 ((1 − |z|²)/|1 − ζ̄z|²)² u(ζ) dA(ζ)` of p. 589. -/
def qOp (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  Real.pi⁻¹ * ∫ ζ in disc, qKernel z ζ * u ζ

/-- The last term of `K(z, ζ)` (with the normalisation `1/4π` of `discKernel`):
`(4π)⁻¹ |z|² ((1 − |ζ|²)/|1 − ζ̄z|)²`. -/
def psiKernel (z ζ : ℂ) : ℝ :=
  (4 * Real.pi)⁻¹ * (‖z‖ ^ 2 * ((1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖) ^ 2)

theorem psiKernel_nonneg (z ζ : ℂ) : 0 ≤ psiKernel z ζ := by
  sorry

theorem qKernel_nonneg (z ζ : ℂ) : 0 ≤ qKernel z ζ := by
  sorry

theorem measurable_qKernel : Measurable (Function.uncurry qKernel) := by
  sorry

/-- `K(z, ζ) = (4π)⁻¹ {log ρ² + (1 − ρ²)} + psiKernel z ζ` (the definition of `discKernel`). -/
theorem discKernel_eq_add_psiKernel (z ζ : ℂ) :
    discKernel z ζ = (4 * Real.pi)⁻¹ *
      (Real.log (‖ζ - z‖ ^ 2 / ‖1 - conj ζ * z‖ ^ 2) +
        (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2) + psiKernel z ζ := by
  sorry

/-- **`K(z, ζ) ≤ psiKernel z ζ` for `ζ ≠ z`** ("because `log s + 1 − s ≤ 0` for `s ≤ 1`",
p. 587, used on p. 589).  At `ζ = z` it fails in Lean (`log 0 = 0`). -/
theorem discKernel_le_psiKernel {z ζ : ℂ} (hne : ζ ≠ z) : discKernel z ζ ≤ psiKernel z ζ := by
  sorry

/-- `Q`-kernel `≤ 4 |1 − z ζ̄|⁻²` on `𝔻 × 𝔻` (since `|1 − ζ̄z| ≥ 1 − |z|`): `Q` is dominated by the
operator of Lemma 4.1. -/
theorem qKernel_le {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    qKernel z ζ ≤ 4 * ‖1 - z * conj ζ‖⁻¹ ^ 2 := by
  sorry

/-- For `z ∈ 𝔻` the `Q`-kernel is bounded in `ζ ∈ 𝔻`. -/
theorem qKernel_le_of_mem {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    qKernel z ζ ≤ 4 / (1 - ‖z‖) ^ 2 := by
  sorry

/-! ## The Laplacian of `psiKernel z` -/

/-- Off the pole, `4π psiKernel z = (1 − |ζ|²) Re((1 + z̄ζ)/(1 − z̄ζ)) − (1 − |φ_z(ζ)|²)`. -/
theorem psiKernel_eq {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    psiKernel z ζ = (4 * Real.pi)⁻¹ *
      ((1 - ‖ζ‖ ^ 2) * ((1 + conj z * ζ) / (1 - conj z * ζ)).re - (1 - ‖OC.mobius z ζ‖ ^ 2)) := by
  sorry

/-- `Δ_ζ |φ_z(ζ)|² = 4 |φ_z′(ζ)|² = 4 ((1 − |z|²)/|1 − z̄ζ|²)²`. -/
theorem laplacian_normSq_mobius {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    Δ (fun w ↦ ‖OC.mobius z w‖ ^ 2) ζ = 4 * qKernel z ζ := by
  sorry

/-- **`Δ_ζ psiKernel z ζ = π⁻¹ (Q-kernel(z, ζ) − P(z, ζ))`** (checked with sympy). -/
theorem laplacian_psiKernel {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    Δ (psiKernel z) ζ = Real.pi⁻¹ * (qKernel z ζ - harmonicBergmanKernel z ζ) := by
  sorry

/-- `psiKernel z` is flat for `z ∈ 𝔻`. -/
theorem isFlat_psiKernel {z : ℂ} (hz : z ∈ disc) : Disc.IsFlat (psiKernel z) := by
  sorry

/-! ## The identity for `Q[u]` -/

/-- **`Q[u](z) = ℙ[u](z) + (4π)⁻¹ ∫_𝔻 |z|² ((1 − |ζ|²)/|1 − ζ̄z|)² dμ(ζ)` for every `z ∈ 𝔻`**
(p. 589; the constant `(4π)⁻¹` is missing in print). -/
theorem harmonicProj_add_integral_psiKernel {u : ℂ → ℝ} {μ : Measure ℂ}
    (hu : IntegrableOn u disc) (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hΔ : IsWeakLaplacian disc u μ) {z : ℂ} (hz : z ∈ disc) :
    harmonicProj u z + ∫ ζ in disc, psiKernel z ζ ∂μ = qOp u z := by
  sorry

/-- **The invariant decomposition** (p. 589, with the constant `1/4π` instead of the printed
`1/2π`): for a.e. `z ∈ 𝔻`,
`u(z) = Q[u](z) + (4π)⁻¹ ∫_𝔻 {log |(ζ − z)/(1 − ζ̄z)|² + (1 − |ζ|²)(1 − |z|²)/|1 − ζ̄z|²} dμ`. -/
theorem ae_eq_qOp_add_integral {u : ℂ → ℝ} {μ : Measure ℂ} (hu : IntegrableOn u disc)
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) (hΔ : IsWeakLaplacian disc u μ) :
    ∀ᵐ z ∂(volume.restrict disc), u z = qOp u z + ∫ ζ in disc, (4 * Real.pi)⁻¹ *
      (Real.log (‖ζ - z‖ ^ 2 / ‖1 - conj ζ * z‖ ^ 2) +
        (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2) ∂μ := by
  sorry

/-! ## The solution `v = 𝕂[ν] + ℙ[u]` -/

/-- **`v = 𝕂[ν] + ℙ[u] ≤ Q[u]` a.e.** when `ν ≤ μ = Δu`. -/
theorem ae_discSolution_add_harmonicProj_le_qOp {u : ℂ → ℝ} {μ ν : Measure ℂ}
    (hu : IntegrableOn u disc) (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hΔ : IsWeakLaplacian disc u μ) (hνμ : ν ≤ μ) :
    ∀ᵐ z ∂(volume.restrict disc), discSolution ν z + harmonicProj u z ≤ qOp u z := by
  sorry

/-- **`Q[u] ≤ (4/π) T(u⁺)`** with `T F(z) = ∫_𝔻 |1 − z ζ̄|⁻² F(ζ) dA(ζ)` (Lemma 4.1). -/
theorem ofReal_qOp_le (u : ℂ → ℝ) {z : ℂ} (hz : z ∈ disc) :
    ENNReal.ofReal (qOp u z) ≤ ENNReal.ofReal (4 / Real.pi) *
      ∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ENNReal.ofReal (max (u ζ) 0) := by
  sorry

/-- **Core of Theorem 5.3, `1 < p < ∞`** (p. 589): if `u ∈ L¹(𝔻)`, `Δu = μ ≥ 0`, `u⁺ ∈ L^p(𝔻)` and
`0 ≤ ν ≤ μ`, then there is `v` with `Δv = ν` and `v⁺ ∈ L^p(𝔻)`. -/
theorem exists_isWeakLaplacian_posPart_memLp {p : ℝ} (hp : 1 < p) {u : ℂ → ℝ}
    {μ ν : Measure ℂ} (hu : IntegrableOn u disc)
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) (hΔ : IsWeakLaplacian disc u μ)
    (hup : MemLp (fun z ↦ max (u z) 0) (ENNReal.ofReal p) (volume.restrict disc)) (hνμ : ν ≤ μ) :
    ∃ v : ℂ → ℝ, IsWeakLaplacian disc v ν ∧
      MemLp (fun z ↦ max (v z) 0) (ENNReal.ofReal p) (volume.restrict disc) := by
  sorry

/-! ## From `Δv = 2π Σ δ_{b_i}` to `v = log |g|` (OC `LogModulus`) -/

/-- The measure `2π Σ_i δ_{b_i}`. -/
def diracSum {ι : Type*} (b : ι → ℂ) : Measure ℂ :=
  Measure.sum fun i ↦ ENNReal.ofReal (2 * Real.pi) • Measure.dirac (b i)

/-- The multiplicity `#{i | b_i = ζ}` (`0` if infinite). -/
def zeroCount {ι : Type*} (b : ι → ℂ) (ζ : ℂ) : ℕ :=
  {i | b i = ζ}.ncard

/-- Passing to a subsequence decreases `2π Σ δ`. -/
theorem diracSum_subtype_le {ι : Type*} (a : ι → ℂ) (s : Set ι) :
    diracSum (fun i : s ↦ a i) ≤ diracSum a := by
  sorry

/-- `2π Σ δ_{b_i}` is finite on compact subsets of `𝔻` when `b` has no accumulation point in `𝔻`. -/
theorem diracSum_lt_top {ι : Type*} {b : ι → ℂ} (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → diracSum b K < ∞ := by
  sorry

/-- `∫ Φ d(2π Σ δ_{b_i}) = 2π Σ_{i ∈ F} Φ(b_i)` for any finite `F` containing the indices with
`b_i ∈ supp Φ`. -/
theorem integral_diracSum_eq_sum {ι : Type*} {b : ι → ℂ}
    (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite) {Φ : ℂ → ℝ} (hΦ : IsTestFunction disc Φ)
    {F : Finset ι} (hF : ∀ i, b i ∈ tsupport Φ → i ∈ F) :
    ∫ z, Φ z ∂(diracSum b) = 2 * Real.pi * ∑ i ∈ F, Φ (b i) := by
  sorry

/-- `∫ Φ d(2π Σ δ_{b_i}) = 2π Σᶠ_ζ #{i | b_i = ζ} Φ(ζ)` (the form of `OC.IsWeakLogModulus`). -/
theorem integral_diracSum_eq_finsum {ι : Type*} {b : ι → ℂ}
    (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite) {Φ : ℂ → ℝ} (hΦ : IsTestFunction disc Φ) :
    ∫ z, Φ z ∂(diracSum b) = 2 * Real.pi * ∑ᶠ ζ, (zeroCount b ζ : ℝ) * Φ ζ := by
  sorry

/-- On `|z| < r < 1`, `v − Σ_{|b_i| ≤ r} log |z − b_i|` is a.e. a harmonic function (Weyl). -/
theorem exists_harmonicOnNhd_ae_eq {ι : Type*} {b : ι → ℂ}
    (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite) {v : ℂ → ℝ}
    (hv : IsWeakLaplacian disc v (diracSum b)) {r : ℝ} (hr : r < 1) {F : Finset ι}
    (hF : ∀ i, i ∈ F ↔ ‖b i‖ ≤ r) :
    ∃ h : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd h (ball 0 r) ∧
      ∀ᵐ z ∂(volume.restrict (ball 0 r)), v z = h z + ∑ i ∈ F, Real.log ‖z - b i‖ := by
  sorry

/-- Two local representatives `h + Σ log |· − b_i|` of the same `v` agree off the points `b_i`. -/
theorem eqOn_harmonic_add_sum_log {ι : Type*} {b : ι → ℂ} {v h₁ h₂ : ℂ → ℝ} {r : ℝ}
    {F G : Finset ι} (hh₁ : InnerProductSpace.HarmonicOnNhd h₁ (ball 0 r))
    (hh₂ : InnerProductSpace.HarmonicOnNhd h₂ (ball 0 r))
    (hv₁ : ∀ᵐ z ∂(volume.restrict (ball 0 r)), v z = h₁ z + ∑ i ∈ F, Real.log ‖z - b i‖)
    (hv₂ : ∀ᵐ z ∂(volume.restrict (ball 0 r)), v z = h₂ z + ∑ i ∈ G, Real.log ‖z - b i‖) :
    EqOn (fun z ↦ h₁ z + ∑ i ∈ F, Real.log ‖z - b i‖)
      (fun z ↦ h₂ z + ∑ i ∈ G, Real.log ‖z - b i‖) (ball 0 r \ range b) := by
  sorry

/-- **A representative of `v` continuous off the points `b_i`** (gluing the local
representatives of `exists_harmonicOnNhd_ae_eq`). -/
theorem exists_continuousOn_ae_eq {ι : Type*} {b : ι → ℂ}
    (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite) {v : ℂ → ℝ}
    (hv : IsWeakLaplacian disc v (diracSum b)) :
    ∃ w : ℂ → ℝ, w =ᵐ[volume.restrict disc] v ∧ ContinuousOn w (disc \ range b) := by
  sorry

/-- **`Δv = 2π Σ δ_{b_i}` ⇒ `v = log |g|` a.e.** for a holomorphic `g` with zero sequence `b`
(OC `LogModulus` applied to the continuous representative). -/
theorem exists_isZeroSeqOf_log_norm_ae_eq {ι : Type*} {b : ι → ℂ} (hb : ∀ i, b i ∈ disc)
    (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite) {v : ℂ → ℝ}
    (hv : IsWeakLaplacian disc v (diracSum b)) :
    ∃ g : ℂ → ℂ, IsZeroSeqOf g b ∧ ∀ᵐ z ∂(volume.restrict disc), Real.log ‖g z‖ = v z := by
  sorry

/-! ## From `v` to a function of `ℬ_p` -/

/-- `ℬ_p ⊆ ℬ_1` (`L^p(𝔻) ⊆ L¹(𝔻)`). -/
theorem memB_one_of_memB {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} (hf : MemB p f) : MemB 1 f := by
  sorry

/-- `log⁺ |f| ∈ L^p` written with `max · 0`. -/
theorem memLp_max_log_norm_of_memB {p : ℝ} {f : ℂ → ℂ} (hf : MemB p f) :
    MemLp (fun z ↦ max (Real.log ‖f z‖) 0) (ENNReal.ofReal p) (volume.restrict disc) := by
  sorry

/-- If `log |g| = v` a.e. on `𝔻` and `v⁺ ∈ L^p(𝔻)`, then `g ∈ ℬ_p(𝔻)`. -/
theorem memB_of_ae_log_norm_eq {p : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g disc)
    (hg0 : ∃ z ∈ disc, g z ≠ 0) {v : ℂ → ℝ}
    (hv : ∀ᵐ z ∂(volume.restrict disc), Real.log ‖g z‖ = v z)
    (hvp : MemLp (fun z ↦ max (v z) 0) (ENNReal.ofReal p) (volume.restrict disc)) :
    MemB p g := by
  sorry

end Stab

/-- **Theorem 5.3** (p. 589). Every subsequence of a zero sequence of `ℬ_p(𝔻)` is a zero sequence
of `ℬ_p(𝔻)`. (For `p = 1` the paper's Schur argument fails; the proof uses `ℬ_1 = 𝒜_1` and
Theorem 5.1, NOTEBOOK E-08.) -/
theorem theorem5_3 {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (s : Set ι) :
    (∃ f : ℂ → ℂ, MemB p f ∧ IsZeroSeqOf f a) →
      ∃ g : ℂ → ℂ, MemB p g ∧ IsZeroSeqOf g (fun i : s ↦ a i) := by
  sorry

end BrOC
