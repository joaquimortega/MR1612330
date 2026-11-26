/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Theorem42
import BrunaOrtegaCerda.Basic
import BrunaOrtegaCerda.Theorem31
import OrtegaCerdaMultipliers.Foundations.Polar

/-!
# Theorem 4.4: Toeplitz operators, Berezin symbols and Carleson measures (M14, §4.3, p. 585)

See `blueprint/M14_Theorem44.md`, §§6–11.  For `ν` a positive measure on `𝔻`, finite on compact
subsets of `𝔻` (the paper assumes `ν` finite; each condition below forces `ν(𝔻) < ∞`), with
`ν_λ(z) = (1 − |z|)^{−2} ν(D(z, λ(1 − |z|)))` (`bergmanRatio`) and
`μ_ν = (1 − |z|²)^{−2} ν` (`weightedMeasure`):

* (a)∃λ ⟺ (a)∀λ ⟺ (b) for `1 ≤ p < ∞` (Theorem 3.1 for `Ω = 𝔻`, `μ = μ_ν`, and
  `μ_ν(D(z, λ(1 − |z|))) ≍_λ ν_λ(z)`);
* (e) ⇒ (a) for every `p ≥ 1` (`ν_λ ≤ 81 ν̃` pointwise) and (a) ⇒ (e) for `1 < p < ∞`
  (`ν̃ ≤ 4 u₂[μ_ν]` and M13's `lintegral_u2_le`, i.e. Lemma 4.1);
* (a) ⇒ (c) for `1 ≤ p < ∞` (sub-mean value property of `|f|`, Tonelli, Hölder);
* (a) ⇏ (e) for `p = 1`: an explicit finite measure (`berezinCounterexample`).

(c) ⇒ (a) ([Lue1]) and (d) ([Lue2], [Zhu]) are not formalized; (d) is false as printed
(`ν = dA`: `T_ν = π · Id` on `L²_a`), see `fixed/SOURCE_DIFFERENCES.md`, E-02.

The implementation needs `BrOC.theorem3_1` (M09, `BrunaOrtegaCerda/Theorem31.lean`), which is
cited by its pinned statement in the blueprint and is not imported by the scaffold.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-! ## §1 The two measures -/

/-- `ν_λ(z) = (1 − |z|)^{−2} ν(D(z, λ(1 − |z|)))`, the function of Theorem 4.4 (a). -/
def bergmanRatio (ν : Measure ℂ) (lam : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)

/-- `μ_ν = (1 − |z|²)^{−2} ν` on `𝔻`, so that `(1 − |z|²)² Δu = ν` reads `Δu = μ_ν`. -/
def weightedMeasure (ν : Measure ℂ) : Measure ℂ :=
  (ν.restrict disc).withDensity fun z ↦ (ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2))⁻¹

/-- (a) for one `λ` forces `ν` to be finite on compact subsets of `𝔻` (`ν_λ < ∞` a.e. and M13's
`measure_lt_top_of_ae_localMaximal_lt_top`, since `ν_λ(z) = μ*_λ(z)/(1 − |z|)²` for `μ = ν`). -/
theorem measure_lt_top_of_bergmanRatio {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ}
    (hp : 0 < p) {ν : Measure ℂ} (h : ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞ := by
  sorry

/-- `μ_ν` is finite on compact subsets of `𝔻` when `ν` is. -/
theorem weightedMeasure_lt_top {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → weightedMeasure ν K < ∞ := by
  sorry

/-- `μ_ν(D(z, λ(1 − |z|))) ≤ (1 − λ)^{−2} ν_λ(z)`. -/
theorem weightedMeasure_ball_le {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (ν : Measure ℂ) {z : ℂ}
    (hz : z ∈ disc) :
    weightedMeasure ν (ball z (lam * (1 - ‖z‖))) ≤
      ENNReal.ofReal ((1 - lam)⁻¹ ^ 2) * bergmanRatio ν lam z := by
  sorry

/-- `(2(1 + λ))^{−2} ν_λ(z) ≤ μ_ν(D(z, λ(1 − |z|)))`. -/
theorem le_weightedMeasure_ball {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (ν : Measure ℂ) {z : ℂ}
    (hz : z ∈ disc) :
    ENNReal.ofReal ((2 * (1 + lam))⁻¹ ^ 2) * bergmanRatio ν lam z ≤
      weightedMeasure ν (ball z (lam * (1 - ‖z‖))) := by
  sorry

/-- `(μ_ν)*_λ ∈ L^p(𝔻)` iff `ν_λ ∈ L^p(𝔻)`, for each `λ ∈ (0, 1)`. -/
theorem lintegral_localMaximal_weightedMeasure_lt_top_iff {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {p : ℝ} (hp : 0 ≤ p) (ν : Measure ℂ) :
    ∫⁻ z in disc, localMaximal disc lam (weightedMeasure ν) z ^ p < ∞ ↔
      ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞ := by
  sorry

/-! ## §2 (a) ⟺ (b) -/

/-- **Theorem 4.4, (a)∃λ ⟺ (a)∀λ ⟺ (b)**, `1 ≤ p < ∞` (Theorem 3.1 for the disc). -/
theorem theorem4_4_ab {p : ℝ} (hp : 1 ≤ p) {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) :
    List.TFAE
      [∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞,
       ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞,
       ∃ u : ℂ → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict disc) ∧
         IsWeakLaplacian disc u (weightedMeasure ν)] := by
  sorry

/-! ## §3 (a) ⟺ (e) -/

/-- **(e) ⇒ (a), pointwise**: `ν_λ(z) ≤ 81 ν̃(z)` for `λ ≤ 1`. -/
theorem bergmanRatio_le_berezin {lam : ℝ} (hlam : lam ≤ 1) (ν : Measure ℂ) {z : ℂ}
    (hz : z ∈ disc) : bergmanRatio ν lam z ≤ 81 * berezin ν z := by
  sorry

/-- **(e) ⇒ (a)** for every `p ≥ 0` (in particular `p = 1`, where (a) ⇏ (e)): integrate
`bergmanRatio_le_berezin`. -/
theorem theorem4_4_ea {p : ℝ} (hp : 0 ≤ p) {ν : Measure ℂ}
    (he : ∫⁻ z in disc, berezin ν z ^ p < ∞) :
    ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞ := by
  sorry

/-- **(a) ⇒ (e), pointwise**: `ν̃(z) ≤ 4 ∫_𝔻 (1 − |ζ|²)²/|1 − ζ̄ z|² dμ_ν(ζ)` (the `u₂` of
Theorem 4.2 for `μ_ν`). -/
theorem berezin_le_u2 (ν : Measure ℂ) {z : ℂ} (hz : z ∈ disc) :
    berezin ν z ≤ 4 * ∫⁻ ζ in disc,
      ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂(weightedMeasure ν) := by
  sorry

/-- **Theorem 4.4, (a) ⟺ (e)**, `1 < p < ∞`. -/
theorem theorem4_4_ae {p : ℝ} (hp : 1 < p) {ν : Measure ℂ} :
    (∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞) ↔
      ∫⁻ z in disc, berezin ν z ^ p < ∞ := by
  sorry

/-! ## §4 (a) ⇒ (c) -/

/-- **Sub-mean value property** of `|f|` for `f` holomorphic on `𝔻`:
`π R² |f(w)| ≤ ∫_{D(w, R)} |f|` when `D(w, R) ⊆ 𝔻`. -/
theorem enorm_le_setLIntegral_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disc) {w : ℂ} {R : ℝ}
    (hR : 0 < R) (hball : ball w R ⊆ disc) :
    ENNReal.ofReal (Real.pi * R ^ 2) * ‖f w‖ₑ ≤ ∫⁻ z in ball w R, ‖f z‖ₑ := by
  sorry

/-- **The Carleson step**: `∫_𝔻 |f| dν ≤ (1 + 2λ)²/(πλ²) ∫_𝔻 |f| ν_λ dA` for `f` holomorphic on
`𝔻`, `λ ∈ (0, 1)`. -/
theorem lintegral_enorm_le_bergmanRatio {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f disc) :
    ∫⁻ w in disc, ‖f w‖ₑ ∂ν ≤ ENNReal.ofReal ((1 + 2 * lam) ^ 2 / (Real.pi * lam ^ 2)) *
      ∫⁻ z in disc, ‖f z‖ₑ * bergmanRatio ν lam z := by
  sorry

/-- `∫_𝔻 ν_λ dA ≤ π(1 + λ)²λ²/(1 − λ)² · ν(𝔻)`, `λ ∈ (0, 1)`: (a) holds for `p = 1` whenever
`ν(𝔻) < ∞`. -/
theorem lintegral_bergmanRatio_le {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (ν : Measure ℂ) :
    ∫⁻ z in disc, bergmanRatio ν lam z ≤
      ENNReal.ofReal (Real.pi * (1 + lam) ^ 2 * lam ^ 2 / (1 - lam) ^ 2) * ν disc := by
  sorry

/-- (a) forces `ν(𝔻) < ∞`: `πλ²/(1 + 2λ)² ν(𝔻) ≤ ∫_𝔻 ν_λ dA` and Hölder. -/
theorem measure_disc_lt_top_of_bergmanRatio {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ}
    (hp : 1 ≤ p) {ν : Measure ℂ} (h : ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞) :
    ν disc < ∞ := by
  sorry

/-- **Theorem 4.4, (a) ⇒ (c)**, `1 ≤ p < ∞`, `q` the conjugate exponent (`q = ∞` for `p = 1`):
`ν` is a Carleson measure for the Bergman space `L^q_a(𝔻)`. -/
theorem theorem4_4_ac {p : ℝ} {ν : Measure ℂ} {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (ha : ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞) :
    ∃ C : ℝ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f disc →
      ∫⁻ z in disc, ‖f z‖ₑ ∂ν ≤ ENNReal.ofReal C * eLpNorm f q (volume.restrict disc) := by
  sorry

/-! ## §5 (a) ⇏ (e) for `p = 1` -/

/-- The counterexample `ν = ∑_k 2^{−k} δ_{ρ_k}`, `ρ_k = 1 − e^{−2^k}/2`. -/
def berezinCounterexample : Measure ℂ :=
  Measure.sum fun k : ℕ ↦
    ((2 : ℝ≥0∞)⁻¹ ^ k) • Measure.dirac (((1 - Real.exp (-(2 : ℝ) ^ k) / 2 : ℝ)) : ℂ)

/-- `∫_𝔻 (1 − |z|²)²/|1 − zρ|⁴ dA(z) ≥ (2/81) log(1/(2(1 − ρ)))` for `ρ < 1`
(trivial for `ρ < 1/2`; otherwise integrate over `{x + iy : 1/2 < x < ρ, |y| < 1 − x}`). -/
theorem lintegral_berezinKernel_ge {ρ : ℝ} (hρ : ρ < 1) :
    ENNReal.ofReal (2 / 81 * Real.log (1 / (2 * (1 - ρ)))) ≤
      ∫⁻ z in disc, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2 / ‖1 - z * (ρ : ℂ)‖ ^ 4) := by
  sorry

/-- The counterexample is a finite measure carried by `𝔻`. -/
theorem isFiniteMeasure_berezinCounterexample : IsFiniteMeasure berezinCounterexample := by
  sorry

theorem berezinCounterexample_compl_disc : berezinCounterexample discᶜ = 0 := by
  sorry

/-- Its Berezin symbol is not integrable. -/
theorem lintegral_berezin_berezinCounterexample :
    ∫⁻ z in disc, berezin berezinCounterexample z = ∞ := by
  sorry

end Disc

/-- **(a) ⇏ (e) for `p = 1`** (README §1, `fixed/SOURCE_DIFFERENCES.md` E-02): there is a finite
measure `ν` on `𝔻` satisfying (a) for every `λ`, (b) and (c) with `p = 1` (`q = ∞`), whose
Berezin symbol `ν̃` is not in `L¹(𝔻)`. -/
theorem theorem4_4_e_one_counterexample :
    ∃ ν : Measure ℂ, IsFiniteMeasure ν ∧ ν discᶜ = 0 ∧
      (∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
          ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2) < ∞) ∧
      (∃ u : ℂ → ℝ, MemLp u 1 (volume.restrict disc) ∧
        IsWeakLaplacian disc u
          ((ν.restrict disc).withDensity fun z ↦ (ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2))⁻¹)) ∧
      (∃ C : ℝ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f disc →
        ∫⁻ z in disc, ‖f z‖ₑ ∂ν ≤ ENNReal.ofReal C * eLpNorm f ⊤ (volume.restrict disc)) ∧
      ∫⁻ z in disc, berezin ν z = ∞ := by
  sorry

/-- **Theorem 4.4** (p. 585), in the corrected form (README §1). Let `ν` be a positive measure on
`𝔻`, finite on compact subsets of `𝔻`, and `1 ≤ p < ∞`. Write
`(a_λ)`: `z ↦ (1 − |z|)^{−2} ν(D(z, λ(1 − |z|)))` belongs to `L^p(𝔻)`. Then
* `(a_λ)` for some `λ ∈ (0, 1)`, `(a_λ)` for all `λ ∈ (0, 1)`, and (b) "there is `u ∈ L^p(𝔻)`
  with `(1 − |z|²)² Δu = ν`" are equivalent;
* (e) `ν̃ ∈ L^p(𝔻)` implies them, and for `1 < p` they are equivalent to (e) (for `p = 1`,
  (a) ⇏ (e): `theorem4_4_e_one_counterexample`);
* they imply (c): `ν` is a Carleson measure for the Bergman space `L^q_a(𝔻)`,
  `1/p + 1/q = 1`. -/
theorem theorem4_4 {p : ℝ} (hp : 1 ≤ p) {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) :
    List.TFAE
        [∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
            (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞,
         ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
            (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞,
         ∃ u : ℂ → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict disc) ∧
           IsWeakLaplacian disc u
             ((ν.restrict disc).withDensity fun z ↦ (ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2))⁻¹)] ∧
      ((∫⁻ z in disc, berezin ν z ^ p < ∞) →
        ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
          (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞) ∧
      (1 < p →
        ((∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
            (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞) ↔
          ∫⁻ z in disc, berezin ν z ^ p < ∞)) ∧
      ∀ q : ℝ≥0∞, (ENNReal.ofReal p).HolderConjugate q →
        (∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
            (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞) →
          ∃ C : ℝ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f disc →
            ∫⁻ z in disc, ‖f z‖ₑ ∂ν ≤ ENNReal.ofReal C * eLpNorm f q (volume.restrict disc) := by
  sorry

end BrOC
