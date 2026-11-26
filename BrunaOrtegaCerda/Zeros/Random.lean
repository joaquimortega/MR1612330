/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Zeros.Theorem51

/-!
# Theorem 5.2: random zeros (M16, §§5.1–5.2, pp. 588–589)

See `blueprint/M16_Theorem52.md`.

* `BrOC.theorem5_2`: if the radii `r_n` satisfy (7) and the arguments `θ_n` are independent and
  uniform on `[0, 2π]`, then almost surely `r_n e^{iθ_n}` is the zero sequence of some `f ∈ 𝒜_p(𝔻)`.
* `BrOC.radialCondition_iff_exists_memA`, `BrOC.radialCondition_iff_exists_memB` (end of §5.1,
  p. 588): (7) is the exact condition on the radii of a zero sequence of `𝒜_p` (or `ℬ_p`).

Route (blueprint §0): the counts `n_{kj}(w)` are sums over the finite set of indices `n` with
`r_n` in the `k`-th annulus of independent indicators of probability exactly `2^{−k}`; a
moment-generating-function bound gives `E n_{kj}^p ≤ C_p (1 + (2^{−k} N_k)^p)`, so
`E Σ_k 2^{−2k} Σ_j n_{kj}^p ≤ C_p (2 + Σ_k 2^{−(p+1)k} N_k^p) < ∞`, and Theorem 5.1 (`theorem5_1_A`,
M15) applies almost surely.  The M15 facts used by the proofs (`theorem5_1_A`, `theorem5_1_W`,
`MemA.memB`, `MemB.memW`, `IsZeroSeqOf.finite_norm_le`) are listed in the blueprint ("Depends on").
-/

open MeasureTheory Metric Set Filter Complex ProbabilityTheory
open scoped ENNReal NNReal Topology

noncomputable section

namespace BrOC

namespace RandomZeros

/-! ## The random sequence and the angular sets -/

/-- The sequence `n ↦ r_n e^{i φ_n}`. -/
def polarSeq (r φ : ℕ → ℝ) (n : ℕ) : ℂ :=
  (r n : ℂ) * exp (φ n * I)

/-- The angular part of the dyadic region `T_{kj}`: the reals `θ` whose representative modulo
`2π` in `(0, 2π]` lies in `((j − 1) 2^{1−k} π, j 2^{1−k} π]`. -/
def arcSet (k j : ℕ) : Set ℝ :=
  {θ | toIocMod Real.two_pi_pos 0 θ ∈
    Ioc (((j : ℝ) - 1) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi) ((j : ℝ) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi)}

/-- `toIocMod` is measurable (it is `b ↦ b + ⌊(a + p − b)/p⌋ p`). -/
theorem measurable_toIocMod {p : ℝ} (hp : 0 < p) (a : ℝ) : Measurable (toIocMod hp a) := by
  sorry

theorem measurableSet_arcSet (k j : ℕ) : MeasurableSet (arcSet k j) := by
  sorry

/-- For `ρ > 0`, the argument in `(0, 2π]` of `ρ e^{iθ}` is `θ` reduced modulo `2π` into
`(0, 2π]`. -/
theorem arg02pi_ofReal_mul_exp {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    arg02pi ((ρ : ℂ) * exp (θ * I)) = toIocMod Real.two_pi_pos 0 θ := by
  sorry

/-- `ρ e^{iθ} ∈ T_{kj}` iff `ρ` is in the `k`-th annulus and `θ` in the `j`-th arc. -/
theorem ofReal_mul_exp_mem_dyadicRegion_iff {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) (k j : ℕ) :
    (ρ : ℂ) * exp (θ * I) ∈ dyadicRegion k j ↔ (ρ : ℂ) ∈ dyadicAnnulus k ∧ θ ∈ arcSet k j := by
  sorry

/-- `|[0, 2π] ∩ arc_{kj}| = 2π · 2^{−k}` for `1 ≤ j ≤ 2^k` (the arc is `((j−1)h, jh]` up to the
point `0`, which is identified with `2π`). -/
theorem volume_Icc_inter_arcSet {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ 2 ^ k) :
    volume (Icc 0 (2 * Real.pi) ∩ arcSet k j) = ENNReal.ofReal (2 * Real.pi * (2 : ℝ)⁻¹ ^ k) := by
  sorry

/-- **`P(θ ∈ arc_{kj}) = 2^{−k}` exactly** for `θ` uniform on `[0, 2π]`, `1 ≤ j ≤ 2^k`. -/
theorem measure_preimage_arcSet {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {θ : Ω' → ℝ}
    (hθ : MeasureTheory.pdf.IsUniform θ (Icc 0 (2 * Real.pi)) P) {k j : ℕ} (hj1 : 1 ≤ j)
    (hjk : j ≤ 2 ^ k) : P (θ ⁻¹' arcSet k j) = (2 : ℝ≥0∞)⁻¹ ^ k := by
  sorry

/-! ## The moment bound -/

/-- `y^p ≤ (1 + ⌈p⌉!) e^y` for `y ≥ 0`, `p ≥ 0`. -/
theorem rpow_le_mul_exp {p : ℝ} (hp : 0 ≤ p) {y : ℝ} (hy : 0 ≤ y) :
    y ^ p ≤ (1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp y := by
  sorry

/-- The moment generating function of a `{0, 1}`-valued random variable `X`:
`E e^{tX} = 1 + E X (e^t − 1) ≤ exp(E X (e^t − 1))`. -/
theorem mgf_le_of_zero_or_one {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    [IsProbabilityMeasure P] {X : Ω' → ℝ} (hX : AEMeasurable X P)
    (h01 : ∀ w, X w = 0 ∨ X w = 1) (t : ℝ) :
    mgf X P t ≤ Real.exp ((∫ w, X w ∂P) * (Real.exp t - 1)) := by
  sorry

/-- The moment generating function of a sum of independent `{0, 1}`-valued random variables:
`E e^{t Σ X_i} = Π E e^{t X_i} ≤ exp(m (e^t − 1))`, `m = Σ E X_i`. -/
theorem mgf_sum_le {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {ι : Type*}
    {X : ι → Ω' → ℝ} (hind : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (h01 : ∀ i w, X i w = 0 ∨ X i w = 1) (s : Finset ι) (t : ℝ) :
    mgf (fun w ↦ ∑ i ∈ s, X i w) P t ≤
      Real.exp ((∑ i ∈ s, ∫ w, X i w ∂P) * (Real.exp t - 1)) := by
  sorry

/-- **Moment bound for sums of independent indicators** (replaces "`E(n^p) ≲ Σ_{l=1}^p m^l`" of
p. 588, which is meaningless for non-integer `p`, NOTEBOOK N16-1): if `X_i` are independent
`{0, 1}`-valued random variables and `m = Σ_{i ∈ s} E X_i`, then for `p ≥ 0`
`E (Σ_{i ∈ s} X_i)^p ≤ (1 + ⌈p⌉!) e² (1 + m^p)`. -/
theorem lintegral_rpow_sum_le {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {p : ℝ}
    (hp : 0 ≤ p) {ι : Type*} {X : ι → Ω' → ℝ} (hind : iIndepFun X P)
    (hmeas : ∀ i, AEMeasurable (X i) P) (h01 : ∀ i w, X i w = 0 ∨ X i w = 1) (s : Finset ι) :
    ∫⁻ w, ENNReal.ofReal ((∑ i ∈ s, X i w) ^ p) ∂P ≤
      ENNReal.ofReal ((1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp 2 *
        (1 + (∑ i ∈ s, ∫ w, X i w ∂P) ^ p)) := by
  sorry

/-! ## The dyadic counts of the random sequence -/

/-- The indices whose radius lies in a fixed dyadic annulus form a finite set. -/
theorem finite_setOf_mem_dyadicAnnulus {r : ℕ → ℝ} (hfin : ∀ s < 1, {n | r n ≤ s}.Finite)
    (k : ℕ) : {n | (r n : ℂ) ∈ dyadicAnnulus k}.Finite := by
  sorry

/-- `N_k` of the radii is the cardinality of the index set of the `k`-th annulus. -/
theorem annulusCount_eq_card {r : ℕ → ℝ} {k : ℕ} {F : Finset ℕ}
    (hF : ∀ n, n ∈ F ↔ (r n : ℂ) ∈ dyadicAnnulus k) :
    annulusCount (fun n ↦ (r n : ℂ)) k = (F.card : ℝ≥0∞) := by
  sorry

open Classical in
/-- `n_{kj}` of `r_n e^{iφ_n}` counts the indices of the `k`-th annulus whose angle lies in the
`j`-th arc. -/
theorem dyadicCount_polarSeq_eq_card {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) {k : ℕ} {F : Finset ℕ}
    (hF : ∀ n, n ∈ F ↔ (r n : ℂ) ∈ dyadicAnnulus k) (φ : ℕ → ℝ) (j : ℕ) :
    dyadicCount (polarSeq r φ) k j = ((F.filter fun n ↦ φ n ∈ arcSet k j).card : ℝ≥0∞) := by
  sorry

/-- `w ↦ n_{kj}(w)` is a.e.-measurable. -/
theorem aemeasurable_dyadicCount {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {r : ℕ → ℝ}
    (hr0 : ∀ n, 0 ≤ r n) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite) {θ : ℕ → Ω' → ℝ}
    (hθ : ∀ n, AEMeasurable (θ n) P) (k j : ℕ) :
    AEMeasurable (fun w ↦ dyadicCount (polarSeq r fun n ↦ θ n w) k j) P := by
  sorry

/-- **`E n_{kj}^p ≤ C_p (1 + (2^{−k} N_k)^p)`** (`n_{kj}` has law `B(N_k, 2^{−k})`, p. 588). -/
theorem lintegral_dyadicCount_rpow_le {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {p : ℝ}
    (hp : 0 ≤ p) {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) {θ : ℕ → Ω' → ℝ} (hind : iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) {k j : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ 2 ^ k) {F : Finset ℕ}
    (hF : ∀ n, n ∈ F ↔ (r n : ℂ) ∈ dyadicAnnulus k) :
    ∫⁻ w, dyadicCount (polarSeq r fun n ↦ θ n w) k j ^ p ∂P ≤
      ENNReal.ofReal ((1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp 2) *
        (1 + ((2 : ℝ≥0∞)⁻¹ ^ k * F.card) ^ p) := by
  sorry

/-- One generation: `E[2^{−2k} Σ_j n_{kj}^p] ≤ C_p (2^{−k} + 2^{−(p+1)k} N_k^p)`. -/
theorem lintegral_dyadicTerm_le {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {p : ℝ}
    (hp : 0 ≤ p) {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) {θ : ℕ → Ω' → ℝ} (hind : iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) (k : ℕ)
    {F : Finset ℕ} (hF : ∀ n, n ∈ F ↔ (r n : ℂ) ∈ dyadicAnnulus k) :
    ∫⁻ w, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount (polarSeq r fun n ↦ θ n w) k j ^ p ∂P ≤
      ENNReal.ofReal ((1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp 2) *
        ((2 : ℝ≥0∞)⁻¹ ^ k + ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p + 1) * (F.card : ℝ≥0∞) ^ p) := by
  sorry

/-- **`E X < ∞`** for `X(w) = Σ_k 2^{−2k} Σ_j n_{kj}(w)^p` (proof of Theorem 5.2, p. 588). -/
theorem lintegral_dyadicSum_lt_top {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {p : ℝ}
    (hp : 0 ≤ p) {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite)
    (h7 : RadialCondition p (fun n ↦ (r n : ℂ))) {θ : ℕ → Ω' → ℝ} (hind : iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) :
    ∫⁻ w, ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
      ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount (polarSeq r fun n ↦ θ n w) k j ^ p ∂P < ∞ := by
  sorry

/-- Almost surely the random sequence satisfies the dyadic condition (6). -/
theorem ae_dyadicCondition {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {p : ℝ}
    (hp : 0 ≤ p) {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite)
    (h7 : RadialCondition p (fun n ↦ (r n : ℂ))) {θ : ℕ → Ω' → ℝ} (hind : iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) :
    ∀ᵐ w ∂P, DyadicCondition p (polarSeq r fun n ↦ θ n w) := by
  sorry

/-- The random sequence lies in `𝔻`. -/
theorem polarSeq_mem_disc {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1) (φ : ℕ → ℝ)
    (n : ℕ) : polarSeq r φ n ∈ disc := by
  sorry

/-- The random sequence has no accumulation point in `𝔻` (hypothesis `hfin` of
`theorem5_1_A`). -/
theorem finite_norm_polarSeq_le {r : ℕ → ℝ} (hfin : ∀ s < 1, {n | r n ≤ s}.Finite)
    (φ : ℕ → ℝ) :
    ∀ s < 1, {n | ‖polarSeq r φ n‖ ≤ s}.Finite := by
  sorry

end RandomZeros

open RandomZeros in
/-- **Theorem 5.2** (p. 588). Let `r_n ∈ [0, 1)` be radii with no accumulation point in `[0, 1)`
satisfying (7), and let `θ_n` be independent random variables, uniformly distributed on
`[0, 2π]`. Then almost surely `Z(w) = (r_n e^{iθ_n(w)})_n` is the zero sequence of a function of
`𝒜_p(𝔻)`.  (The paper's "increasing" is not needed.  No `[IsProbabilityMeasure P]` is assumed:
it follows from `hind`.) -/
theorem theorem5_2 {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω')
    {p : ℝ} (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hfin : ∀ s < 1, {n | r n ≤ s}.Finite) (h7 : RadialCondition p (fun n ↦ (r n : ℂ)))
    (θ : ℕ → Ω' → ℝ) (hind : ProbabilityTheory.iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) :
    ∀ᵐ w ∂P, ∃ f : ℂ → ℂ, MemA p f ∧
      IsZeroSeqOf f (fun n ↦ (r n : ℂ) * Complex.exp (θ n w * Complex.I)) := by
  sorry

/-! ## (7) is the exact condition on the radii (end of §5.1, p. 588) -/

namespace RandomZeros

/-- (7) only depends on the moduli of the points. -/
theorem radialCondition_congr_norm {ι : Type*} {p : ℝ} {a b : ι → ℂ}
    (h : ∀ i, ‖a i‖ = ‖b i‖) : RadialCondition p a ↔ RadialCondition p b := by
  sorry

/-- The uniform probability on `[0, 2π]`. -/
def uniformAngle : Measure ℝ :=
  ProbabilityTheory.cond volume (Icc 0 (2 * Real.pi))

instance isProbabilityMeasure_uniformAngle : IsProbabilityMeasure uniformAngle := by
  sorry

/-- The coordinates of `(ℕ → ℝ, ⊗ uniformAngle)` are independent. -/
theorem iIndepFun_eval_infinitePi :
    iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) (Measure.infinitePi fun _ : ℕ ↦ uniformAngle) := by
  sorry

/-- The coordinates of `(ℕ → ℝ, ⊗ uniformAngle)` are uniform on `[0, 2π]`. -/
theorem isUniform_eval_infinitePi (n : ℕ) :
    MeasureTheory.pdf.IsUniform (fun ω : ℕ → ℝ ↦ ω n) (Icc 0 (2 * Real.pi))
      (Measure.infinitePi fun _ : ℕ ↦ uniformAngle) := by
  sorry

/-- Sufficiency of (7) for the radii, from `theorem5_2` on the product space. -/
theorem exists_memA_of_radialCondition {p : ℝ} (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n)
    (hr1 : ∀ n, r n < 1) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite)
    (h7 : RadialCondition p (fun n ↦ (r n : ℂ))) :
    ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ = r n) ∧ ∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a := by
  sorry

end RandomZeros

/-- **(7) is the necessary and sufficient condition on the radii for `𝒜_p`** (p. 588): there are
points `a_n` with `|a_n| = r_n` forming the zero sequence of some `f ∈ 𝒜_p(𝔻)` iff the radii
satisfy (7). -/
theorem radialCondition_iff_exists_memA {p : ℝ} (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n)
    (hr1 : ∀ n, r n < 1) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite) :
    RadialCondition p (fun n ↦ (r n : ℂ)) ↔
      ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ = r n) ∧ ∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a := by
  sorry

/-- **(7) is the necessary and sufficient condition on the radii for `ℬ_p`** (p. 588). -/
theorem radialCondition_iff_exists_memB {p : ℝ} (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n)
    (hr1 : ∀ n, r n < 1) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite) :
    RadialCondition p (fun n ↦ (r n : ℂ)) ↔
      ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ = r n) ∧ ∃ f : ℂ → ℂ, MemB p f ∧ IsZeroSeqOf f a := by
  sorry

end BrOC
