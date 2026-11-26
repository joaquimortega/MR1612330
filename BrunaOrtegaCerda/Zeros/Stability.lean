/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Dyadic
import OrtegaCerdaMultipliers.Foundations.DiscGeometry

/-!
# §5.3: the dyadic condition under subsequences and pseudo-hyperbolic perturbations (M17, p. 589)

See `blueprint/M17_Theorem53.md`, §§1–4.  This file does not import M15, so that M14–M16 could use
it; the two claims of §5.3 that need Theorem 5.1 (`BrOC.zeroSeq_A_subtype`,
`BrOC.zeroSeq_A_hyperbolic`) are stated in `Zeros/Theorem53.lean`.

* `BrOC.DyadicCondition.subtype`, `BrOC.RadialCondition.subtype`: (6) and (7) pass to subsequences.
* `BrOC.DyadicCondition.of_pseudoHyp_lt`: (6) is hyperbolically stable.  The geometric input is
  that a pseudo-hyperbolic `δ`-neighbourhood of a dyadic region `T_{kj}` meets at most `M(δ)` dyadic
  regions `T_{k'j'}`, all with `|k − k'| < K(δ)` (`exists_index_gap`, `exists_card_nearSet_le`; the
  dyadic geometry itself is M14's, `Disc/Dyadic.lean`); the transfer of (6) is then the abstract
  counting lemma `tsum_mul_rpow_le_of_le_sum`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology ComplexConjugate

noncomputable section

namespace BrOC

namespace Stab

/-! ## The dyadic condition as a sum over index pairs -/

/-- The weight of condition (6) on index pairs `(k, j)`: `2^{−2k}` if `1 ≤ j ≤ 2^k`, else `0`. -/
def dyadicWeight (x : ℕ × ℕ) : ℝ≥0∞ :=
  if 1 ≤ x.2 ∧ x.2 ≤ 2 ^ x.1 then (2 : ℝ≥0∞)⁻¹ ^ (2 * x.1) else 0

/-- (6) as one sum over `ℕ × ℕ`. -/
theorem dyadicCondition_iff_tsum {ι : Type*} {p : ℝ} {a : ι → ℂ} :
    DyadicCondition p a ↔ ∑' x : ℕ × ℕ, dyadicWeight x * dyadicCount a x.1 x.2 ^ p < ∞ := by
  sorry

/-- Each `n_{kj}` is finite when the sequence has no accumulation point in `𝔻`. -/
theorem dyadicCount_lt_top {ι : Type*} {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite)
    (k j : ℕ) : dyadicCount a k j < ∞ := by
  sorry

/-! ## Subsequences -/

theorem dyadicCount_subtype_le {ι : Type*} (a : ι → ℂ) (s : Set ι) (k j : ℕ) :
    dyadicCount (fun i : s ↦ a i) k j ≤ dyadicCount a k j := by
  sorry

theorem annulusCount_subtype_le {ι : Type*} (a : ι → ℂ) (s : Set ι) (k : ℕ) :
    annulusCount (fun i : s ↦ a i) k ≤ annulusCount a k := by
  sorry

end Stab

/-- (6) passes to subsequences. -/
theorem DyadicCondition.subtype {ι : Type*} {p : ℝ} (hp : 0 ≤ p) {a : ι → ℂ}
    (h : DyadicCondition p a) (s : Set ι) : DyadicCondition p (fun i : s ↦ a i) := by
  sorry

/-- (7) passes to subsequences. -/
theorem RadialCondition.subtype {ι : Type*} {p : ℝ} (hp : 0 ≤ p) {a : ι → ℂ}
    (h : RadialCondition p a) (s : Set ι) : RadialCondition p (fun i : s ↦ a i) := by
  sorry

namespace Stab

/-! ## Geometry of the dyadic regions under pseudo-hyperbolic perturbation -/

/-- **Radial comparability** on pseudo-hyperbolic discs: `ρ(z, w) < δ < 1` implies
`(1 − δ)/4 · (1 − |z|) ≤ 1 − |w|` (from `OC.one_sub_normSq_comparable`). -/
theorem one_sub_norm_le_of_pseudoHyp_lt {z w : ℂ} (hz : z ∈ disc) (hw : w ∈ disc) {δ : ℝ}
    (hδ : δ < 1) (h : OC.pseudoHyp z w < δ) : (1 - δ) / 4 * (1 - ‖z‖) ≤ 1 - ‖w‖ := by
  sorry

/-- **Euclidean size** of pseudo-hyperbolic discs: `ρ(z, w) < δ < 1` implies
`|w − z| < 2/(1 − δ) · (1 − |z|)` (from `OC.pseudoBall_subset_ball`). -/
theorem norm_sub_lt_of_pseudoHyp_lt {z w : ℂ} (hz : z ∈ disc) (hw : w ∈ disc) {δ : ℝ}
    (hδ : δ < 1) (h : OC.pseudoHyp z w < δ) : ‖w - z‖ < 2 / (1 - δ) * (1 - ‖z‖) := by
  sorry

/-- Unit vectors: `|w/|w| − z/|z|| ≤ 2|w − z|/|z|`. -/
theorem norm_div_norm_sub_div_norm_le {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ‖w / (‖w‖ : ℂ) - z / (‖z‖ : ℂ)‖ ≤ 2 * ‖w - z‖ / ‖z‖ := by
  sorry

/-- **Chord and arc**: some representative of `B − A` modulo `2π` has absolute value at most
`(π/2) |e^{iB} − e^{iA}|`. -/
theorem exists_int_abs_sub_le (A B : ℝ) :
    ∃ m : ℤ, |B - A - 2 * Real.pi * m| ≤ Real.pi / 2 * ‖exp (B * I) - exp (A * I)‖ := by
  sorry

/-- **Angles of nearby points**: for `z, w ≠ 0` some representative of
`arg₀₂π w − arg₀₂π z` modulo `2π` is at most `π |w − z|/|z|` (2.2, 2.7, 2.8). -/
theorem exists_int_abs_arg02pi_sub_le {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ∃ m : ℤ, |arg02pi w - arg02pi z - 2 * Real.pi * m| ≤ Real.pi * ‖w - z‖ / ‖z‖ := by
  sorry

/-- **Counting arcs**: at most `2η/h + 2` of the intervals `((j − 1)h, jh]` meet
`[c − η, c + η]`. -/
theorem card_le_of_forall_exists_mem_Ioc {t : Finset ℕ} {h c η : ℝ} (hh : 0 < h) (hη : 0 ≤ η)
    (ht : ∀ j ∈ t, ∃ β ∈ Ioc (((j : ℝ) - 1) * h) (j * h), |β - c| ≤ η) :
    (t.card : ℝ) ≤ 2 * η / h + 2 := by
  sorry

/-! ## Near dyadic regions -/

/-- Two index pairs are `δ`-near if their dyadic regions contain points at pseudo-hyperbolic
distance `< δ`. -/
def IsNear (δ : ℝ) (x y : ℕ × ℕ) : Prop :=
  ∃ z ∈ dyadicRegion x.1 x.2, ∃ w ∈ dyadicRegion y.1 y.2, OC.pseudoHyp z w < δ

theorem IsNear.symm {δ : ℝ} {x y : ℕ × ℕ} (h : IsNear δ x y) : IsNear δ y x := by
  sorry

theorem IsNear.mono {δ δ' : ℝ} (hδ : δ ≤ δ') {x y : ℕ × ℕ} (h : IsNear δ x y) :
    IsNear δ' x y := by
  sorry

/-- A `δ`-near pair is a pair of nonempty regions: `1 ≤ y.2 ≤ 2^{y.1}`. -/
theorem IsNear.index_mem {δ : ℝ} {x y : ℕ × ℕ} (h : IsNear δ x y) : 1 ≤ y.2 ∧ y.2 ≤ 2 ^ y.1 := by
  sorry

open Classical in
/-- The index pairs `δ`-near `x`, within the box `k' ≤ k + K`, `j' ≤ 2^{k+K}`. -/
def nearSet (δ : ℝ) (K : ℕ) (x : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (x.1 + K + 1)) ×ˢ (Finset.range (2 ^ (x.1 + K) + 1))).filter (IsNear δ x)

/-- **Radial index gap**: near regions have generations `k' < k + K(δ)`. -/
theorem exists_index_gap {δ : ℝ} (hδ : δ < 1) :
    ∃ K : ℕ, ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K := by
  sorry

/-- With the gap `K`, every pair near `x` lies in `nearSet δ K x`. -/
theorem mem_nearSet_of_isNear {δ : ℝ} {K : ℕ} (hK : ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K)
    {x y : ℕ × ℕ} (h : IsNear δ x y) : y ∈ nearSet δ K x := by
  sorry

open Classical in
/-- **Angular count, fine generations** (`2^k > 16/(1 − δ)`): at most
`3 (2^K (1 + 4/(1 − δ)) + 2)` indices `j'` give a region `T_{k'j'}` near `T_{kj}`. -/
theorem card_filter_isNear_le_of_lt {δ : ℝ} (hδ : δ < 1) {K : ℕ}
    (hK : ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K) {k : ℕ} (hk : 16 / (1 - δ) < 2 ^ k)
    (j k' : ℕ) (t : Finset ℕ) :
    ((t.filter fun j' ↦ IsNear δ (k, j) (k', j')).card : ℝ) ≤
      3 * (2 ^ K * (1 + 4 / (1 - δ)) + 2) := by
  sorry

open Classical in
/-- **Angular count**: for fixed `(k, j)` and `k'`, at most `A(δ)` indices `j'` give a region
`T_{k'j'}` near `T_{kj}`. -/
theorem exists_card_filter_isNear_le {δ : ℝ} (hδ : δ < 1) {K : ℕ}
    (hK : ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K) :
    ∃ A : ℕ, ∀ (k j k' : ℕ) (t : Finset ℕ),
      (t.filter fun j' ↦ IsNear δ (k, j) (k', j')).card ≤ A := by
  sorry

/-- **A `δ`-neighbourhood of a dyadic region meets boundedly many dyadic regions.** -/
theorem exists_card_nearSet_le {δ : ℝ} (hδ : δ < 1) {K : ℕ}
    (hK : ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K) :
    ∃ M : ℕ, ∀ x : ℕ × ℕ, (nearSet δ K x).card ≤ M := by
  sorry

/-! ## Transfer of the dyadic condition -/

/-- **Abstract transfer lemma.** Let `f x ≤ Σ_{y ∈ N x} g y` where `w₁ x ≠ 0`, with `#N x ≤ M`,
`N` symmetric on the support of `w₁`, and `w₁ x ≤ C w₂ y` for `y ∈ N x`. Then
`Σ w₁ f^p ≤ M^{p−1} M C Σ w₂ g^p` (`p ≥ 1`). -/
theorem tsum_mul_rpow_le_of_le_sum {α : Type*} {p : ℝ} (hp : 1 ≤ p) {w₁ w₂ f g : α → ℝ≥0∞}
    {N : α → Finset α} {M : ℕ} {C : ℝ≥0∞} (hcard : ∀ x, (N x).card ≤ M)
    (hsymm : ∀ x y, w₁ x ≠ 0 → y ∈ N x → x ∈ N y)
    (hw : ∀ x y, w₁ x ≠ 0 → y ∈ N x → w₁ x ≤ C * w₂ y)
    (hfg : ∀ x, w₁ x ≠ 0 → f x ≤ ∑ y ∈ N x, g y) :
    ∑' x, w₁ x * f x ^ p ≤ (M : ℝ≥0∞) ^ (p - 1) * M * C * ∑' y, w₂ y * g y ^ p := by
  sorry

/-- For generations `k ≥ k₀` (with `δ ≤ 1 − 2^{−k₀}`) each point `b_i ∈ T_{kj}` has its partner
`a_i` in a region near `T_{kj}`: `n_{kj}(b) ≤ Σ_{y ∈ nearSet} n_y(a)`. -/
theorem dyadicCount_le_sum_nearSet {ι : Type*} {δ : ℝ} {K : ℕ}
    (hK : ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K) {a b : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hab : ∀ i, OC.pseudoHyp (b i) (a i) < δ) {k₀ : ℕ} (hk₀ : δ ≤ 1 - (2 : ℝ)⁻¹ ^ k₀)
    {x : ℕ × ℕ} (hx : k₀ ≤ x.1) :
    dyadicCount b x.1 x.2 ≤ ∑ y ∈ nearSet δ K x, dyadicCount a y.1 y.2 := by
  sorry

/-- The generations `k < k₀` contribute finitely to (6). -/
theorem tsum_dyadicWeight_low_lt_top {ι : Type*} {p : ℝ} (hp : 0 ≤ p) {b : ι → ℂ}
    (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite) (k₀ : ℕ) :
    ∑' x : ℕ × ℕ, (if x.1 < k₀ then dyadicWeight x else 0) * dyadicCount b x.1 x.2 ^ p < ∞ := by
  sorry

/-- Pseudo-hyperbolically close sequences: no accumulation point in `𝔻` passes from `a` to `b`. -/
theorem finite_norm_le_of_pseudoHyp_lt {ι : Type*} {δ : ℝ} (hδ : δ < 1) {a b : ι → ℂ}
    (ha : ∀ i, a i ∈ disc) (hb : ∀ i, b i ∈ disc) (hab : ∀ i, OC.pseudoHyp (a i) (b i) < δ)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite := by
  sorry

end Stab

/-- **(6) is hyperbolically stable.** -/
theorem DyadicCondition.of_pseudoHyp_lt {ι : Type*} {p : ℝ} (hp : 1 ≤ p) {δ : ℝ} (hδ : δ < 1)
    {a b : ι → ℂ} (ha : ∀ i, a i ∈ disc) (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite)
    (hab : ∀ i, OC.pseudoHyp (a i) (b i) < δ) (h : DyadicCondition p a) :
    DyadicCondition p b := by
  sorry

end BrOC
