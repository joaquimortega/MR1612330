/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Domain.Balls

/-!
# M05 — Integrability of `δ^{−s}` near the boundary

See `blueprint/M05_Domains.md`, §4.

For a domain with the uniform two-sided ball condition (in particular a bounded `C²` domain) and
`0 ≤ s < 1`,
`∫_{B(x, r) ∩ Ω} δ(y)^{−s} dy ≤ C r^{n−s}` for all `x ∈ E`, `r > 0`.
This is the estimate behind the Schur test with weights `δ^{−a}` used for Theorem 3.4 (M08); the
paper uses instead tubular coordinates and Hardy's inequality (p. 580).

Route: a packing argument (`HasUniformBalls.card_le_of_separated`: a `t`-separated subset of
`∂Ω ∩ B̄(x₀, r)` has `≲ (r/t)^{n−1}` points, because the disjoint balls `B(ξ − (kt/4)ν, t/8)`,
`1 ≤ k ≤ 4r/t`, along the inner normal segments fill `B(x₀, 3r)`), the tube estimate
`|{y ∈ B(x₀, r) ∩ Ω : δ(y) ≤ t}| ≲ t r^{n−1}`, and a dyadic decomposition in the values of `δ`.
Two dyadic corollaries (`lintegral_compl_ball_le_of_ball`, `lintegral_ball_le_of_ball`) give
the tail and kernel integrals used in the Schur test.
-/

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal Topology

@[expose] public noncomputable section

namespace BrOC

/-- A finite maximal `t`-separated subset of a compact set: its points are pairwise at distance
`≥ t` and the balls of radius `2t` around them cover the set. -/
theorem exists_finset_separated_cover {X : Type*} [MetricSpace X] {S : Set X} (hS : IsCompact S)
    {t : ℝ} (ht : 0 < t) :
    ∃ F : Finset X, ↑F ⊆ S ∧ (F : Set X).Pairwise (fun a b ↦ t ≤ dist a b) ∧
      S ⊆ ⋃ ξ ∈ F, ball ξ (2 * t) := by
  sorry

/-! ### Dyadic pointwise bounds and geometric sums -/

/-- Dyadic bound for small values: if `0 < d ≤ r` and `κ ≥ 0`, then
`d^{−κ} ≤ ∑ₖ (2^{−(k+1)} r)^{−κ} 1_{d ≤ 2^{−k} r}`. -/
theorem ofReal_rpow_neg_le_tsum_Iic {κ r d : ℝ} (hκ : 0 ≤ κ) (hd : 0 < d) (hdr : d ≤ r) :
    ENNReal.ofReal d ^ (-κ) ≤
      ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * r) ^ (-κ)) *
        (Set.Iic ((2 : ℝ)⁻¹ ^ k * r)).indicator (1 : ℝ → ℝ≥0∞) d := by
  sorry

/-- Dyadic bound for large values: if `0 < ρ ≤ d` and `γ ≥ 0`, then
`d^{−γ} ≤ ∑ₖ (2^k ρ)^{−γ} 1_{d < 2^{k+1} ρ}`. -/
theorem ofReal_rpow_neg_le_tsum_Iio {γ ρ d : ℝ} (hγ : 0 ≤ γ) (hρ : 0 < ρ) (hρd : ρ ≤ d) :
    ENNReal.ofReal d ^ (-γ) ≤
      ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-γ)) *
        (Set.Iio ((2 : ℝ) ^ (k + 1) * ρ)).indicator (1 : ℝ → ℝ≥0∞) d := by
  sorry

/-- The geometric series in `ℝ≥0∞`: `∑ₖ A qᵏ = A/(1 − q)` for `A ≥ 0`, `0 ≤ q < 1`. -/
theorem tsum_ofReal_mul_geometric {A q : ℝ} (hA : 0 ≤ A) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' k : ℕ, ENNReal.ofReal (A * q ^ k) = ENNReal.ofReal (A / (1 - q)) := by
  sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E}

/-- Balls on inner normal segments of different boundary points: if `y` lies in
`B(ξ − hν, ε)` and in `B(ξ' − h'ν', ε)` (normals with interior balls of radius `R`,
`ε ≤ h, h' ≤ R/4`), then `|ξ − ξ'| < 4ε`. -/
theorem HasUniformBalls.dist_lt_of_mem_ball_sub_smul {R : ℝ} (hΩo : IsOpen Ω)
    (hb : HasUniformBalls Ω R) {ξ ξ' ν ν' y : E} {h h' ε : ℝ} (hξ : ξ ∈ frontier Ω)
    (hξ' : ξ' ∈ frontier Ω) (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1) (hin : ball (ξ - R • ν) R ⊆ Ω)
    (hin' : ball (ξ' - R • ν') R ⊆ Ω) (hεh : ε ≤ h) (hεh' : ε ≤ h') (hhR : h ≤ R / 4)
    (hh'R : h' ≤ R / 4) (hy : y ∈ ball (ξ - h • ν) ε) (hy' : y ∈ ball (ξ' - h' • ν') ε) :
    dist ξ ξ' < 4 * ε := by
  sorry

/-- **Packing.** Under the uniform ball condition with radius `R`, if `0 < t ≤ r ≤ R/4`, a
`t`-separated finite subset of `∂Ω ∩ B̄(x₀, r)` has at most `24ⁿ (r/t)^{n−1}` points. -/
theorem HasUniformBalls.card_le_of_separated [Nontrivial E] {R : ℝ} (hΩo : IsOpen Ω)
    (hb : HasUniformBalls Ω R) {x₀ : E} {r t : ℝ} (ht : 0 < t) (htr : t ≤ r) (hrR : r ≤ R / 4)
    {F : Finset E} (hF : ↑F ⊆ frontier Ω ∩ closedBall x₀ r)
    (hsep : (F : Set E).Pairwise fun a b ↦ t ≤ dist a b) :
    (F.card : ℝ) ≤ 24 ^ finrank ℝ E * (r / t) ^ (finrank ℝ E - 1) := by
  sorry

variable [MeasurableSpace E] [BorelSpace E]

/-- **Tube estimate.** `|{y ∈ B(x₀, r) ∩ Ω : δ(y) ≤ t}| ≤ C t r^{n−1}` for `0 < t ≤ r ≤ R/8`. -/
theorem HasUniformBalls.volume_tube_le [Nontrivial E] {R : ℝ} (hΩo : IsOpen Ω) (hne : Ω ≠ univ)
    (hb : HasUniformBalls Ω R) :
    ∃ C : ℝ, ∀ (x₀ : E) (r t : ℝ), 0 < t → t ≤ r → r ≤ R / 8 →
      volume (ball x₀ r ∩ {y | y ∈ Ω ∧ bdist Ω y ≤ t}) ≤
        ENNReal.ofReal (C * t * r ^ (finrank ℝ E - 1)) := by
  sorry

/-- Boundary integrability on small balls (`r ≤ R/8`), from the tube estimate by a dyadic
decomposition in the values of `δ`. -/
theorem HasUniformBalls.lintegral_bdist_rpow_neg_le_of_le [Nontrivial E] {R : ℝ}
    (hΩo : IsOpen Ω) (hne : Ω ≠ univ) (hb : HasUniformBalls Ω R) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) :
    ∃ C : ℝ, ∀ (x₀ : E) (r : ℝ), 0 < r → r ≤ R / 8 →
      ∫⁻ y in ball x₀ r ∩ Ω, ENNReal.ofReal (bdist Ω y) ^ (-s) ≤
        ENNReal.ofReal (C * r ^ ((finrank ℝ E : ℝ) - s)) := by
  sorry

/-- **Boundary integrability** under the uniform ball condition: for `0 ≤ s < 1`,
`∫_{B(x₀, r) ∩ Ω} δ^{−s} ≤ C r^{n−s}` for all `x₀ ∈ E`, `r > 0`. -/
theorem HasUniformBalls.lintegral_bdist_rpow_neg_le [Nontrivial E] {R : ℝ} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hR : 0 < R) (hb : HasUniformBalls Ω R) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) :
    ∃ C : ℝ, ∀ (x₀ : E) (r : ℝ), 0 < r →
      ∫⁻ y in ball x₀ r ∩ Ω, ENNReal.ofReal (bdist Ω y) ^ (-s) ≤
        ENNReal.ofReal (C * r ^ ((finrank ℝ E : ℝ) - s)) := by
  sorry

/-- **Boundary integrability for `C²` domains**: for `0 ≤ s < 1` there is `C` with
`∫_{B(x₀, r) ∩ Ω} δ(y)^{−s} dy ≤ C r^{n−s}` for all `x₀ ∈ E`, `r > 0`. -/
theorem IsC2Domain.lintegral_bdist_rpow_neg_le [Nontrivial E] (hΩ : IsC2Domain Ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ C : ℝ, ∀ (x₀ : E) (r : ℝ), 0 < r →
      ∫⁻ y in ball x₀ r ∩ Ω, ENNReal.ofReal (bdist Ω y) ^ (-s) ≤
        ENNReal.ofReal (C * r ^ ((finrank ℝ E : ℝ) - s)) := by
  sorry

/-! ### Dyadic consequences (tail and kernel integrals for the Schur test) -/

/-- **Tail integral.** If `∫_{B(x, r) ∩ A} w ≤ C r^a` for all balls, `β > 0` and `a + β > 0`, then
`∫_{A ∖ B(x, ρ)} |x − y|^{−(a+β)} w(y) dy ≤ C' ρ^{−β}`. -/
theorem lintegral_compl_ball_le_of_ball {A : Set E} {w : E → ℝ≥0∞}
    (hw : AEMeasurable w (volume.restrict A)) {C a β : ℝ} (hβ : 0 < β) (haβ : 0 < a + β)
    (hball : ∀ (x : E) (r : ℝ), 0 < r → ∫⁻ y in ball x r ∩ A, w y ≤ ENNReal.ofReal (C * r ^ a)) :
    ∃ C' : ℝ, ∀ (x : E) (ρ : ℝ), 0 < ρ →
      ∫⁻ y in A \ ball x ρ, edist x y ^ (-(a + β)) * w y ≤ ENNReal.ofReal (C' * ρ ^ (-β)) := by
  sorry

/-- **Kernel integral on a ball.** If `∫_{B(x, r) ∩ A} w ≤ C r^a` for all balls and `0 ≤ κ < a`,
then `∫_{B(x, ρ) ∩ A} |x − y|^{−κ} w(y) dy ≤ C' ρ^{a−κ}`. -/
theorem lintegral_ball_le_of_ball [Nontrivial E] {A : Set E} {w : E → ℝ≥0∞}
    (hw : AEMeasurable w (volume.restrict A)) {C a κ : ℝ} (hκ : 0 ≤ κ) (hκa : κ < a)
    (hball : ∀ (x : E) (r : ℝ), 0 < r → ∫⁻ y in ball x r ∩ A, w y ≤ ENNReal.ofReal (C * r ^ a)) :
    ∃ C' : ℝ, ∀ (x : E) (ρ : ℝ), 0 < ρ →
      ∫⁻ y in ball x ρ ∩ A, edist x y ^ (-κ) * w y ≤ ENNReal.ofReal (C' * ρ ^ (a - κ)) := by
  sorry

/-- Tail integral with the weight `δ^{−s}` (`0 ≤ s < 1`, `β > 0`):
`∫_{Ω ∖ B(x, ρ)} |x − y|^{−n−β} δ(y)^{−s} dy ≤ C ρ^{−β−s}`. -/
theorem IsC2Domain.lintegral_compl_ball_le [Nontrivial E] (hΩ : IsC2Domain Ω) {s β : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hβ : 0 < β) :
    ∃ C : ℝ, ∀ (x : E) (ρ : ℝ), 0 < ρ →
      ∫⁻ y in Ω \ ball x ρ,
          edist x y ^ (-((finrank ℝ E : ℝ) + β)) * ENNReal.ofReal (bdist Ω y) ^ (-s) ≤
        ENNReal.ofReal (C * ρ ^ (-(β + s))) := by
  sorry

/-- Kernel integral with the weight `δ^{−s}` (`0 ≤ s < 1`, `s < γ ≤ n`):
`∫_{B(x, ρ) ∩ Ω} |x − y|^{γ−n} δ(y)^{−s} dy ≤ C ρ^{γ−s}`. -/
theorem IsC2Domain.lintegral_ball_edist_le [Nontrivial E] (hΩ : IsC2Domain Ω) {s γ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hsγ : s < γ) (hγn : γ ≤ finrank ℝ E) :
    ∃ C : ℝ, ∀ (x : E) (ρ : ℝ), 0 < ρ →
      ∫⁻ y in ball x ρ ∩ Ω,
          edist x y ^ (γ - finrank ℝ E) * ENNReal.ofReal (bdist Ω y) ^ (-s) ≤
        ENNReal.ofReal (C * ρ ^ (γ - s)) := by
  sorry

end BrOC
