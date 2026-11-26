/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Section35

/-!
# Theorem 3.1 and the remark after Theorem 3.4 (M09)

See `blueprint/M09_Section35.md` §8–§9 (paper pp. 574–581).

Plain file.  **Missing imports (to be added when M06 and M07 are merged):**
`BrunaOrtegaCerda.Section32` (M06: (b) ⇒ (c), (c) ⇒ (b) via Lemma 3.2, `p = 1`) and
`BrunaOrtegaCerda.Section33` (M07: (a) ⇒ (b) for every `λ ∈ (0, 1)`).  The proofs below are
`sorry`; the assembly is described in the blueprint.

* `theorem3_1`: for a bounded `C²` domain, `n ≥ 2`, `1 ≤ p < ∞` and `μ` finite on the compact
  subsets of `Ω`, the conditions (a), (b) for some `λ`, (c) for some `λ`, (b) for all `λ`, (c) for
  all `λ` are equivalent.
* `theorem3_1_one`: for `p = 1`, (a) ⟺ (d) `∫ δ² dμ < ∞`.
* `remark3_4`: for `n = 2`, `T_λ μ ∈ L^p(Ω)` ⟺ `∫_Ω μ(B(x, λδ(x)))^{p−1} δ(x)² dμ(x) < ∞`, for
  every `λ ∈ (0, 1)`.
* Transfer lemmas: `T_λ μ`, `μ*_λ` (`λ ≤ 1`) and `∫ δ² dμ` only see `μ|_Ω`.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Transfer to `μ|_Ω` -/

/-- `T_λ μ` only sees `μ|_Ω` for `λ ≤ 1` (the ball `B(x, λδ(x))` lies in `Ω`). -/
theorem localPotential_restrict_of_le_one (Ω : Set E) {lam : ℝ} (hlam : lam ≤ 1)
    (μ : Measure E) (x : E) : localPotential Ω lam (μ.restrict Ω) x = localPotential Ω lam μ x :=
  sorry

/-- `μ*_λ` only sees `μ|_Ω` for `λ ≤ 1`. -/
theorem localMaximal_restrict_of_le_one (Ω : Set E) {lam : ℝ} (hlam : lam ≤ 1)
    (μ : Measure E) (x : E) : localMaximal Ω lam (μ.restrict Ω) x = localMaximal Ω lam μ x :=
  sorry

/-- `∫ δ² dμ` only sees `μ|_Ω` (`δ = 0` off `Ω`). -/
theorem lintegral_bdist_sq_restrict (Ω : Set E) (μ : Measure E) :
    ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂(μ.restrict Ω) =
      ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ :=
  sorry

/-! ## Theorem 3.1 -/

/-- **Theorem 3.1** (p. 574). For a bounded `C²` domain `Ω ⊆ E`, `n = dim E ≥ 2`, a positive
measure `μ` on `Ω` (finite on the compact subsets of `Ω`) and `1 ≤ p < ∞`, the following are
equivalent: (a) there is a (subharmonic) `u ∈ L^p(Ω)` with `Δu = μ`; (b) `T_λ μ ∈ L^p(Ω)` for some
`0 < λ < 1`; (c) `μ*_λ ∈ L^p(Ω)` for some `0 < λ < 1`; and (b), (c) do not depend on `λ`. -/
theorem theorem3_1 (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) :
    List.TFAE
      [∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ,
       ∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞,
       ∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞,
       ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞,
       ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞] :=
  sorry

/-- **Theorem 3.1, `p = 1`** (p. 574): (a) ⟺ (d) `∫_Ω δ(x)² dμ(x) < ∞`. -/
theorem theorem3_1_one (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u 1 (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ) ↔
      ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞ :=
  sorry

/-! ## The remark after Theorem 3.4 -/

/-- **Remark after Theorem 3.4** (p. 581): for `n = 2`, an equivalent condition to (b) is
`∫_Ω μ(B(x, λδ(x)))^{p−1} δ(x)² dμ(x) < ∞`; this holds for every fixed `λ ∈ (0, 1)`. -/
theorem remark3_4 (h2 : finrank ℝ E = 2) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞ ↔
      ∫⁻ x in Ω, μ (ball x (lam * bdist Ω x)) ^ (p - 1) * ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞ :=
  sorry

end BrOC
