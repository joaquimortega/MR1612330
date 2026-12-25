/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Ball.Potential
public import BrunaOrtegaCerda.Ball.Necessity
public import BrunaOrtegaCerda.Domain.Necessity
public import BrunaOrtegaCerda.Domain.Potential

/-!
# Theorem 3.5 (M10, M18)

J. Bruna, J. Ortega-Cerdà, Ann. SNS Pisa (1997), p. 581.

**Theorem 3.5** (`Ω` a bounded `C²` domain of `E`, `n ≥ 2`, `0 < λ < 1`): there is a bounded `u`
with `Δu = μ` weakly on `Ω` iff `δ dμ` is a Carleson measure on `Ω` and condition (2),
`∫₀^{λδ(x)} μ(B(x, r)) r^{1−n} dr ≤ C` for `x ∈ Ω`, holds.

`theorem3_5` (see `blueprint/M18_Theorem35Domains.md`):

* (⇒) `IsC2Domain.isCarlesonOn_of_bounded` (`Domain/Necessity.lean`) and `exists_cond2_of_bounded`
  (`Ball/Necessity.lean`, any `Ω`);
* (⇐) the potential `reflectedPotential Ω z μ` (`Domain/Potential.lean`) of the kernel
  `Γ(x − y) − Γ(z(x) − y)`, with `z(x)` the reflected point of the proof of Theorem 3.3.

The paper uses the estimates of the Green function and of the Poisson kernel cited from [Swe] and
the Green decomposition of bounded subharmonic functions; neither is needed here.

`theorem3_5_ball` is the case of the unit ball (see `blueprint/M10_Theorem35.md`).  It also follows
from `theorem3_5`; its own proof is closer to the paper: sufficiency with the Green potential
`ballGreenPotential μ` of the ball (`Ball/Potential.lean`), necessity with test functions
(`Ball/Necessity.lean`).
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Theorem 3.5** for the unit ball `B` of `E` (`n = finrank ℝ E ≥ 2`): for `0 < λ < 1` and `μ`
finite on the compact subsets of `B`, there is a bounded `u` with `Δu = μ` weakly on `B` if and
only if `δ(y) dμ(y)` is a Carleson measure on `B` and
`∫₀^{λδ(x)} μ(B(x, r)) / r^{n−1} dr ≤ C` for all `x ∈ B` (condition (2)). -/
theorem theorem3_5_ball (hn : 2 ≤ finrank ℝ E) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    (∃ u : E → ℝ, (∃ C : ℝ, ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), |u x| ≤ C) ∧
        IsWeakLaplacian (ball (0 : E) 1) u μ) ↔
      IsCarlesonOn (ball (0 : E) 1)
          (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) ∧
        ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
          ∫⁻ r in Ioo 0 (lam * bdist (ball (0 : E) 1) x),
              μ (ball x r) * ENNReal.ofReal r ^ (1 - (finrank ℝ E : ℝ)) ≤ ENNReal.ofReal C := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  constructor
  · rintro ⟨u, ⟨M, hM⟩, hΔ⟩
    exact ⟨isCarlesonOn_of_bounded hμ hΔ hM, exists_cond2_of_bounded hμ hΔ hM hlam⟩
  · rintro ⟨hcarl, h2⟩
    obtain ⟨C, hC⟩ := exists_lintegral_enorm_ballGreen_le hn hμ hlam hcarl h2
    obtain ⟨hb, hw⟩ := isWeakLaplacian_ballGreenPotential hμ hcarl hC
    refine ⟨ballGreenPotential μ, ⟨max C 0, ?_⟩, hw⟩
    refine ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ ?_
    have h1 := hb x hx
    rw [Real.eNorm_eq_ofReal_abs] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1
      (h1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

/-- **Theorem 3.5** for a bounded `C²` domain `Ω` of `E` (`n = finrank ℝ E ≥ 2`): for `0 < λ < 1`
and `μ` finite on the compact subsets of `Ω`, there is a bounded `u` with `Δu = μ` weakly on `Ω` if
and only if `δ(y) dμ(y)` is a Carleson measure on `Ω` and
`∫₀^{λδ(x)} μ(B(x, r)) / r^{n−1} dr ≤ C` for all `x ∈ Ω` (condition (2)). -/
theorem theorem3_5 (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    (∃ u : E → ℝ, (∃ C : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ C) ∧ IsWeakLaplacian Ω u μ) ↔
      IsCarlesonOn Ω (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)) ∧
        ∃ C : ℝ, ∀ x ∈ Ω,
          ∫⁻ r in Ioo 0 (lam * bdist Ω x),
              μ (ball x r) * ENNReal.ofReal r ^ (1 - (finrank ℝ E : ℝ)) ≤ ENNReal.ofReal C := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  constructor
  · rintro ⟨u, ⟨M, hM⟩, hΔ⟩
    exact ⟨hΩ.isCarlesonOn_of_bounded hμ hΔ hM, exists_cond2_of_bounded hμ hΔ hM hlam⟩
  · rintro ⟨hcarl, h2⟩
    obtain ⟨A, z, hz⟩ := hΩ.exists_isFarReflection
    obtain ⟨C, hC⟩ := hz.exists_lintegral_enorm_reflectedKernel_le hn hΩ hμ hlam hcarl h2
    obtain ⟨hb, hw⟩ :=
      hz.isWeakLaplacian_reflectedPotential hΩ.isOpen hΩ.isBounded hΩ.ne_univ hμ hC
    exact ⟨_, ⟨C, ae_restrict_of_forall_mem hΩ.isOpen.measurableSet hb⟩, hw⟩

end BrOC
