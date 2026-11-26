/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Domain.Distance

/-!
# M05 — Bounded `C²` domains: uniform interior and exterior balls, the reflected point

See `blueprint/M05_Domains.md`, §§2–3.

A bounded `C²` domain (`IsC2Domain`) satisfies the **uniform two-sided ball condition**
(`HasUniformBalls Ω R`): at every boundary point `ξ` there is a unit vector `ν` (the outer normal)
with `B(ξ − Rν, R) ⊆ Ω` and `B(ξ + Rν, R) ∩ Ω = ∅`.  Everything else in M05 is derived from this
condition by elementary Euclidean geometry: the outer normal at a closest point `p` of `x` is
`(p − x)/δ(x)` (tangency), the closest-point map is `2`-Lipschitz on `{δ ≤ R/2}` (Federer), the
normal segments `ξ − hν` have `δ = h`, and the reflected point `z = 2p(x) − x` satisfies
`|x − z| = 2δ(x)` and `|z − y| ≥ δ(x)` for `y ∈ Ω` (used for the kernel of Theorems 3.3/3.4).

## Main declarations

* `BrOC.HasUniformBalls`, `BrOC.IsC2Domain.exists_hasUniformBalls`.
* `BrOC.sub_eq_bdist_smul_of_disjoint` (tangency), `BrOC.HasUniformBalls.dist_le_two_mul`
  (Lipschitz closest-point map), `BrOC.bdist_sub_smul` (normal segments; no ball condition
  needed).
* `BrOC.IsC2Domain.exists_reflection`: a measurable reflected point `z(x)`.
-/

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal Topology

@[expose] public noncomputable section

namespace BrOC

/-- A continuous function that is positive on a compact set has a positive lower bound there. -/
theorem exists_pos_le_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {g : X → ℝ} (hg : ContinuousOn g K) (hpos : ∀ x ∈ K, 0 < g x) :
    ∃ m, 0 < m ∧ ∀ x ∈ K, m ≤ g x := by
  sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E}

/-- `Ω` satisfies the uniform interior and exterior ball condition with radius `R`: at every
boundary point `ξ` there is a unit vector `ν` with `B(ξ − Rν, R) ⊆ Ω` and `B(ξ + Rν, R) ∩ Ω = ∅`. -/
def HasUniformBalls (Ω : Set E) (R : ℝ) : Prop :=
  ∀ ξ ∈ frontier Ω, ∃ ν : E, ‖ν‖ = 1 ∧ ball (ξ - R • ν) R ⊆ Ω ∧ Disjoint (ball (ξ + R • ν) R) Ω

/-- The ball condition passes to smaller radii. -/
theorem HasUniformBalls.mono {R R' : ℝ} (h : HasUniformBalls Ω R) (hR' : R' ≤ R) :
    HasUniformBalls Ω R' := by
  sorry

/-! ### Basic properties of `C²` domains -/

theorem IsC2Domain.isOpen (hΩ : IsC2Domain Ω) : IsOpen Ω := by
  sorry

theorem IsC2Domain.isBounded (hΩ : IsC2Domain Ω) : Bornology.IsBounded Ω :=
  hΩ.1

/-- A bounded set of a nontrivial normed space is not the whole space. -/
theorem IsC2Domain.ne_univ [Nontrivial E] (hΩ : IsC2Domain Ω) : Ω ≠ univ := by
  sorry

/-! ### Geometry of closest points under the ball condition -/

/-- **Tangency.** If `p` is a closest point of `Ωᶜ` to `x` and the ball `B(p + Rν, R)` (`R > 0`,
`‖ν‖ = 1`) does not meet `Ω`, then `p − x = δ(x) ν`: the exterior ball at `p` lies on the
opposite side of the interior ball `B(x, δ(x))`. -/
theorem sub_eq_bdist_smul_of_disjoint {x p ν : E} {R : ℝ} (hR : 0 < R) (hν : ‖ν‖ = 1)
    (hp : dist x p = bdist Ω x) (hdisj : Disjoint (ball (p + R • ν) R) Ω) :
    p - x = bdist Ω x • ν := by
  sorry

/-- **The closest-point map is `2`-Lipschitz near the boundary** (Federer). If `p, p'` are closest
boundary points of `x, x'` and `δ(x), δ(x') ≤ R/2`, then `|p − p'| ≤ 2|x − x'|`. -/
theorem HasUniformBalls.dist_le_two_mul {R : ℝ} (hΩo : IsOpen Ω) (hR : 0 < R)
    (hb : HasUniformBalls Ω R) {x x' p p' : E} (hp : p ∈ frontier Ω) (hp' : p' ∈ frontier Ω)
    (hxp : dist x p = bdist Ω x) (hxp' : dist x' p' = bdist Ω x') (hx : bdist Ω x ≤ R / 2)
    (hx' : bdist Ω x' ≤ R / 2) : dist p p' ≤ 2 * dist x x' := by
  sorry

/-- **Normal segments.** If `B(ξ − Rν, R) ⊆ Ω` (`ξ ∈ ∂Ω`, `‖ν‖ = 1`, `Ω` open) and
`0 ≤ h ≤ R`, then `δ(ξ − hν) = h`. -/
theorem bdist_sub_smul {ξ ν : E} {R h : ℝ} (hΩo : IsOpen Ω) (hξ : ξ ∈ frontier Ω) (hν : ‖ν‖ = 1)
    (hin : ball (ξ - R • ν) R ⊆ Ω) (hh : 0 ≤ h) (hhR : h ≤ R) : bdist Ω (ξ - h • ν) = h := by
  sorry

/-- The two balls at one boundary point, given the gradient direction: if `ρ(ξ) = 0`,
`Dρ(ξ) h = G ⟪ν, h⟫` with `‖ν‖ = 1`, the Taylor remainder at `ξ` is at most `M |y − ξ|²` on
`B̄(ξ, 1)`, `M ≥ 0`, `R ≤ 1/2` and `2MR < G`, then `B(ξ − Rν, R) ⊆ {ρ < 0}` and
`B(ξ + Rν, R) ∩ {ρ < 0} = ∅`. -/
theorem balls_of_inner_taylor {ρ : E → ℝ} {ξ ν : E} {M G R : ℝ} (hM : 0 ≤ M) (hR1 : R ≤ 1 / 2)
    (hRG : 2 * M * R < G) (hν : ‖ν‖ = 1) (hρξ : ρ ξ = 0)
    (hD : ∀ h, fderiv ℝ ρ ξ h = G * inner ℝ ν h)
    (htaylor : ∀ y, dist y ξ ≤ 1 → |ρ y - ρ ξ - fderiv ℝ ρ ξ (y - ξ)| ≤ M * ‖y - ξ‖ ^ 2) :
    ball (ξ - R • ν) R ⊆ {x | ρ x < 0} ∧ Disjoint (ball (ξ + R • ν) R) {x | ρ x < 0} := by
  sorry

section FiniteDimensional

variable [FiniteDimensional ℝ E]

theorem IsC2Domain.isCompact_closure (hΩ : IsC2Domain Ω) : IsCompact (closure Ω) := by
  sorry

/-! ### From the defining function to the ball condition -/

/-- Uniform first-order Taylor bound for a `C²` function near a compact set:
`|ρ(y) − ρ(ξ) − Dρ(ξ)(y − ξ)| ≤ M |y − ξ|²` for `ξ ∈ K`, `|y − ξ| ≤ 1`. -/
theorem exists_taylor_bound {ρ : E → ℝ} (hρ : ContDiff ℝ 2 ρ) {K : Set E} (hK : IsCompact K) :
    ∃ M, 0 ≤ M ∧ ∀ ξ ∈ K, ∀ y, dist y ξ ≤ 1 →
      |ρ y - ρ ξ - fderiv ℝ ρ ξ (y - ξ)| ≤ M * ‖y - ξ‖ ^ 2 := by
  sorry

/-- The two balls at one boundary point: if `ρ(ξ) = 0`, `‖Dρ(ξ)‖ ≥ m`, the Taylor remainder at `ξ`
is at most `M |y − ξ|²` on `B̄(ξ, 1)`, `0 ≤ R ≤ 1/2` and `2MR < m`, then with
`ν = ∇ρ(ξ)/|∇ρ(ξ)|`, `B(ξ − Rν, R) ⊆ {ρ < 0}` and `B(ξ + Rν, R) ∩ {ρ < 0} = ∅`. -/
theorem uniformBalls_of_taylor {ρ : E → ℝ} {ξ : E} {M m R : ℝ} (hM : 0 ≤ M) (hR0 : 0 ≤ R)
    (hR1 : R ≤ 1 / 2) (hRm : 2 * M * R < m) (hρξ : ρ ξ = 0) (hgrad : m ≤ ‖fderiv ℝ ρ ξ‖)
    (htaylor : ∀ y, dist y ξ ≤ 1 → |ρ y - ρ ξ - fderiv ℝ ρ ξ (y - ξ)| ≤ M * ‖y - ξ‖ ^ 2) :
    ∃ ν : E, ‖ν‖ = 1 ∧ ball (ξ - R • ν) R ⊆ {x | ρ x < 0} ∧
      Disjoint (ball (ξ + R • ν) R) {x | ρ x < 0} := by
  sorry

/-- **Uniform interior and exterior balls.** A bounded `C²` domain satisfies the uniform
two-sided ball condition for some radius `R > 0`. -/
theorem IsC2Domain.exists_hasUniformBalls (hΩ : IsC2Domain Ω) :
    ∃ R, 0 < R ∧ HasUniformBalls Ω R := by
  sorry

/-! ### The reflected point -/

/-- `nearestPt Ω` is `2`-Lipschitz on `{x ∈ Ω | δ(x) ≤ R/2}`. -/
theorem HasUniformBalls.lipschitzOnWith_nearestPt {R : ℝ} (hΩo : IsOpen Ω) (hne : Ω ≠ univ)
    (hR : 0 < R) (hb : HasUniformBalls Ω R) :
    LipschitzOnWith 2 (nearestPt Ω) {x | x ∈ Ω ∧ bdist Ω x ≤ R / 2} := by
  sorry

variable [MeasurableSpace E] [BorelSpace E]

/-- **Reflected point** (p. 578). For `x ∈ Ω` with `δ(x) ≤ R/2`, `z(x) = 2p(x) − x` satisfies
`|x − z(x)| = 2δ(x)` and `|z(x) − y| ≥ δ(x)` for every `y ∈ Ω`; `z` can be chosen measurable. -/
theorem HasUniformBalls.exists_reflection {R : ℝ} (hΩo : IsOpen Ω) (hne : Ω ≠ univ) (hR : 0 < R)
    (hb : HasUniformBalls Ω R) :
    ∃ z : E → E, Measurable z ∧ ∀ x ∈ Ω, bdist Ω x ≤ R / 2 →
      dist x (z x) = 2 * bdist Ω x ∧ ∀ y ∈ Ω, bdist Ω x ≤ dist (z x) y := by
  sorry

/-- **Reflected point for `C²` domains.** There are `R₁ > 0` and a measurable `z : E → E` such
that for `x ∈ Ω` with `δ(x) ≤ R₁`: `|x − z(x)| = 2δ(x)` and `|z(x) − y| ≥ δ(x)` for all `y ∈ Ω`. -/
theorem IsC2Domain.exists_reflection [Nontrivial E] (hΩ : IsC2Domain Ω) :
    ∃ R₁, 0 < R₁ ∧ ∃ z : E → E, Measurable z ∧ ∀ x ∈ Ω, bdist Ω x ≤ R₁ →
      dist x (z x) = 2 * bdist Ω x ∧ ∀ y ∈ Ω, bdist Ω x ≤ dist (z x) y := by
  sorry

end FiniteDimensional

end BrOC
