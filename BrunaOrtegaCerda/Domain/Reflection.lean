/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Domain.Balls

/-!
# A reflected point for every point of a `C²` domain (M18, §2)

See `blueprint/M18_Theorem35Domains.md` §2.

For a bounded `C²` domain `Ω` there are `A ≥ 1` and a measurable `z : E → E` such that for all
`x, y ∈ Ω`: `|x − z(x)| ≤ A δ(x)`, `δ(x) ≤ |z(x) − y|` (so `z(x) ∉ Ω`), and
`||z(x) − y|² − |x − y|²| ≤ A δ(x) (δ(y) + (δ(x) + |x − y|)²)`.

The last inequality says that `|x − y|` and `|z(x) − y|` are almost equal when `y` is near the
boundary; it is what makes `Γ(x − y) − Γ(z(x) − y)` small there (`Domain/ReflectedKernel.lean`).
Near `∂Ω`, `z(x) = 2p − x` with `p` the nearest boundary point (the reflected point of
`Domain/Balls.lean`), and the inequality follows from the interior and the exterior balls at `p`;
far from `∂Ω`, `z(x) = x + 2De` with `D = diam Ω + 1` and `e` a fixed unit vector.
-/

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal Topology

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E}

/-- A reflection for all the points of `Ω`, with constant `A` (see the module docstring). -/
structure IsFarReflection [MeasurableSpace E] (Ω : Set E) (A : ℝ) (z : E → E) : Prop where
  one_le : 1 ≤ A
  measurable : Measurable z
  dist_le : ∀ x ∈ Ω, dist x (z x) ≤ A * bdist Ω x
  le_dist : ∀ x ∈ Ω, ∀ y ∈ Ω, bdist Ω x ≤ dist (z x) y
  abs_sq_sub_sq_le : ∀ x ∈ Ω, ∀ y ∈ Ω, |dist (z x) y ^ 2 - dist x y ^ 2| ≤
    A * bdist Ω x * (bdist Ω y + (bdist Ω x + dist x y) ^ 2)

omit [InnerProductSpace ℝ E] in
/-- The reflected point is not in `Ω`. -/
theorem IsFarReflection.notMem [MeasurableSpace E] {A : ℝ} {z : E → E}
    (hz : IsFarReflection Ω A z) (hΩo : IsOpen Ω) (hne : Ω ≠ univ) {x : E} (hx : x ∈ Ω) :
    z x ∉ Ω := fun h ↦ by
  have h1 := hz.le_dist x hx _ h
  rw [dist_self] at h1
  exact absurd (bdist_pos hΩo hne hx) (not_lt.2 h1)

private theorem norm_add_smul_sq {ν : E} (hν : ‖ν‖ = 1) (v : E) (s : ℝ) :
    ‖v + s • ν‖ ^ 2 = ‖v‖ ^ 2 + 2 * s * inner ℝ v ν + s ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, hν, mul_one, Real.norm_eq_abs, sq_abs]
  ring

variable [FiniteDimensional ℝ E]

/-- The reflected point `2p − x` of `x`, `p ∈ ∂Ω` a nearest point, if `δ(x) ≤ R`: for `y ∈ Ω`,
`δ(x) ≤ |2p − x − y|` and
`||2p − x − y|² − |x − y|²| ≤ 4δ(x)(δ(y) + (2/R)(δ(x) + |x − y|)²)`. -/
theorem HasUniformBalls.reflection_bounds {R : ℝ} (hΩo : IsOpen Ω) (hne : Ω ≠ univ) (hR : 0 < R)
    (hb : HasUniformBalls Ω R) {x y p : E} (hy : y ∈ Ω) (hp : p ∈ frontier Ω)
    (hxp : dist x p = bdist Ω x) (hxR : bdist Ω x ≤ R) :
    bdist Ω x ≤ dist ((2 : ℝ) • p - x) y ∧
      |dist ((2 : ℝ) • p - x) y ^ 2 - dist x y ^ 2| ≤
        4 * bdist Ω x * (bdist Ω y + 2 / R * (bdist Ω x + dist x y) ^ 2) := by
  obtain ⟨ν, hν, hin, hout⟩ := hb p hp
  have htan := sub_eq_bdist_smul_of_disjoint hR hν hxp hout
  obtain ⟨q, hq, hyq⟩ := exists_mem_frontier_dist_eq_bdist hne hy
  have hδx := bdist_nonneg Ω x
  have hδy := bdist_nonneg Ω y
  have hxy := bdist_le_bdist_add_dist Ω x y
  set d := bdist Ω x
  set t := inner ℝ (p - y) ν with ht
  -- the squares of the distances
  have e1 : dist ((2 : ℝ) • p - x) y ^ 2 = ‖p - y‖ ^ 2 + 2 * d * t + d ^ 2 := by
    rw [dist_eq_norm, show (2 : ℝ) • p - x - y = (p - y) + d • ν by rw [← htan]; module,
      norm_add_smul_sq hν]
  have e2 : dist x y ^ 2 = ‖p - y‖ ^ 2 - 2 * d * t + d ^ 2 := by
    rw [dist_eq_norm, show x - y = (p - y) + (-d) • ν by rw [neg_smul, ← htan]; abel,
      norm_add_smul_sq hν]
    ring
  -- the exterior ball
  have h1 : -‖p - y‖ ^ 2 ≤ 2 * R * t := by
    have h : y ∉ ball (p + R • ν) R := fun h ↦ disjoint_left.1 hout h hy
    rw [mem_ball, not_lt, dist_comm, dist_eq_norm,
      show p + R • ν - y = (p - y) + R • ν by abel] at h
    have := pow_le_pow_left₀ hR.le h 2
    rw [norm_add_smul_sq hν] at this
    linarith
  -- the interior ball
  have h2 : 2 * R * inner ℝ (p - q) ν ≤ ‖p - q‖ ^ 2 := by
    have h : q ∉ ball (p - R • ν) R := fun h ↦
      (hΩo.frontier_eq ▸ hq).2 (hin h)
    rw [mem_ball, not_lt, dist_comm, dist_eq_norm,
      show p - R • ν - q = (p - q) + (-R) • ν by rw [neg_smul]; abel] at h
    have := pow_le_pow_left₀ hR.le h 2
    rw [norm_add_smul_sq hν] at this
    linarith
  have h3 : t ≤ inner ℝ (p - q) ν + bdist Ω y := by
    have h : inner ℝ (q - y) ν ≤ ‖q - y‖ * ‖ν‖ := real_inner_le_norm _ _
    rw [hν, mul_one, ← dist_eq_norm, dist_comm, hyq] at h
    rw [ht, show p - y = (p - q) + (q - y) by abel, inner_add_left]
    linarith
  have hpy : ‖p - y‖ ≤ d + dist x y := by
    rw [← dist_eq_norm]
    calc dist p y ≤ dist p x + dist x y := dist_triangle _ _ _
      _ = d + dist x y := by rw [dist_comm, hxp]
  have hpq : ‖p - q‖ ≤ 2 * (d + dist x y) := by
    rw [← dist_eq_norm]
    calc dist p q ≤ dist p y + dist y q := dist_triangle _ _ _
      _ ≤ 2 * (d + dist x y) := by rw [hyq, dist_eq_norm]; linarith
  have hpy2 := pow_le_pow_left₀ (norm_nonneg _) hpy 2
  have hpq2 := pow_le_pow_left₀ (norm_nonneg _) hpq 2
  set B := d + dist x y
  refine ⟨?_, ?_⟩
  · refine le_of_sq_le_sq ?_ dist_nonneg
    rw [e1]
    have h4 : d * ‖p - y‖ ^ 2 ≤ R * ‖p - y‖ ^ 2 := mul_le_mul_of_nonneg_right hxR (sq_nonneg _)
    have h5 : 0 ≤ R * (‖p - y‖ ^ 2 + 2 * d * t) := by nlinarith
    have := nonneg_of_mul_nonneg_right h5 hR
    linarith
  · have hB : t ≤ bdist Ω y + 2 / R * B ^ 2 := by
      have : inner ℝ (p - q) ν ≤ 2 / R * B ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hR]
        nlinarith
      linarith
    have hB' : -(bdist Ω y + 2 / R * B ^ 2) ≤ t := by
      have : -(2 / R * B ^ 2) ≤ t := by
        rw [div_mul_eq_mul_div, neg_le, ← neg_le_neg_iff, neg_neg, ← neg_div, div_le_iff₀ hR]
        nlinarith [sq_nonneg B]
      linarith
    rw [e1, e2, show ‖p - y‖ ^ 2 + 2 * d * t + d ^ 2 - (‖p - y‖ ^ 2 - 2 * d * t + d ^ 2) =
      4 * d * t by ring, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨hB', hB⟩) (by positivity)

variable [MeasurableSpace E] [BorelSpace E]

/-- **Existence of the reflection** for bounded `C²` domains. -/
theorem IsC2Domain.exists_isFarReflection [Nontrivial E] (hΩ : IsC2Domain Ω) :
    ∃ A z, IsFarReflection Ω A z := by
  classical
  obtain ⟨R, hR, hb⟩ := hΩ.exists_hasUniformBalls
  have hΩo := hΩ.isOpen
  have hne := hΩ.ne_univ
  obtain ⟨e, he⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  set D := diam Ω + 1
  have hD : 0 < D := by have := diam_nonneg (s := Ω); positivity
  have hdD : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ D := fun x hx y hy ↦
    (dist_le_diam_of_mem hΩ.isBounded hx hy).trans (by linarith)
  have hδD : ∀ x, bdist Ω x ≤ D := fun x ↦ (bdist_le_diam hΩ.isBounded x).trans (by linarith)
  set S : Set E := {x | x ∈ Ω ∧ bdist Ω x ≤ R / 2}
  have hSm : MeasurableSet S :=
    hΩo.measurableSet.inter (measurableSet_le (measurable_bdist Ω) measurable_const)
  have hLip := hb.lipschitzOnWith_nearestPt hΩo hne hR
  set A := max (max 4 (8 / R)) (max (4 * D / R) (72 * D ^ 2 / R ^ 3))
  have hA1 : 4 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA2 : 8 / R ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hA3 : 4 * D / R ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA4 : 72 * D ^ 2 / R ^ 3 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  set z : E → E := S.piecewise (fun x ↦ (2 : ℝ) • nearestPt Ω x - x) (fun x ↦ x + (2 * D) • e)
  have hz₁ : ∀ x ∈ S, z x = (2 : ℝ) • nearestPt Ω x - x := fun x hx ↦
    Set.piecewise_eq_of_mem _ _ _ hx
  have hz₂ : ∀ x ∉ S, z x = x + (2 * D) • e := fun x hx ↦ Set.piecewise_eq_of_notMem _ _ _ hx
  have hdz₂ : ∀ x ∉ S, dist x (z x) = 2 * D := fun x hx ↦ by
    rw [hz₂ x hx, dist_self_add_right, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
  refine ⟨A, z, by linarith, ?_, fun x hx ↦ ?_, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · refine ContinuousOn.measurable_piecewise ?_ (by fun_prop) hSm
    exact (hLip.continuousOn.const_smul (2 : ℝ)).sub continuousOn_id
  · by_cases hxS : x ∈ S
    · rw [hz₁ x hxS, dist_eq_norm, show x - ((2 : ℝ) • nearestPt Ω x - x) =
        (2 : ℝ) • (x - nearestPt Ω x) by module, norm_smul, ← dist_eq_norm, dist_nearestPt hne hx,
        Real.norm_two]
      exact mul_le_mul_of_nonneg_right (by linarith) (bdist_nonneg Ω x)
    · have hxR : R / 2 < bdist Ω x := not_le.1 fun h ↦ hxS ⟨hx, h⟩
      rw [hdz₂ x hxS]
      calc 2 * D = 4 * D / R * (R / 2) := by field_simp; ring
        _ ≤ A * bdist Ω x := mul_le_mul hA3 hxR.le (by positivity) (by linarith)
  · by_cases hxS : x ∈ S
    · rw [hz₁ x hxS]
      exact (hb.reflection_bounds hΩo hne hR hy (nearestPt_mem_frontier hne hx)
        (dist_nearestPt hne hx) (hxS.2.trans (by linarith))).1
    · have h1 := hdz₂ x hxS
      have h2 := hdD x hx y hy
      have h3 := dist_triangle x y (z x)
      rw [dist_comm y] at h3
      linarith [hδD x]
  · have hδx := bdist_nonneg Ω x
    have hδy := bdist_nonneg Ω y
    set B := bdist Ω x + dist x y
    by_cases hxS : x ∈ S
    · rw [hz₁ x hxS]
      refine (hb.reflection_bounds hΩo hne hR hy (nearestPt_mem_frontier hne hx)
        (dist_nearestPt hne hx) (hxS.2.trans (by linarith))).2.trans ?_
      have h1 : 4 * bdist Ω y ≤ A * bdist Ω y := mul_le_mul_of_nonneg_right hA1 hδy
      have h2 : 8 / R * B ^ 2 ≤ A * B ^ 2 := mul_le_mul_of_nonneg_right hA2 (sq_nonneg _)
      calc 4 * bdist Ω x * (bdist Ω y + 2 / R * B ^ 2)
          = bdist Ω x * (4 * bdist Ω y + 8 / R * B ^ 2) := by ring
        _ ≤ bdist Ω x * (A * bdist Ω y + A * B ^ 2) := by gcongr
        _ = _ := by ring
    · have hxR : R / 2 < bdist Ω x := not_le.1 fun h ↦ hxS ⟨hx, h⟩
      have h1 := hdz₂ x hxS
      have h2 := hdD x hx y hy
      have h3 : dist (z x) y ≤ 3 * D := by
        have := dist_triangle (z x) x y
        rw [dist_comm (z x) x] at this
        linarith
      have h4 : |dist (z x) y ^ 2 - dist x y ^ 2| ≤ 9 * D ^ 2 := by
        have h5 := pow_le_pow_left₀ dist_nonneg h3 2
        have h6 := pow_le_pow_left₀ dist_nonneg h2 2
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (dist (z x) y), sq_nonneg (dist x y)]
      refine h4.trans ?_
      have h7 : R / 2 ≤ B := hxR.le.trans (le_add_of_nonneg_right dist_nonneg)
      calc 9 * D ^ 2 = 72 * D ^ 2 / R ^ 3 * (R / 2) * (R / 2) ^ 2 := by field_simp; ring
        _ ≤ A * bdist Ω x * (bdist Ω y + B ^ 2) := by
          have h8 : (R / 2) ^ 2 ≤ bdist Ω y + B ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) h7 2
            linarith
          have : 0 ≤ A := by linarith
          gcongr

end BrOC
