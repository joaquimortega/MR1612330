/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Ball.Green
public import BrunaOrtegaCerda.Domain.Reflection
public import BrunaOrtegaCerda.Kernel

/-!
# The kernel `Γ(x − y) − Γ(z(x) − y)` of a `C²` domain (M18, §3)

See `blueprint/M18_Theorem35Domains.md` §3.

`x` is the pole and `y` the variable; `z` is a reflection of `Ω` (`IsFarReflection`).  The kernel
replaces the Green function `G_Ω` in Theorem 3.5: `∫ k(x, y) ΔΦ(y) dy = Φ(x)` for test functions on
`Ω` (`integral_reflectedKernel_mul_laplacian`), and it has the upper bounds that are needed:

* near the diagonal, `|x − y| < (λ/2)δ(y)`: `|k(x, y)| ≤ C ∫_{|x−y|}^{λδ(y)} s^{1−n} ds`
  (`IsFarReflection.exists_enorm_reflectedKernel_le_near`);
* far from it, `|x − y| ≥ (λ/2)δ(y)`: `|k(x, y)| ≤ C δ(x) (δ(y)|x − y|^{−n} + |x − y|^{2−n})`
  (`IsFarReflection.exists_abs_reflectedKernel_le_far`).  The first term is the size of `G_Ω`.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {A : ℝ} {z : E → E}

/-- The kernel `k(x, y) = Γ(x − y) − Γ(z(x) − y)`. -/
def reflectedKernel (z : E → E) (x y : E) : ℝ :=
  fundSol (x - y) - fundSol (z x - y)

theorem reflectedKernel_eq (z : E → E) (x y : E) :
    reflectedKernel z x y = fundProfile E (dist x y ^ 2) - fundProfile E (dist (z x) y ^ 2) := by
  rw [reflectedKernel, fundSol_eq_fundProfile, fundSol_eq_fundProfile, dist_eq_norm, dist_eq_norm]

theorem measurable_reflectedKernel (hz : Measurable z) :
    Measurable (Function.uncurry (reflectedKernel z)) :=
  (measurable_fundSol.comp (measurable_fst.sub measurable_snd)).sub
    (measurable_fundSol.comp ((hz.comp measurable_fst).sub measurable_snd))

/-- **Representation**: `∫ k(x, y) ΔΦ(y) dy = Φ(x)` for a test function `Φ` on `Ω` and `z(x) ∉ Ω`
(the second term of `k` gives `Φ(z(x)) = 0`). -/
theorem integral_reflectedKernel_mul_laplacian [Nontrivial E] {Φ : E → ℝ}
    (hΦ : IsTestFunction Ω Φ) {x : E} (hx : z x ∉ Ω) :
    ∫ y, reflectedKernel z x y * Δ Φ y = Φ x := by
  have hi : ∀ c : E, Integrable fun y ↦ fundSol (c - y) * Δ Φ y := fun c ↦ by
    have h := integrable_kernel_mul (φ := Δ Φ) (u := fundSol (E := E))
      (hΦ.laplacian.contDiff (k := 0)).continuous hΦ.laplacian.2.1 locallyIntegrable_fundSol c
    have h' := h.comp_sub_left c
    simpa [mul_comm] using h'
  have h0 : Φ (z x) = 0 := hΦ.eq_zero_of_notMem hx
  simp only [reflectedKernel, sub_mul]
  rw [integral_sub (hi x) (hi (z x)),
    integral_fundSol_mul_laplacian hΦ.contDiff hΦ.hasCompactSupport,
    integral_fundSol_mul_laplacian hΦ.contDiff hΦ.hasCompactSupport, h0, sub_zero]

/-- Mean value inequality for the profile of `Γ`:
`|Γ̃(t₁) − Γ̃(t₀)| ≤ (2σ_n)⁻¹ m^{−n} |t₁ − t₀|` for `t₀, t₁ ≥ m²`. -/
theorem abs_fundProfile_sub_le {m t₀ t₁ : ℝ} (hm : 0 < m) (h₀ : m ^ 2 ≤ t₀) (h₁ : m ^ 2 ≤ t₁) :
    |fundProfile E t₁ - fundProfile E t₀| ≤
      (2 * sphereArea E)⁻¹ * m ^ (-(finrank ℝ E : ℝ)) * |t₁ - t₀| := by
  have hm2 : 0 < m ^ 2 := by positivity
  have hσ : 0 ≤ (2 * sphereArea E)⁻¹ := by
    unfold sphereArea
    positivity
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ici (m ^ 2))
    (fun t ht ↦ (hasDerivAt_fundProfile (E := E) (hm2.trans_le ht)).hasDerivWithinAt)
    (fun t ht ↦ ?_) (convex_Ici _) h₀ h₁
  rw [Real.norm_of_nonneg (mul_nonneg hσ (Real.rpow_nonneg (hm2.le.trans ht) _))]
  refine mul_le_mul_of_nonneg_left ?_ hσ
  calc t ^ (-(finrank ℝ E : ℝ) / 2) ≤ (m ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hm2 ht (by
          have : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
          linarith)
    _ = m ^ (-(finrank ℝ E : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]
        congr 1
        push_cast
        ring

/-- **Far bound**: for `λ > 0` there is `C ≥ 0` with
`|k(x, y)| ≤ C δ(x) (δ(y)|x − y|^{−n} + |x − y|^{2−n})` for `x, y ∈ Ω` with
`|x − y| ≥ (λ/2)δ(y)`. -/
theorem IsFarReflection.exists_abs_reflectedKernel_le_far [Nontrivial E]
    (hΩo : IsOpen Ω) (hne : Ω ≠ univ) (hz : IsFarReflection Ω A z) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, lam / 2 * bdist Ω y ≤ dist x y →
      |reflectedKernel z x y| ≤ C * bdist Ω x *
        (bdist Ω y * dist x y ^ (-(finrank ℝ E : ℝ)) + dist x y ^ (2 - (finrank ℝ E : ℝ))) := by
  have hσ := sphereArea_pos (E := E)
  have hA := hz.one_le
  have hA0 : 0 < 1 + A := by linarith
  set c := (2 + 2 / lam) ^ 2 with hc
  have hc1 : 1 ≤ c := one_le_pow₀ (by have : 0 < 2 / lam := by positivity
                                      linarith)
  refine ⟨(2 * sphereArea E)⁻¹ * (1 + A) ^ (finrank ℝ E : ℝ) * A * c, by positivity, ?_⟩
  intro x hx y hy hfar
  have ha : 0 < dist x y := (mul_pos (half_pos hlam) (bdist_pos hΩo hne hy)).trans_le hfar
  have hδx := bdist_nonneg Ω x
  have hδy := bdist_nonneg Ω y
  have hA' : 0 ≤ A := by linarith
  set a := dist x y
  have hδx' : bdist Ω x ≤ (1 + 2 / lam) * a := by
    have h1 := bdist_le_bdist_add_dist Ω y x
    rw [dist_comm] at h1
    have h2 : bdist Ω y ≤ 2 / lam * a := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
      linarith
    linarith
  have hb : a / (1 + A) ≤ dist (z x) y := by
    rw [div_le_iff₀ hA0]
    have h1 := dist_triangle x (z x) y
    have h2 := hz.dist_le x hx
    have h3 := mul_le_mul_of_nonneg_left (hz.le_dist x hx y hy) hA'
    linarith
  have hm : 0 < a / (1 + A) := div_pos ha hA0
  have hma : a / (1 + A) ≤ a := div_le_self ha.le (by linarith)
  have hmn : (a / (1 + A)) ^ (-(finrank ℝ E : ℝ)) =
      (1 + A) ^ (finrank ℝ E : ℝ) * a ^ (-(finrank ℝ E : ℝ)) := by
    rw [Real.div_rpow ha.le hA0.le, Real.rpow_neg hA0.le, div_inv_eq_mul, mul_comm]
  have hsq : (bdist Ω x + a) ^ 2 ≤ c * a ^ 2 := by
    rw [hc, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have ha2 : a ^ (2 - (finrank ℝ E : ℝ)) = a ^ 2 * a ^ (-(finrank ℝ E : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_two]
  have hK : 0 ≤ (2 * sphereArea E)⁻¹ * ((1 + A) ^ (finrank ℝ E : ℝ) *
      a ^ (-(finrank ℝ E : ℝ))) := by positivity
  rw [reflectedKernel_eq, abs_sub_comm]
  calc |fundProfile E (dist (z x) y ^ 2) - fundProfile E (a ^ 2)|
      ≤ (2 * sphereArea E)⁻¹ * (a / (1 + A)) ^ (-(finrank ℝ E : ℝ)) *
          |dist (z x) y ^ 2 - a ^ 2| := abs_fundProfile_sub_le hm
        (pow_le_pow_left₀ hm.le hma 2) (pow_le_pow_left₀ hm.le hb 2)
    _ ≤ (2 * sphereArea E)⁻¹ * ((1 + A) ^ (finrank ℝ E : ℝ) * a ^ (-(finrank ℝ E : ℝ))) *
          (A * bdist Ω x * (c * bdist Ω y + c * a ^ 2)) := by
        rw [hmn]
        refine mul_le_mul_of_nonneg_left ((hz.abs_sq_sub_sq_le x hx y hy).trans ?_) hK
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hsq) (by positivity)
        exact le_mul_of_one_le_left hδy hc1
    _ = _ := by rw [ha2]; ring

/-- **Near bound**: for `0 < λ < 1` there is `C` with
`|k(x, y)| ≤ C ∫_{|x−y|}^{λδ(y)} s^{1−n} ds` whenever `y ∈ Ω` and `|x − y| < (λ/2) δ(y)`
(including `x = y`, where the right side is `∞` since `n ≥ 2`). -/
theorem IsFarReflection.exists_enorm_reflectedKernel_le_near (hn : 2 ≤ finrank ℝ E)
    (hΩo : IsOpen Ω) (hne : Ω ≠ univ) (hz : IsFarReflection Ω A z) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ y ∈ Ω, ∀ x ∈ ball y (lam * bdist Ω y / 2),
      ‖reflectedKernel z x y‖ₑ ≤ ENNReal.ofReal C *
        ∫⁻ s in Ioo ‖y - x‖ (lam * bdist Ω y), ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hσ := sphereArea_pos (E := E)
  obtain ⟨hl0, hl1⟩ := hlam
  have hn1 : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have hq : 1 - (finrank ℝ E : ℝ) ≤ 0 := by linarith
  have hA := hz.one_le
  set K := (1 + 3 * A) / (2 * lam) with hKdef
  have hK : 1 ≤ K := by rw [hKdef, le_div_iff₀ (by positivity)]; linarith
  refine ⟨(sphereArea E)⁻¹ * (2 * K - 1), fun y hy x hx ↦ ?_⟩
  have hC0 : 0 < (sphereArea E)⁻¹ * (2 * K - 1) := mul_pos (inv_pos.2 hσ) (by linarith)
  have hd : 0 < bdist Ω y := bdist_pos hΩo hne hy
  set d := bdist Ω y
  rw [mem_ball] at hx
  rw [← dist_eq_norm, dist_comm y x]
  by_cases hxy : x = y
  · rw [hxy, dist_self, lintegral_Ioo_zero_ofReal_rpow_eq_top (by linarith) (mul_pos hl0 hd),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hC0).ne']
    exact le_top
  have ha : 0 < dist x y := dist_pos.2 hxy
  have hδ1 := bdist_le_bdist_add_dist Ω x y
  have hδ2 := bdist_le_bdist_add_dist Ω y x
  rw [dist_comm] at hδ2
  have hld : lam * d < d := by nlinarith
  have hxΩ : x ∈ Ω := (bdist_pos_iff hΩo hne).1 (by linarith)
  have hab : dist x y ≤ dist (z x) y := by
    have := hz.le_dist x hxΩ y hy
    linarith
  have hbK : dist (z x) y ≤ K * (lam * d) := by
    have h1 := dist_triangle_left (z x) y x
    have h2 := hz.dist_le x hxΩ
    have h3 : A * bdist Ω x ≤ A * (3 / 2 * d) := mul_le_mul_of_nonneg_left (by linarith)
      (by linarith)
    calc dist (z x) y ≤ (1 + 3 * A) / 2 * d := by linarith
      _ = K * (lam * d) := by rw [hKdef]; field_simp
  obtain ⟨h0, heq⟩ := ofReal_fundProfile_sq_sub_fundProfile_sq (E := E) ha hab
  rw [reflectedKernel_eq, ← eNorm_neg, neg_sub, Real.eNorm_of_nonneg h0, heq,
    ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), mul_assoc]
  exact mul_le_mul' le_rfl (lintegral_Ioo_rpow_le_of_le_mul hq ha.le hx hK hbK)

end BrOC
