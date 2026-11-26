/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.WeakLaplacian
public import BrunaOrtegaCerda.Domain.Boundary

/-!
# The kernel `k(x, y)` of Theorems 3.3 and 3.4 (M08)

See `blueprint/M08_Kernel.md` §1–§4 (paper p. 578).

For reflection data `(R₁, z)` of `Ω` (`IsReflection`, from M05's `IsC2Domain.exists_reflection`:
for `x ∈ Ω` with `δ(x) ≤ R₁`, `|x − z(x)| = 2δ(x)` and `|z(x) − y| ≥ δ(x)` for `y ∈ Ω`), the
kernel is
`k(x, y) = Γ(x − y) − h_x(y)` if `δ(x) ≤ R₁`, `k(x, y) = Γ(x − y)` otherwise,
where `h_x(y) = fundSolTaylor (z x) x y` is the second-order Taylor polynomial of `w ↦ Γ(w − y)` at
`w = z(x)`, evaluated at `w = x`.  Since `y ↦ h_x(y)` is harmonic off `z(x) ∉ Ω`:

* `Φ(x) = ∫ k(x, y) ΔΦ(y) dy` for every test function `Φ` on `Ω` and `x ∈ Ω`;
* `|k(x, y)| ≤ C · kerBound Ω x y` for `x, y ∈ Ω`, where `kerBound Ω x y` is
  `δ(x)³ |x − y|^{−n−1}` for `|x − y| ≥ 3δ(x)` and `δ(x)^{1/2} |x − y|^{3/2−n}` otherwise
  (this unifies the paper's bounds `|x − y|^{2−n}` (`n ≥ 3`) and `c + log(3δ(x)/|x − y|)`
  (`n = 2`) near the diagonal);
* the integrals of `kerBound` needed for Theorem 3.3 (`∫ kerBound(x, ·) ≲ δ(x)²`) and for the
  weighted Schur tests of Theorem 3.4 and of the solution operator (`Theorem34.lean`).
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

/-! ## Directional derivatives of harmonic functions -/

section Symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symmetry of second derivatives in directional form: `∂_a(∂_u h)(y) = ∂_u(∂_a h)(y)` for `h`
`C²` at `y`. -/
theorem fderiv_fderiv_apply_comm {h : E → ℝ} {y : E} (hh : ContDiffAt ℝ 2 h y) (u a : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ h y u) y a = fderiv ℝ (fun y ↦ fderiv ℝ h y a) y u :=
  sorry

end Symm

section Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A directional derivative `w ↦ Df(w) v` of a smooth function with `Δf = 0` on an open set `U`
is smooth with vanishing Laplacian on `U` (`Δ` commutes with `∂_v`, by the symmetry of second
derivatives). -/
theorem fderiv_apply_harmonic {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hΔ : ∀ w ∈ U, Δ f w = 0) (v : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ fderiv ℝ f w v) U ∧
      ∀ w ∈ U, Δ (fun w ↦ fderiv ℝ f w v) w = 0 :=
  sorry

end Harmonic

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {Ω : Set E} {R₁ : ℝ} {z : E → E}

/-! ## Reflection data -/

/-- **Reflection data** for `Ω` (M05, `IsC2Domain.exists_reflection`): a radius `R₁ > 0` and a
measurable map `z` such that for `x ∈ Ω` with `δ(x) ≤ R₁`, `|x − z(x)| = 2δ(x)` and
`|z(x) − y| ≥ δ(x)` for every `y ∈ Ω` (`z(x) = 2p(x) − x` is the reflected point of p. 578). -/
structure IsReflection (Ω : Set E) (R₁ : ℝ) (z : E → E) : Prop where
  pos : 0 < R₁
  measurable : Measurable z
  dist_eq : ∀ x ∈ Ω, bdist Ω x ≤ R₁ → dist x (z x) = 2 * bdist Ω x
  le_dist : ∀ x ∈ Ω, bdist Ω x ≤ R₁ → ∀ y ∈ Ω, bdist Ω x ≤ dist (z x) y

/-- The reflected point lies outside `Ω` (for `Ω` open, `Ω ≠ univ`, so that `δ > 0` on `Ω`). -/
theorem IsReflection.notMem (hz : IsReflection Ω R₁ z) (hΩo : IsOpen Ω) (hne : Ω ≠ univ)
    {x : E} (hx : x ∈ Ω) (hxR : bdist Ω x ≤ R₁) : z x ∉ Ω :=
  sorry

end Reflection

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {R₁ : ℝ} {z : E → E}

/-- A bounded `C²` domain has reflection data. -/
theorem IsC2Domain.exists_isReflection [Nontrivial E] (hΩ : IsC2Domain Ω) :
    ∃ R₁ z, IsReflection Ω R₁ z :=
  sorry

/-! ## The Taylor polynomial `h_x` and the kernel -/

/-- The second-order Taylor polynomial of `w ↦ Γ(w − y)` at `w = c`, evaluated at `w = x`
(p. 578): `Γ(c − y) + DΓ(c − y)(x − c) + ½ D²Γ(c − y)(x − c, x − c)`. -/
def fundSolTaylor (c x y : E) : ℝ :=
  fundSol (c - y) + fderiv ℝ fundSol (c - y) (x - c) +
    2⁻¹ * iteratedFDeriv ℝ 2 fundSol (c - y) (fun _ ↦ x - c)

theorem contDiffOn_fundSolTaylor (c x : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ fundSolTaylor c x y) {c}ᶜ :=
  sorry

/-- `y ↦ h(c, x, y)` is harmonic off `c` ("one can subtract to `G(x, y)` any harmonic function",
p. 578). -/
theorem harmonicOnNhd_fundSolTaylor (c x : E) :
    HarmonicOnNhd (fun y ↦ fundSolTaylor c x y) {c}ᶜ :=
  sorry

/-- The Taylor polynomial annihilates `ΔΦ` when the base point `c` is outside `Ω`. -/
theorem integral_fundSolTaylor_mul_laplacian {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ) {c : E}
    (hc : c ∉ Ω) (x : E) : ∫ y, fundSolTaylor c x y * Δ Φ y = 0 :=
  sorry

/-- **The kernel of Theorems 3.3 and 3.4** (p. 578):
`k(x, y) = Γ(x − y) − h_x(y)` for `δ(x) ≤ R₁`, `k(x, y) = Γ(x − y)` otherwise. -/
def reflKernel (Ω : Set E) (R₁ : ℝ) (z : E → E) (x y : E) : ℝ :=
  fundSol (x - y) - if bdist Ω x ≤ R₁ then fundSolTaylor (z x) x y else 0

/-- `Γ` is Borel measurable (continuous off `0`). -/
theorem measurable_fundSol : Measurable (fundSol (E := E)) :=
  sorry

theorem measurable_reflKernel (hz : Measurable z) :
    Measurable (Function.uncurry (reflKernel Ω R₁ z)) :=
  sorry

/-- **Representation formula** with the corrected kernel: `Φ(x) = ∫ k(x, y) ΔΦ(y) dy` for
`x ∈ Ω` (p. 578). -/
theorem IsReflection.integral_reflKernel_mul_laplacian [Nontrivial E] (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ) {x : E} (hx : x ∈ Ω) :
    ∫ y, reflKernel Ω R₁ z x y * Δ Φ y = Φ x :=
  sorry

/-! ## Pointwise bounds -/

/-- The majorant of `|k(x, y)|`: `δ(x)³ |x − y|^{−n−1}` if `|x − y| ≥ 3δ(x)`,
`δ(x)^{1/2} |x − y|^{3/2−n}` otherwise. -/
def kerBound (Ω : Set E) (x y : E) : ℝ≥0∞ :=
  if 3 * bdist Ω x ≤ dist x y then
    ENNReal.ofReal (bdist Ω x) ^ (3 : ℝ) * edist x y ^ (-((finrank ℝ E : ℝ) + 1))
  else ENNReal.ofReal (bdist Ω x) ^ ((1 : ℝ) / 2) * edist x y ^ ((3 : ℝ) / 2 - finrank ℝ E)

theorem measurable_kerBound : Measurable (Function.uncurry (kerBound (E := E) Ω)) :=
  sorry

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The far branch of `kerBound` as a real expression (`x ≠ y`). -/
theorem kerBound_eq_far {x y : E} (h : 3 * bdist Ω x ≤ dist x y) (hxy : 0 < dist x y) :
    kerBound Ω x y =
      ENNReal.ofReal (bdist Ω x ^ 3 * dist x y ^ (-((finrank ℝ E : ℝ) + 1))) :=
  sorry

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The near branch of `kerBound` as a real expression (`x ≠ y`). -/
theorem kerBound_eq_near {x y : E} (h : dist x y < 3 * bdist Ω x) (hxy : 0 < dist x y) :
    kerBound Ω x y =
      ENNReal.ofReal (bdist Ω x ^ ((1 : ℝ) / 2) * dist x y ^ ((3 : ℝ) / 2 - finrank ℝ E)) :=
  sorry

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `kerBound Ω x x = ∞` when `δ(x) > 0` and `n ≥ 2` (`0 ^ (3/2 − n) = ∞`). -/
theorem kerBound_self (hn : 2 ≤ finrank ℝ E) {x : E} (hx : 0 < bdist Ω x) :
    kerBound Ω x x = ∞ :=
  sorry

/-- **Far field** (p. 578, Taylor's formula): `|k(x, y)| ≤ C δ(x)³ |x − y|^{−n−1}` for
`|x − y| ≥ 3δ(x)`, `δ(x) ≤ R₁` (any `y`).  No hypothesis on `Ω`: if `δ(x) = 0` then `z(x) = x`,
`k(x, ·) = 0` and both sides vanish. -/
theorem IsReflection.exists_abs_reflKernel_le_far (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ x ∈ Ω, bdist Ω x ≤ R₁ → ∀ y, 3 * bdist Ω x ≤ dist x y →
      |reflKernel Ω R₁ z x y| ≤ C * bdist Ω x ^ 3 * dist x y ^ (-((finrank ℝ E : ℝ) + 1)) :=
  sorry

/-- **Near field, `n ≥ 3`** (p. 578): `|k(x, y)| ≤ C |x − y|^{2−n}` for `y ∈ Ω`, `y ≠ x`,
`|x − y| < 3δ(x)`, `δ(x) ≤ R₁`. -/
theorem IsReflection.exists_abs_reflKernel_le_near_of_three_le (hn : 3 ≤ finrank ℝ E)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ x ∈ Ω, bdist Ω x ≤ R₁ → ∀ y ∈ Ω, y ≠ x → dist x y < 3 * bdist Ω x →
      |reflKernel Ω R₁ z x y| ≤ C * dist x y ^ (2 - (finrank ℝ E : ℝ)) :=
  sorry

/-- **Near field, `n = 2`** (p. 578): `|k(x, y)| ≤ C (1 + log(3δ(x)/|x − y|))` for `y ∈ Ω`,
`y ≠ x`, `|x − y| < 3δ(x)`, `δ(x) ≤ R₁`. -/
theorem IsReflection.exists_abs_reflKernel_le_near_of_two (h2 : finrank ℝ E = 2)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ x ∈ Ω, bdist Ω x ≤ R₁ → ∀ y ∈ Ω, y ≠ x → dist x y < 3 * bdist Ω x →
      |reflKernel Ω R₁ z x y| ≤ C * (1 + Real.log (3 * bdist Ω x / dist x y)) :=
  sorry

/-- **Interior points** (`δ(x) > R₁`, where `k(x, y) = Γ(x − y)`; p. 578: "it is enough to prove
the inequality for points `x` close to `∂Ω`"). -/
theorem exists_abs_reflKernel_le_interior (hn : 2 ≤ finrank ℝ E)
    (hΩb : Bornology.IsBounded Ω) (hR₁ : 0 < R₁) :
    ∃ C : ℝ, ∀ x ∈ Ω, R₁ < bdist Ω x → ∀ y ∈ Ω, y ≠ x →
      ENNReal.ofReal |reflKernel Ω R₁ z x y| ≤ ENNReal.ofReal C * kerBound Ω x y :=
  sorry

/-- **Unified pointwise bound** `|k(x, y)| ≤ C · kerBound Ω x y` for `x, y ∈ Ω`. -/
theorem IsReflection.exists_abs_reflKernel_le (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ω, ∀ y ∈ Ω,
      ENNReal.ofReal |reflKernel Ω R₁ z x y| ≤ ENNReal.ofReal C * kerBound Ω x y :=
  sorry

/-! ## Integrals of the majorant -/

/-- `∫ kerBound(x, y) dy ≤ C δ(x)²` (`C = σ_n (1/3 + 2√3)`): the estimate behind Theorem 3.3. -/
theorem lintegral_kerBound_le [Nontrivial E] :
    ∃ C : ℝ, ∀ (Ω : Set E) (x : E), 0 < bdist Ω x →
      ∫⁻ y, kerBound Ω x y ≤ ENNReal.ofReal C * ENNReal.ofReal (bdist Ω x ^ 2) :=
  sorry

/-- **Schur integral in `y`** (weights `δ(y)^{−b}`, `0 ≤ b < 1`; uses the boundary estimates of
M05): `∫_Ω δ(x)^{−2} kerBound(x, y) δ(y)^{−b} dy ≤ A δ(x)^{−b}`. -/
theorem IsC2Domain.exists_lintegral_kerBound_mul_rpow_le (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∃ A : ℝ, ∀ x ∈ Ω,
      ∫⁻ y in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y *
          ENNReal.ofReal (bdist Ω y) ^ (-b) ≤
        ENNReal.ofReal A * ENNReal.ofReal (bdist Ω x) ^ (-b) :=
  sorry

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise majorant for the Schur integral in `x` (`0 ≤ c < 1`, `δ(y) > 0`): on
`|x − y| < 3δ(x)` one only has `δ(x) > max(|x − y|/3, δ(y)/4)`, hence the split at `|x − y| = δ(y)`;
on `|x − y| ≥ 3δ(x)` one has `|x − y| ≥ 3δ(y)/4`. -/
theorem kerBound_mul_rpow_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {y : E} (hy : 0 < bdist Ω y)
    (x : E) :
    ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y * ENNReal.ofReal (bdist Ω x) ^ (-c) ≤
      (ball y (3 / 4 * bdist Ω y))ᶜ.indicator
          (fun x ↦ edist x y ^ (-((finrank ℝ E : ℝ) + c))) x +
        ENNReal.ofReal (4 ^ ((3 : ℝ) / 2 + c) * bdist Ω y ^ (-((3 : ℝ) / 2 + c))) *
          (ball y (bdist Ω y)).indicator (fun x ↦ edist x y ^ ((3 : ℝ) / 2 - finrank ℝ E)) x +
        ENNReal.ofReal (3 ^ ((3 : ℝ) / 2 + c)) *
          (ball y (bdist Ω y))ᶜ.indicator (fun x ↦ edist x y ^ (-((finrank ℝ E : ℝ) + c))) x :=
  sorry

/-- **Schur integral in `x`** (weights `δ(x)^{−c}`, `0 < c < 1`; no boundary estimate needed):
`∫_Ω δ(x)^{−2} kerBound(x, y) δ(x)^{−c} dx ≤ B δ(y)^{−c}`. -/
theorem exists_lintegral_kerBound_mul_rpow_le' [Nontrivial E] {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) :
    ∃ B : ℝ, ∀ (Ω : Set E) (y : E), 0 < bdist Ω y →
      ∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y *
          ENNReal.ofReal (bdist Ω x) ^ (-c) ≤
        ENNReal.ofReal B * ENNReal.ofReal (bdist Ω y) ^ (-c) :=
  sorry

end Kernel

end BrOC
