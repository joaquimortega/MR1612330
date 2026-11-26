/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Theorem33
import BrunaOrtegaCerda.Disc.Projection

/-!
# Theorem 3.4 and the solution operator in `L^p` (M08)

See `blueprint/M08_Kernel.md` §8–§10 (paper p. 580).

Plain file: it imports `BrunaOrtegaCerda.Disc.Projection` (a plain file) for the weighted Schur
test `BrOC.Disc.schur_test_weighted`.

* `theorem3_4`: `∫_Ω |Φ|^q δ^{−2q} ≤ M ∫_Ω |ΔΦ|^q`, `1 < q < ∞`, for test functions `Φ`.  Instead of
  tubular coordinates, Hardy's inequality and the Calderón–Zygmund bound `‖∇²Φ‖_q ≲ ‖ΔΦ‖_q`
  (p. 580), we use `|Φ(x)| δ(x)^{−2} ≤ C ∫_Ω δ(x)^{−2} kerBound(x, y) |ΔΦ(y)| dy` and a **Schur test
  with weight `δ^{−a}`**, `a = 1/(q q')`, for the kernel `δ(x)^{−2} kerBound(x, y)`.
* The transposed Schur test gives `‖S f‖_p ≤ C ‖δ² f‖_p` for the solution operator `S f`
  (`p > 1`; `p = 1` is `IsReflection.memLp_one_solFun`), hence the statement of p. 580 "given `f`
  with `δ² f ∈ L^p(Ω)` there is `u ∈ L^p(Ω)` with `Δu = f` and `∫|u|^p ≤ M ∫ δ^{2p} |f|^p`"
  (`exists_solution_of_memLp`), without the duality argument.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {R₁ : ℝ} {z : E → E}

/-! ## The Schur bounds for the kernel `δ(x)^{−2} kerBound(x, y)` -/

/-- **Schur bound** (weights `δ^{−a}`, `a = 1/(q q')`): the kernel `δ(x)^{−2} kerBound(x, y)` is
bounded on `L^q(Ω)`, `1 < q < ∞`. -/
theorem IsC2Domain.exists_lintegral_kerBound_rpow_le (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) {q : ℝ} (hq : 1 < q) :
    ∃ M : ℝ, ∀ F : E → ℝ≥0∞, AEMeasurable F (volume.restrict Ω) →
      ∫⁻ x in Ω, (∫⁻ y in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y * F y) ^ q ≤
        ENNReal.ofReal M * ∫⁻ x in Ω, F x ^ q :=
  sorry

/-- **Transposed Schur bound**: the kernel `(y, x) ↦ δ(x)^{−2} kerBound(x, y)` is bounded on
`L^p(Ω)`, `1 < p < ∞` (same weight, exponents exchanged). -/
theorem IsC2Domain.exists_lintegral_kerBound_rpow_le' (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) {p : ℝ} (hp : 1 < p) :
    ∃ M : ℝ, ∀ G : E → ℝ≥0∞, AEMeasurable G (volume.restrict Ω) →
      ∫⁻ y in Ω, (∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y * G x) ^ p ≤
        ENNReal.ofReal M * ∫⁻ x in Ω, G x ^ p :=
  sorry

/-! ## Theorem 3.4 -/

/-- Pointwise domination: `|Φ(x)| δ(x)^{−2} ≤ C ∫_Ω δ(x)^{−2} kerBound(x, y) |ΔΦ(y)| dy`. -/
theorem IsReflection.exists_abs_mul_rpow_le (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ Φ : E → ℝ, IsTestFunction Ω Φ → ∀ x ∈ Ω,
      ENNReal.ofReal (|Φ x| * bdist Ω x ^ (-2 : ℝ)) ≤
        ENNReal.ofReal C *
          ∫⁻ y in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y * ‖Δ Φ y‖ₑ :=
  sorry

/-- **Theorem 3.4** (p. 580). For `1 < q < ∞` there is `M` (depending on `q` and `Ω`) such that
every test function `Φ` on `Ω` satisfies `∫_Ω |Φ|^q δ^{−2q} ≤ M ∫_Ω |ΔΦ|^q`. -/
theorem theorem3_4 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {q : ℝ} (hq : 1 < q) :
    ∃ M : ℝ, ∀ Φ : E → ℝ, IsTestFunction Ω Φ →
      ∫⁻ x in Ω, ENNReal.ofReal (|Φ x| ^ q * bdist Ω x ^ (-2 * q)) ≤
        ENNReal.ofReal M * ∫⁻ x in Ω, ENNReal.ofReal (|Δ Φ x| ^ q) :=
  sorry

/-! ## The solution operator in `L^p` -/

/-- `‖S f‖_p ≤ C ‖δ² f‖_p` for `1 < p < ∞` (transposed Schur bound). -/
theorem IsReflection.exists_lintegral_enorm_solFun_rpow_le (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) (hz : IsReflection Ω R₁ z) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, ∀ f : E → ℝ, AEStronglyMeasurable f (volume.restrict Ω) →
      ∫⁻ y in Ω, ‖solFun Ω R₁ z f y‖ₑ ^ p ≤
        ENNReal.ofReal C * ∫⁻ x in Ω, ‖bdist Ω x ^ 2 * f x‖ₑ ^ p :=
  sorry

/-- `S f ∈ L^p(Ω)` with `‖S f‖_p ≤ C ‖δ² f‖_p`, `1 ≤ p < ∞`. -/
theorem IsReflection.memLp_solFun (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, ∀ f : E → ℝ,
      MemLp (fun x ↦ bdist Ω x ^ 2 * f x) (ENNReal.ofReal p) (volume.restrict Ω) →
        MemLp (solFun Ω R₁ z f) (ENNReal.ofReal p) (volume.restrict Ω) ∧
          eLpNorm (solFun Ω R₁ z f) (ENNReal.ofReal p) (volume.restrict Ω) ≤
            ENNReal.ofReal C *
              eLpNorm (fun x ↦ bdist Ω x ^ 2 * f x) (ENNReal.ofReal p) (volume.restrict Ω) :=
  sorry

/-- **The `L^p` solution of `Δu = f`** (p. 580: "given a function `f` (`= R(μ)`) with
`δ² f ∈ L^p(Ω)` there is `u ∈ L^p(Ω)` such that `Δu = f` in the distribution sense, with
`∫_Ω |u|^p ≤ M ∫_Ω δ^{2p} |f|^p`"), `1 ≤ p < ∞`; here `u = S f`. -/
theorem exists_solution_of_memLp (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {p : ℝ}
    (hp : 1 ≤ p) :
    ∃ M : ℝ, ∀ f : E → ℝ,
      MemLp (fun x ↦ bdist Ω x ^ 2 * f x) (ENNReal.ofReal p) (volume.restrict Ω) →
        ∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧
          (∀ Φ : E → ℝ, IsTestFunction Ω Φ → ∫ y, u y * Δ Φ y = ∫ x in Ω, f x * Φ x) ∧
          ∫⁻ y in Ω, ‖u y‖ₑ ^ p ≤ ENNReal.ofReal M * ∫⁻ x in Ω, ‖bdist Ω x ^ 2 * f x‖ₑ ^ p :=
  sorry

end BrOC
