/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.MeanValue
public import BrunaOrtegaCerda.Domain.Distance

/-!
# The Green function of the unit ball (M10)

See `blueprint/M10_Theorem35.md` §1.  J. Bruna, J. Ortega-Cerdà, Ann. SNS Pisa (1997), p. 581.

With `Γ = fundSol` (`ΔΓ = δ₀`, `Γ(x) = Γ̃(‖x‖²)`, `Γ̃ = fundProfile E`) and
`[x, y]² = ‖x − y‖² + (1 − ‖x‖²)(1 − ‖y‖²)` (which is `‖‖y‖ x − y/‖y‖‖²` for `y ≠ 0`, Kelvin
reflection), the Green function of `B = B(0, 1)` is
`G(x, y) = Γ̃(‖x − y‖²) − Γ̃([x, y]²)`; it is symmetric, `≤ 0` on `B̄ × B̄` off the diagonal, and
`Δ_x G(·, y) = δ_y` on `B` for `y ∈ B`.

* the reflected term `x ↦ Γ̃([x, y]²)` is harmonic on `B` (`harmonicOnNhd_ballGreenReg`);
* **representation** `∫ G(x, y) ΔΦ(x) dx = Φ(y)` for test functions on `B`
  (`integral_ballGreen_mul_laplacian`);
* **one formula for all `n`**: `−G(x, y) = σ_n⁻¹ ∫_{|x−y|}^{[x,y]} s^{1−n} ds`
  (`ofReal_neg_ballGreen_eq`), from which:
  - far bound `|G(x, y)| ≤ (2/σ_n) δ(x)δ(y)|x − y|^{−n}` (`enorm_ballGreen_le_far`);
  - near bound `|G(x, y)| ≤ C ∫_{|x−y|}^{λδ(x)} s^{1−n} ds` for `|x − y| < λδ(x)/2`
    (`exists_enorm_ballGreen_le_near`; this corrects the printed `n = 2` estimate, NOTEBOOK N10-1);
  - `∫_B |G(x, y)| dx ≤ 9/(2n)` (`lintegral_enorm_ballGreen_le`).
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `[x, y]² = ‖x − y‖² + (1 − ‖x‖²)(1 − ‖y‖²)`. -/
def ballBracketSq (x y : E) : ℝ :=
  ‖x - y‖ ^ 2 + (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)

/-- The **Green function of the unit ball** (sign of `fundSol`: `Δ_x G(·, y) = δ_y`, `G ≤ 0`):
`G(x, y) = Γ̃(‖x − y‖²) − Γ̃([x, y]²)`.  On the diagonal it has a junk (finite) value. -/
def ballGreen (x y : E) : ℝ :=
  fundProfile E (‖x - y‖ ^ 2) - fundProfile E (ballBracketSq x y)

/-! ## Kelvin reflection and harmonicity of the regular part -/

/-- Kelvin reflection: `[x, y]² = ‖‖y‖ x − ‖y‖⁻¹ y‖²` for `y ≠ 0`. -/
theorem ballBracketSq_eq_norm_sq {y : E} (hy : y ≠ 0) (x : E) :
    ballBracketSq x y = ‖‖y‖ • x - ‖y‖⁻¹ • y‖ ^ 2 :=
  sorry

/-- `G(x, y) = Γ(x − y) − Γ̃([x, y]²)`. -/
theorem ballGreen_eq_fundSol_sub (x y : E) :
    ballGreen x y = fundSol (x - y) - fundProfile E (ballBracketSq x y) :=
  sorry

/-- The regular part `x ↦ Γ̃([x, y]²)` is harmonic on `B` for `y ∈ B` (it is `Γ(‖y‖(x − y*))`,
`y* = y/‖y‖²` outside `B̄`, for `y ≠ 0`, and constant for `y = 0`). -/
theorem harmonicOnNhd_ballGreenReg {y : E} (hy : y ∈ ball (0 : E) 1) :
    HarmonicOnNhd (fun x ↦ fundProfile E (ballBracketSq x y)) (ball (0 : E) 1) :=
  sorry

/-- **Representation formula** on the ball: `∫ G(x, y) ΔΦ(x) dx = Φ(y)` for a test function `Φ`
on `B` and `y ∈ B`. -/
theorem integral_ballGreen_mul_laplacian [Nontrivial E] {Φ : E → ℝ}
    (hΦ : IsTestFunction (ball (0 : E) 1) Φ) {y : E} (hy : y ∈ ball (0 : E) 1) :
    ∫ x, ballGreen x y * Δ Φ x = Φ y :=
  sorry

/-! ## The kernel identity and the estimates -/

/-- `Γ̃(b²) − Γ̃(a²) = σ_n⁻¹ ∫_a^b s^{1−n} ds` for `0 < a ≤ b` (`Γ̃'(t) = t^{−n/2}/(2σ_n)`). -/
theorem fundProfile_sq_sub_fundProfile_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    fundProfile E (b ^ 2) - fundProfile E (a ^ 2) =
      (sphereArea E)⁻¹ * ∫ s in a..b, s ^ (1 - (finrank ℝ E : ℝ)) :=
  sorry

/-- **The kernel identity**: for `x ≠ y` in `B̄`,
`−G(x, y) = σ_n⁻¹ ∫_{|x−y|}^{[x,y]} s^{1−n} ds` (in `ℝ≥0∞`). -/
theorem ofReal_neg_ballGreen_eq {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) :
    ENNReal.ofReal (-ballGreen x y) =
      ENNReal.ofReal (sphereArea E)⁻¹ *
        ∫⁻ s in Ioo ‖x - y‖ √(ballBracketSq x y), ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) :=
  sorry

/-- `G ≤ 0` on `B̄ × B̄` off the diagonal. -/
theorem ballGreen_nonpos {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) :
    ballGreen x y ≤ 0 :=
  sorry

/-- **Far bound**: `|G(x, y)| ≤ (2/σ_n)(1 − ‖x‖)(1 − ‖y‖)|x − y|^{−n}` for `x ≠ y` in `B̄`. -/
theorem enorm_ballGreen_le_far {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) :
    ‖ballGreen x y‖ₑ ≤
      ENNReal.ofReal (2 / sphereArea E) * ENNReal.ofReal (1 - ‖x‖) * ENNReal.ofReal (1 - ‖y‖) *
        edist x y ^ (-(finrank ℝ E : ℝ)) :=
  sorry

/-- `∫₀^ρ s^q ds = ∞` for `q ≤ −1` and `ρ > 0`.  (The same fact with the integrand
`ENNReal.ofReal (s ^ q)` is M03's `BrOC.Harmonic.lintegral_Ioo_rpow_eq_top`, in a plain file that
this module cannot import; the two integrands agree on `Ioo 0 ρ` by
`ENNReal.ofReal_rpow_of_pos`.) -/
theorem lintegral_Ioo_zero_ofReal_rpow_eq_top {q : ℝ} (hq : q ≤ -1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ s in Ioo 0 ρ, ENNReal.ofReal s ^ q = ∞ :=
  sorry

/-- Splitting the kernel: for `q ≤ 0`, `0 ≤ r < ρ/2`, `1 ≤ K` and `b ≤ Kρ`,
`∫_r^b s^q ds ≤ (2K − 1) ∫_r^ρ s^q ds` (the piece `∫_ρ^{Kρ} ≤ (K − 1)ρ^{q+1}` is at most
`2(K − 1) ∫_{ρ/2}^ρ`). -/
theorem lintegral_Ioo_rpow_le_of_le_mul {q r ρ b K : ℝ} (hq : q ≤ 0) (hr : 0 ≤ r)
    (hrρ : r < ρ / 2) (hK : 1 ≤ K) (hb : b ≤ K * ρ) :
    ∫⁻ s in Ioo r b, ENNReal.ofReal s ^ q ≤
      ENNReal.ofReal (2 * K - 1) * ∫⁻ s in Ioo r ρ, ENNReal.ofReal s ^ q :=
  sorry

/-- Near the diagonal `[x, y]` is comparable to `δ(x)`: if `‖x‖ < 1`, `0 < λ < 1` and
`‖x − y‖ < (λ/2)(1 − ‖x‖)`, then `[x, y] ≤ √(1/4 + 6/λ²) · λ(1 − ‖x‖)`. -/
theorem sqrt_ballBracketSq_le {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {x y : E} (hx : ‖x‖ < 1)
    (hxy : ‖x - y‖ < lam / 2 * (1 - ‖x‖)) :
    √(ballBracketSq x y) ≤ √(1 / 4 + 6 / lam ^ 2) * (lam * (1 - ‖x‖)) :=
  sorry

/-- **Near bound**: for `0 < λ < 1` there is `C > 0` with
`|G(x, y)| ≤ C ∫_{|x−y|}^{λδ(x)} s^{1−n} ds` whenever `x ∈ B` and `|x − y| < (λ/2) δ(x)`
(including `y = x`, where the right side is `∞` since `n ≥ 2`). -/
theorem exists_enorm_ballGreen_le_near (hn : 2 ≤ finrank ℝ E) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ ball (0 : E) 1, ∀ y : E,
      ‖x - y‖ < lam / 2 * bdist (ball (0 : E) 1) x →
        ‖ballGreen x y‖ₑ ≤
          ENNReal.ofReal C * ∫⁻ s in Ioo ‖x - y‖ (lam * bdist (ball (0 : E) 1) x),
            ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) :=
  sorry

/-- **Uniform `L¹` bound in the first variable**: `∫_B |G(x, y)| dx ≤ 9/(2n)` for `y ∈ B`. -/
theorem lintegral_enorm_ballGreen_le [Nontrivial E] {y : E} (hy : y ∈ ball (0 : E) 1) :
    ∫⁻ x in ball (0 : E) 1, ‖ballGreen x y‖ₑ ≤ ENNReal.ofReal (9 / (2 * finrank ℝ E)) :=
  sorry

/-- `G` is jointly measurable. -/
theorem measurable_ballGreen : Measurable (Function.uncurry (ballGreen (E := E))) :=
  sorry

end BrOC
