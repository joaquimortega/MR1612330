/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Harmonic.Tent

/-!
# M04 (part 2): Lemma 3.2

Blueprint: `blueprint/M04_Theorem21.md`, §§4–6.  Paper: p. 575.

**Lemma 3.2.** For `1 < p < ∞` there is `C_p` such that, for every positive measure `μ` and every
ball `B(a, ε)`,
`∫_{B(a,ε)} (∫_{|x−y|≤ε} |x − y|^{2−n} dμ(y))^p dx`
`≤ C_p ∫_{B(a,3ε)} (sup_{0<r≤5ε} μ(B(x,r))/r^{n−2})^p dx`.

The paper states it for `a = 0` and `μ` supported in `B(0, 8ε)`; the support condition is not needed
(the left side only sees `μ` on `B(a, 2ε)` and the right side is monotone in `μ`), nor is `ε > 0`
or any condition on `n` (NOTEBOOK S-entry).  The proof is the paper's: the truncated lift
`μ̃ = 1_{B(a,2ε)} μ ⊗ 1_{(0,ε)}(t) t dt` lives on the tent over `B(a, 3ε)`, the inner integral is
`≤ (n − 2) A(μ̃)(x) + ε^{2−n} μ(B̄(x, ε))` (E-16), and `C(μ̃) ≲ sup_{r ≤ 5ε} μ(B(x,r)) r^{2−n}` on
`B(a, 3ε)`.  The localized `A`–`C` estimate of M03 replaces the paper's tail estimate for
`|x| > 3ε`.
-/

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

noncomputable section

namespace BrOC

open Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The truncated fractional maximal function `sup_{0 < r ≤ R} μ(B(x, r)) r^{2−n}` (the right-hand
side of Lemma 3.2 with `R = 5ε`; `localMaximal Ω λ μ x` is the case `R = λ δ(x)`). -/
def truncMaximal (μ : Measure E) (R : ℝ) (x : E) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : r ∈ Ioc 0 R), μ (ball x r) * ENNReal.ofReal r ^ (2 - (finrank ℝ E : ℝ))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem localMaximal_eq_truncMaximal (Ω : Set E) (lam : ℝ) (μ : Measure E) (x : E) :
    localMaximal Ω lam μ x = truncMaximal μ (lam * bdist Ω x) x :=
  rfl

/-- The weight `1_{(0,ε)}(t) t dt`. -/
def localWeight (ε : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 ε)).withDensity fun t ↦ ENNReal.ofReal t

instance (ε : ℝ) : SFinite (localWeight ε) := by
  unfold localWeight; infer_instance

/-- The truncated lift `μ̃ = 1_{B(a,2ε)} μ ⊗ 1_{(0,ε)}(t) t dt` of the proof of Lemma 3.2. -/
def localLift (a : E) (ε : ℝ) (μ : Measure E) : Measure (E × ℝ) :=
  (μ.restrict (ball a (2 * ε))).prod (localWeight ε)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `μ̃` is s-finite as soon as `μ(B(a, 2ε)) < ∞` (then `1_{B(a,2ε)} μ` is finite). -/
theorem sFinite_localLift {a : E} {ε : ℝ} {μ : Measure E} (h : μ (ball a (2 * ε)) < ∞) :
    SFinite (localLift a ε μ) := by
  sorry

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `μ̃` lives on the tent over `B(a, 3ε)`: `B(y, t) ⊆ B(a, 3ε)` for `|y − a| < 2ε`, `t < ε`. -/
theorem localLift_tent_compl (a : E) (ε : ℝ) (μ : Measure E) :
    localLift a ε μ (tent (ball a (3 * ε)))ᶜ = 0 := by
  sorry

/-- `∫_{(0, r] ∩ (0, ε)} t dt ≤ r² / 2`. -/
theorem localWeight_Ioc_le (ε r : ℝ) :
    localWeight ε (Ioc 0 r) ≤ ENNReal.ofReal (r ^ 2 / 2) := by
  sorry

/-- `∫_0^ε t dt ≤ ε² / 2` (equality for `ε ≥ 0`). -/
theorem localWeight_univ_le (ε : ℝ) : localWeight ε univ ≤ ENNReal.ofReal (ε ^ 2 / 2) := by
  sorry

/-- The one-dimensional inequality behind the first display of the proof (corrected, E-16):
for `0 ≤ d ≤ ε`, `d^{2−m} ≤ (m − 2)⁺ ∫_d^ε t^{1−m} dt + ε^{2−m}` (equality for `m > 2`, `d > 0`). -/
theorem ofReal_rpow_two_sub_le {m d ε : ℝ} (hd : 0 ≤ d) (hdε : d ≤ ε) :
    ENNReal.ofReal d ^ (2 - m) ≤
      ENNReal.ofReal (m - 2) * ∫⁻ t in Ioo d ε, ENNReal.ofReal (t ^ (1 - m)) +
        ENNReal.ofReal ε ^ (2 - m) := by
  sorry

omit [FiniteDimensional ℝ E] in
/-- The inner integral of Lemma 3.2 is bounded by the cone integral of the truncated lift plus a
boundary term: for `x ∈ B(a, ε)`,
`∫_{|x−y|≤ε} |x−y|^{2−n} dμ(y) ≤ (n−2)⁺ A(μ̃)(x) + ε^{2−n} μ(B̄(x, ε))`. -/
theorem lintegral_closedBall_le_coneIntegral (a : E) (ε : ℝ) (μ : Measure E) {x : E}
    (hx : x ∈ ball a ε) :
    ∫⁻ y in closedBall x ε, edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ ≤
      ENNReal.ofReal (finrank ℝ E - 2) * coneIntegral (localLift a ε μ) x +
        ENNReal.ofReal ε ^ (2 - (finrank ℝ E : ℝ)) * μ (closedBall x ε) := by
  sorry

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Each admissible radius gives a bound: `μ(B(x, ρ)) ≤ S(x) ρ^{n−2}` for `0 < ρ ≤ R`, where
`S = truncMaximal μ R`. -/
theorem measure_ball_le_truncMaximal (μ : Measure E) (x : E) {R ρ : ℝ} (hρ : 0 < ρ)
    (hρR : ρ ≤ R) :
    μ (ball x ρ) ≤ truncMaximal μ R x * ENNReal.ofReal ρ ^ ((finrank ℝ E : ℝ) - 2) := by
  sorry

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The boundary term is controlled by the truncated maximal function (radius `2ε ≤ 5ε`). -/
theorem boundary_le_truncMaximal {ε : ℝ} (hε : 0 < ε) (μ : Measure E) (x : E) :
    ENNReal.ofReal ε ^ (2 - (finrank ℝ E : ℝ)) * μ (closedBall x ε) ≤
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - 2)) * truncMaximal μ (5 * ε) x := by
  sorry

/-- `C(μ̃) ≲ sup_{r ≤ 5ε} μ(B(x,r)) r^{2−n}` on `B(a, 3ε)` (the paper: "for `|x| ≤ 3ε`,
`C(μ̃)(x) ≃ …`"; only `≲` holds and is needed). -/
theorem carlesonFn_localLift_le [Nontrivial E] {ε : ℝ} (a : E) (μ : Measure E) {x : E}
    (hx : x ∈ ball a (3 * ε)) :
    carlesonFn (localLift a ε μ) x ≤
      5 ^ finrank ℝ E / volume (ball (0 : E) 1) * truncMaximal μ (5 * ε) x := by
  sorry

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- If `μ(B(a, 2ε)) = ∞`, the right-hand side of Lemma 3.2 is infinite at every point of
`B(a, 3ε)` (since `B(a, 2ε) ⊆ B(x, 5ε)`). -/
theorem truncMaximal_eq_top {ε : ℝ} {μ : Measure E} {a x : E} (hx : x ∈ ball a (3 * ε))
    (h : μ (ball a (2 * ε)) = ∞) : truncMaximal μ (5 * ε) x = ∞ := by
  sorry

/-- **Lemma 3.2** (p. 575), for an arbitrary centre `a` (the paper: `a = 0`), without the
hypothesis that `μ` lives on `B(a, 8ε)`:
`∫_{B(a,ε)} (∫_{|x−y|≤ε} |x−y|^{2−n} dμ(y))^p dx`
`≤ C_p ∫_{B(a,3ε)} (sup_{0<r≤5ε} μ(B(x,r)) r^{2−n})^p dx`. -/
theorem lemma3_2 {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, ∀ (a : E) (ε : ℝ) (μ : Measure E),
      ∫⁻ x in ball a ε,
          (∫⁻ y in closedBall x ε, edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ) ^ p ≤
        ENNReal.ofReal C * ∫⁻ x in ball a (3 * ε),
          (⨆ (r : ℝ) (_ : r ∈ Ioc 0 (5 * ε)),
            μ (ball x r) * ENNReal.ofReal r ^ (2 - (finrank ℝ E : ℝ))) ^ p := by
  sorry

end BrOC
