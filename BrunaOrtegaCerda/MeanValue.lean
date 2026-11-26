/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.WeakLaplacian

/-!
# The mean-value identity and inequality for `Δu = μ`; Weyl's lemma; Liouville (M02)

See `blueprint/M02_WeakLaplacian.md` §4–§7.  This replaces the pointwise Green decomposition of the
paper (§3.3, p. 576) by radial test functions (README §2.7).

* `twoRadiiKernel r R = ψ_{r,R} = Γ_R − Γ_r`: smooth, `≥ 0`, supported in `B̄(0, R)`,
  `Δψ_{r,R} = η_R − η_r`.
* For **every** `x` with `B̄(x, R) ⊆ Ω`: `u * η_R(x) − u * η_r(x) = ∫ ψ_{r,R}(x − y) dμ(y)`; in
  particular `r ↦ u * η_r(x)` is nondecreasing.
* `meanValueKernel R = ψ_{0,R} = Γ_R − Γ` (`ℝ≥0∞`-valued, `= ∞` at `0`), and for a.e. `x`:
  `u(x) ≤ u * η_R(x)` and `∫ ψ_{0,R}(x − y) dμ(y) = u * η_R(x) − u(x)` for all `R` with
  `B̄(x, R) ⊆ Ω` (Lebesgue differentiation and monotone convergence).
* Lower bounds of `ψ_{0,R}` on `B(0, τR)`, `τ < 1`: `≳ |z|^{2−n}` and `≳ ∫_{|z|}^{τR} s^{1−n} ds`
  (`= log(τR/|z|)` when `n = 2`); monotonicity in `R`; limits as `R → ∞`.
* The **mean-value inequality** a.e., in the two forms used later:
  `c ∫_{B(x,τR)} |x − y|^{2−n} dμ(y) ≤ u * η_R(x) − u(x)` (§3.3) and
  `c ∫₀^{τR} μ(B(x,t)) t^{1−n} dt ≤ u * η_R(x) − u(x)` (condition (2) of §3.6).
* **Weyl's lemma** on `E`, the mean-value property of harmonic functions, and **Liouville**:
  a weakly harmonic `u ∈ L^p(E)`, `1 ≤ p < ∞`, vanishes a.e.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

/-! ## Layer-cake identity (general normed space) -/

/-- **Layer-cake identity** (Tonelli):
`∫₀^ρ μ(B(x,t)) t^{1−n} dt = ∫_{B(x,ρ)} ∫_{|x−y|}^{ρ} s^{1−n} ds dμ(y)`
(for `n = 2` the inner integral is `log(ρ/|x − y|)`). -/
theorem lintegral_measure_ball_mul_rpow_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [OpensMeasurableSpace F] (μ : Measure F) [SFinite μ] (x : F) (ρ : ℝ) :
    ∫⁻ t in Ioo 0 ρ, μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ F : ℝ)) =
      ∫⁻ y in ball x ρ,
        (∫⁻ s in Ioo ‖x - y‖ ρ, ENNReal.ofReal s ^ (1 - (finrank ℝ F : ℝ))) ∂μ :=
  sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## The two-radii kernel `ψ_{r,R}` -/

/-- `ψ_{r,R} = Γ_R − Γ_r`, with `Δψ_{r,R} = η_R − η_r`. -/
def twoRadiiKernel (r R : ℝ) (z : E) : ℝ :=
  fundSolReg R z - fundSolReg r z

theorem contDiff_twoRadiiKernel (r R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (twoRadiiKernel (E := E) r R) :=
  sorry

theorem laplacian_twoRadiiKernel [Nontrivial E] (r R : ℝ) (z : E) :
    Δ (twoRadiiKernel (E := E) r R) z = mollifier R z - mollifier r z :=
  sorry

theorem twoRadiiKernel_nonneg [Nontrivial E] {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (z : E) :
    0 ≤ twoRadiiKernel r R z :=
  sorry

theorem twoRadiiKernel_eq_zero [Nontrivial E] {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) {z : E}
    (hz : R ≤ ‖z‖) : twoRadiiKernel r R z = 0 :=
  sorry

theorem tsupport_twoRadiiKernel_subset [Nontrivial E] {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    tsupport (twoRadiiKernel (E := E) r R) ⊆ closedBall 0 R :=
  sorry

/-- `ψ_{r,R}` increases as `r` decreases. -/
theorem twoRadiiKernel_anti [Nontrivial E] {r r' R : ℝ} (hr' : 0 < r') (hr'r : r' ≤ r) (z : E) :
    twoRadiiKernel r R z ≤ twoRadiiKernel r' R z :=
  sorry

/-- For `r ≤ ‖z‖`, `ψ_{r,R}(z) = Γ_R(z) − Γ(z)`. -/
theorem twoRadiiKernel_eq_of_le [Nontrivial E] {r R : ℝ} (hr : 0 < r) {z : E} (hz : r ≤ ‖z‖) :
    twoRadiiKernel r R z = fundSolReg R z - fundSol z :=
  sorry

/-! ## The two-radii identity (every `x`) -/

variable {Ω : Set E} {u : E → ℝ} {μ : Measure E}

/-- **Mollified Green identity**: if `Δu = μ` weakly on `Ω`, `0 < r ≤ R` and `B̄(x, R) ⊆ Ω`,
then `u * η_R(x) − u * η_r(x) = ∫ ψ_{r,R}(x − y) dμ(y)`, for every such `x`. -/
theorem IsWeakLaplacian.mollify_sub_mollify [Nontrivial E] (h : IsWeakLaplacian Ω u μ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) {x : E} (hx : closedBall x R ⊆ Ω) :
    mollify R u x - mollify r u x = ∫ y, twoRadiiKernel r R (x - y) ∂μ :=
  sorry

/-- The same identity in `ℝ≥0∞` (the kernel is nonnegative and `μ`-integrable). -/
theorem IsWeakLaplacian.ofReal_mollify_sub_mollify [Nontrivial E] (h : IsWeakLaplacian Ω u μ)
    (hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) {x : E}
    (hx : closedBall x R ⊆ Ω) :
    ENNReal.ofReal (mollify R u x - mollify r u x) =
      ∫⁻ y, ENNReal.ofReal (twoRadiiKernel r R (x - y)) ∂μ :=
  sorry

/-- `r ↦ u * η_r(x)` is nondecreasing on `(0, R]` when `Δu = μ ≥ 0` and `B̄(x, R) ⊆ Ω`. -/
theorem IsWeakLaplacian.mollify_mono [Nontrivial E] (h : IsWeakLaplacian Ω u μ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) {x : E} (hx : closedBall x R ⊆ Ω) :
    mollify r u x ≤ mollify R u x :=
  sorry

/-- For a weakly harmonic `u`, `u * η_r(x) = u * η_R(x)` whenever `0 < r ≤ R` and `B̄(x, R) ⊆ Ω`. -/
theorem IsWeakLaplacian.mollify_eq_of_zero [Nontrivial E] (h : IsWeakLaplacian Ω u 0) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) {x : E} (hx : closedBall x R ⊆ Ω) :
    mollify r u x = mollify R u x :=
  sorry

/-! ## The kernel `ψ_{0,R} = Γ_R − Γ` -/

/-- `ψ_{0,R} = sup_{0 < r ≤ R} ψ_{r,R} = lim_{r → 0⁺} ψ_{r,R}`, an `ℝ≥0∞`-valued kernel.  It equals
`Γ_R − Γ` off the origin (`meanValueKernel_of_ne`) and `∞` at the origin when `n ≥ 2`
(`meanValueKernel_zero`). -/
def meanValueKernel (R : ℝ) (z : E) : ℝ≥0∞ :=
  ⨆ r ∈ Ioc 0 R, ENNReal.ofReal (twoRadiiKernel r R z)

theorem ofReal_twoRadiiKernel_le_meanValueKernel {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (z : E) :
    ENNReal.ofReal (twoRadiiKernel r R z) ≤ meanValueKernel R z :=
  sorry

/-- The supremum defining `ψ_{0,R}` is attained along `r_k = R/(k+1)`. -/
theorem iSup_ofReal_twoRadiiKernel_eq [Nontrivial E] {R : ℝ} (hR : 0 < R) (z : E) :
    ⨆ k : ℕ, ENNReal.ofReal (twoRadiiKernel (R / (k + 1)) R z) = meanValueKernel R z :=
  sorry

/-- Value at the origin by continuity: if `a ≤ ψ_{r,R}(z)` whenever `0 < ‖z‖ ≤ r`, then
`a ≤ ψ_{r,R}(0)`. -/
theorem le_twoRadiiKernel_zero [Nontrivial E] {r R a : ℝ} (hr : 0 < r)
    (h : ∀ z : E, z ≠ 0 → ‖z‖ ≤ r → a ≤ twoRadiiKernel r R z) :
    a ≤ twoRadiiKernel r R (0 : E) :=
  sorry

theorem meanValueKernel_of_ne [Nontrivial E] {R : ℝ} (hR : 0 < R) {z : E} (hz : z ≠ 0) :
    meanValueKernel R z = ENNReal.ofReal (fundSolReg R z - fundSol z) :=
  sorry

theorem meanValueKernel_zero (hn : 2 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R) :
    meanValueKernel R (0 : E) = ∞ :=
  sorry

theorem meanValueKernel_eq_zero [Nontrivial E] {R : ℝ} {z : E} (hz : R ≤ ‖z‖) :
    meanValueKernel R z = 0 :=
  sorry

theorem measurable_meanValueKernel (R : ℝ) : Measurable (meanValueKernel (E := E) R) :=
  sorry

/-- `ψ_{r,R}(z) ↑ ψ_{0,R}(z)` as `r ↓ 0`, for every `z` (including `z = 0`). -/
theorem tendsto_ofReal_twoRadiiKernel [Nontrivial E] {R : ℝ} (hR : 0 < R) (z : E) :
    Tendsto (fun r ↦ ENNReal.ofReal (twoRadiiKernel r R z)) (𝓝[>] 0)
      (𝓝 (meanValueKernel R z)) :=
  sorry

/-- `ψ_{0,R}` is nondecreasing in `R`. -/
theorem meanValueKernel_mono [Nontrivial E] {R R' : ℝ} (hR : 0 < R) (hRR' : R ≤ R') (z : E) :
    meanValueKernel R z ≤ meanValueKernel R' z :=
  sorry

/-- Lower bound in the form of condition (2): for `τ < 1` there is `c > 0` with
`c ∫_{|z|}^{τR} s^{1−n} ds ≤ ψ_{0,R}(z)` for `|z| < τR` (for `n = 2` the integral is
`log(τR/|z|)`; for `z = 0` and `n ≥ 2` both sides are `∞`; for `τ ≤ 0` there is no such `z`). -/
theorem exists_le_meanValueKernel_lintegral [Nontrivial E] {τ : ℝ} (hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R → ∀ z : E, ‖z‖ < τ * R →
      ENNReal.ofReal c * ∫⁻ s in Ioo ‖z‖ (τ * R), ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) ≤
        meanValueKernel R z :=
  sorry

/-- Lower bound in the form of §3.3: for `0 < τ < 1` there is `c > 0` with
`c |z|^{2−n} ≤ ψ_{0,R}(z)` for `|z| < τR` (`|z|^{2−n} = 1` when `n = 2`). -/
theorem exists_le_meanValueKernel_rpow [Nontrivial E] {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R → ∀ z : E, ‖z‖ < τ * R →
      ENNReal.ofReal c * ‖z‖ₑ ^ (2 - (finrank ℝ E : ℝ)) ≤ meanValueKernel R z :=
  sorry

/-- For `n ≥ 3`, `ψ_{0,R}(z) → −Γ(z) = |z|^{2−n}/((n − 2)σ_n)` as `R → ∞`. -/
theorem tendsto_meanValueKernel_atTop_of_three_le (hn : 3 ≤ finrank ℝ E) {z : E} (hz : z ≠ 0) :
    Tendsto (fun R ↦ meanValueKernel R z) atTop (𝓝 (ENNReal.ofReal (-fundSol z))) :=
  sorry

/-- For `n = 2`, `ψ_{0,R}(z) → ∞` as `R → ∞`. -/
theorem tendsto_meanValueKernel_atTop_of_eq_two (hn : finrank ℝ E = 2) (z : E) :
    Tendsto (fun R ↦ meanValueKernel R z) atTop (𝓝 ∞) :=
  sorry

/-! ## The a.e. mean-value identity -/

/-- **Mean-value identity.**  If `Δu = μ` weakly on `Ω` (`μ` finite on the compact subsets of
`Ω`), then for a.e. `x` and every `R > 0` with `B̄(x, R) ⊆ Ω`:
`u(x) ≤ u * η_R(x)` and `∫ ψ_{0,R}(x − y) dμ(y) = u * η_R(x) − u(x)`.
(The exceptional set is the set of non-Lebesgue points of `u`; it does not depend on `R`.) -/
theorem IsWeakLaplacian.ae_mollify_sub_eq_lintegral [Nontrivial E] (h : IsWeakLaplacian Ω u μ)
    (hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞) :
    ∀ᵐ x, ∀ R, 0 < R → closedBall x R ⊆ Ω →
      u x ≤ mollify R u x ∧
        ∫⁻ y, meanValueKernel R (x - y) ∂μ = ENNReal.ofReal (mollify R u x - u x) :=
  sorry

/-- **Mean-value inequality**, §3.3 form: for `0 < τ < 1` there is `c > 0` (depending on `τ` and
`E`) such that, whenever `Δu = μ` weakly on `Ω`, for a.e. `x` and every `R > 0` with
`B̄(x, R) ⊆ Ω`: `c ∫_{B(x,τR)} |x − y|^{2−n} dμ(y) ≤ u * η_R(x) − u(x)`. -/
theorem exists_ae_lintegral_edist_rpow_le [Nontrivial E] {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Set E) (u : E → ℝ) (μ : Measure E), IsWeakLaplacian Ω u μ →
      (∀ K, IsCompact K → K ⊆ Ω → μ K < ∞) →
      ∀ᵐ x, ∀ R, 0 < R → closedBall x R ⊆ Ω →
        ENNReal.ofReal c * ∫⁻ y in ball x (τ * R), edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ ≤
          ENNReal.ofReal (mollify R u x - u x) :=
  sorry

/-- **Mean-value inequality**, condition (2) form: for `τ < 1` there is `c > 0` such that,
whenever `Δu = μ` weakly on `Ω`, for a.e. `x` and every `R > 0` with `B̄(x, R) ⊆ Ω`:
`c ∫₀^{τR} μ(B(x,t)) t^{1−n} dt ≤ u * η_R(x) − u(x)` (the left side is `0` for `τ ≤ 0`). -/
theorem exists_ae_lintegral_measure_ball_le [Nontrivial E] {τ : ℝ} (hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Set E) (u : E → ℝ) (μ : Measure E), IsWeakLaplacian Ω u μ →
      (∀ K, IsCompact K → K ⊆ Ω → μ K < ∞) →
      ∀ᵐ x, ∀ R, 0 < R → closedBall x R ⊆ Ω →
        ENNReal.ofReal c *
            ∫⁻ t in Ioo 0 (τ * R), μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) ≤
          ENNReal.ofReal (mollify R u x - u x) :=
  sorry

/-! ## Weyl's lemma, harmonic functions, Liouville -/

/-- **Weyl's lemma** on `E`: a weakly harmonic `u ∈ L¹_loc(Ω)` agrees a.e. on `Ω` with a smooth
harmonic function. -/
theorem IsWeakLaplacian.exists_harmonic_ae_eq [Nontrivial E] (hΩ : IsOpen Ω)
    (h : IsWeakLaplacian Ω u 0) :
    ∃ v : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v Ω ∧ HarmonicOnNhd v Ω ∧ u =ᵐ[volume.restrict Ω] v :=
  sorry

/-- **Mean-value property** of harmonic functions: `v * η_R(x) = v(x)` when `B̄(x, R) ⊆ Ω`. -/
theorem mollify_eq_of_harmonicOnNhd [Nontrivial E] (hΩ : IsOpen Ω) {v : E → ℝ}
    (hv : HarmonicOnNhd v Ω) {R : ℝ} (hR : 0 < R) {x : E} (hx : closedBall x R ⊆ Ω) :
    mollify R v x = v x :=
  sorry

/-- **Liouville**: a weakly harmonic function on `E` in `L^p(E)`, `1 ≤ p < ∞`, vanishes a.e. -/
theorem IsWeakLaplacian.ae_eq_zero_of_memLp [Nontrivial E] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) (h : IsWeakLaplacian univ u 0) (hu : MemLp u p) : u =ᵐ[volume] 0 :=
  sorry

/-- **Liouville** for harmonic functions: a harmonic `v ∈ L^p(E)`, `1 ≤ p < ∞`, is `0`. -/
theorem eq_zero_of_harmonicOnNhd_of_memLp [Nontrivial E] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {v : E → ℝ} (hv : HarmonicOnNhd v univ) (hu : MemLp v p) : v = 0 :=
  sorry

end BrOC
