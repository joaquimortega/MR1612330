/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.MeanValue
public import BrunaOrtegaCerda.Basic

/-!
# Subharmonic functions in `L^p(ℝⁿ)`: the claims of §2 before Theorem 2.1 (M11)

See `blueprint/M11_Section2.md`.  Paper: pp. 572–573 (TeX l. 91–137).

Throughout, `1 ≤ p < ∞` (`p : ℝ`, `MemLp u (ENNReal.ofReal p) volume`), `Δu = μ` weakly on `E`
(`IsWeakLaplacian univ u μ`) and `μ` is finite on compact sets.  Liouville, `u ≤ 0`, uniqueness
and the representation are false for `p = ∞` (constants, NOTEBOOK N11-1); claim 5 survives at
`p = ∞` (item 6).

1. A (weakly) harmonic function in `L^p(E)` vanishes (`harmonic_Lp_eq_zero`,
   `weakHarmonic_Lp_ae_eq_zero`, from M02's Liouville); hence `u` is determined by `μ`
   (`subharmonic_Lp_unique`).
2. `u ≤ 0` a.e. (`subharmonic_Lp_nonpos`).
3. `n = 2`: `u = 0` a.e. and `μ = 0` (`subharmonic_Lp_plane`).
4. `n ≥ 3`: `u` is the Newtonian potential, `−u = c_n T₂μ` a.e. with `c_n = 1/((n − 2)σ_n)`, so
   `T₂μ ∈ L^p`, and `p > n/(n − 2)` unless `μ = 0` (`subharmonic_Lp_newtonian`); conversely
   `−c_n T₂μ` solves `Δu = μ` whenever `T₂μ ∈ L^p` (`subharmonic_Lp_of_rieszPotential`).
5. Hence, for `n ≥ 3`, a subharmonic `u ∈ L^p(E)` with `Δu = μ` exists iff `T₂μ ∈ L^p(E)`
   (`exists_subharmonic_Lp_iff`); for `n = 2` iff `μ = 0`.
6. `p = ∞` (p. 571 announces `1 ≤ p ≤ ∞`): a bounded `u` with `Δu = μ` exists iff `T₂μ` is
   bounded (`n ≥ 3`, `exists_subharmonic_Linfty_iff`), resp. iff `μ = 0` (`n = 2`,
   `exists_subharmonic_Linfty_iff_of_eq_two`): the bound `|u * η_R − u| ≲ ‖u‖_∞` replaces the
   limit `u * η_R → 0`.

**Route** (README §2.7, NOTEBOOK N11-2).  Instead of the Green decomposition in `B(0, R)` and the
least harmonic majorants `h_R`, we use M02's a.e. identity
`u * η_R(x) − u(x) = ∫ ψ_{0,R}(x − y) dμ(y)` (`IsWeakLaplacian.ae_mollify_sub_eq_lintegral`):
`u * η_R(x) → 0` as `R → ∞` (`p < ∞`), while `ψ_{0,R} = Γ_R − Γ` increases to `c_n |·|^{2−n}`
(`n ≥ 3`) or to `∞` (`n = 2`).  Monotone convergence gives `ofReal(−u(x)) = c_n T₂μ(x)`, resp.
`= ∞ · μ(E)`.  The converse uses Fubini and the representation formula `Φ = Γ * ΔΦ` (M01).
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## The Newtonian constant and the kernel `Γ` in terms of `edist` -/

variable (E) in
/-- `c_n = 1/((n − 2)σ_n)`: for `n ≥ 3`, `−Γ(z) = c_n |z|^{2−n}` (`neg_fundSol_eq`), so the
Newtonian potential `∫ Γ(x − y) dμ(y)` of `μ` is `−c_n T₂μ(x)`.  (The paper's `c_n` of p. 572 is
`−c_n`, NOTEBOOK N11-4.) -/
def newtonConst : ℝ :=
  (((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹

/-- `newtonConst` in the Mathlib terms of the main statements (`σ_n = n · vol(B(0,1))`). -/
theorem newtonConst_eq :
    newtonConst E = (((finrank ℝ E : ℝ) - 2) * (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹ :=
  rfl

theorem newtonConst_pos (hn : 3 ≤ finrank ℝ E) : 0 < newtonConst E :=
  sorry

/-- `−Γ(z) = c_n ‖z‖^{2−n}` for `n ≠ 2` (at `z = 0` both sides are `0`). -/
theorem neg_fundSol_eq (hn : finrank ℝ E ≠ 2) (z : E) :
    -fundSol z = newtonConst E * ‖z‖ ^ (2 - (finrank ℝ E : ℝ)) :=
  sorry

/-- `Γ(x − y) = −c_n |x − y|^{2−n}` with the `ℝ≥0∞` power of `edist` (`n ≠ 2`; at `y = x` both
sides are `0`: `0 ^ (2 − n) = ∞` has `toReal = 0`). -/
theorem fundSol_sub_eq_neg_toReal (hn : finrank ℝ E ≠ 2) (x y : E) :
    fundSol (x - y) = -(newtonConst E * (edist x y ^ (2 - (finrank ℝ E : ℝ))).toReal) :=
  sorry

theorem enorm_fundSol_sub_le (hn : 3 ≤ finrank ℝ E) (x y : E) :
    ‖fundSol (x - y)‖ₑ ≤ ENNReal.ofReal (newtonConst E) * edist x y ^ (2 - (finrank ℝ E : ℝ)) :=
  sorry

/-! ## Claims 1 and 2: harmonic functions vanish, subharmonic functions are nonpositive -/

/-- **§2, claim 1** (p. 572): a harmonic function in `L^p(E)`, `1 ≤ p < ∞`, vanishes. -/
theorem harmonic_Lp_eq_zero [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {h : E → ℝ}
    (hh : HarmonicOnNhd h univ) (hL : MemLp h (ENNReal.ofReal p) volume) : h = 0 :=
  eq_zero_of_harmonicOnNhd_of_memLp (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top hh hL

/-- **§2, claim 1**, weak form: a weakly harmonic `u ∈ L^p(E)`, `1 ≤ p < ∞`, vanishes a.e. -/
theorem weakHarmonic_Lp_ae_eq_zero [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    (h : IsWeakLaplacian univ u 0) (hu : MemLp u (ENNReal.ofReal p) volume) : u =ᵐ[volume] 0 :=
  h.ae_eq_zero_of_memLp (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top hu

/-- p. 572: "any subharmonic function `u` in `L^p(ℝⁿ)` is completely determined by its
Laplacian" (no finiteness of `μ` is needed). -/
theorem subharmonic_Lp_unique [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {u v : E → ℝ}
    {μ : Measure E} (hu : MemLp u (ENNReal.ofReal p) volume)
    (hv : MemLp v (ENNReal.ofReal p) volume) (huμ : IsWeakLaplacian univ u μ)
    (hvμ : IsWeakLaplacian univ v μ) : u =ᵐ[volume] v := by
  filter_upwards [weakHarmonic_Lp_ae_eq_zero hp (huμ.sub hvμ) (hu.sub hv)] with x hx
  exact sub_eq_zero.1 hx

/-- **§2, claim 2** (p. 572): a subharmonic `u ∈ L^p(E)`, `1 ≤ p < ∞`, is `≤ 0` a.e.
(`u ≤ u * η_R → 0`; no finiteness of `μ` is needed). -/
theorem subharmonic_Lp_nonpos [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} {μ : Measure E}
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    u ≤ᵐ[volume] 0 :=
  sorry

/-! ## The limit `R → ∞` of the mean-value identity -/

/-- **The limit identity** (any `n ≥ 1`): for a.e. `x`, `u(x) ≤ 0` and
`−u(x) = ∫ sup_k ψ_{0,k+1}(x − y) dμ(y)` (M02's identity with `R = k + 1 → ∞`, monotone
convergence, `u * η_R(x) → 0`). -/
theorem ae_ofReal_neg_eq_lintegral_iSup [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    ∀ᵐ x, u x ≤ 0 ∧
      ENNReal.ofReal (-u x) = ∫⁻ y, ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) (x - y) ∂μ :=
  sorry

/-- `n ≥ 3`: `sup_k ψ_{0,k+1}(z) = −Γ(z) = c_n |z|^{2−n}`, for every `z` (both sides are `∞` at
`z = 0`). -/
theorem iSup_meanValueKernel_of_three_le (hn : 3 ≤ finrank ℝ E) (z : E) :
    ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) z =
      ENNReal.ofReal (newtonConst E) * ‖z‖ₑ ^ (2 - (finrank ℝ E : ℝ)) :=
  sorry

/-- `n = 2`: `sup_k ψ_{0,k+1}(z) = ∞` for every `z`. -/
theorem iSup_meanValueKernel_of_eq_two (hn : finrank ℝ E = 2) (z : E) :
    ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) z = ∞ :=
  sorry

theorem lintegral_iSup_meanValueKernel_of_three_le (hn : 3 ≤ finrank ℝ E) (μ : Measure E)
    (x : E) :
    ∫⁻ y, ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) (x - y) ∂μ =
      ENNReal.ofReal (newtonConst E) * rieszPotential 2 μ x := by
  simp_rw [iSup_meanValueKernel_of_three_le hn, ← eDist_eq_eNorm_sub]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

theorem lintegral_iSup_meanValueKernel_of_eq_two (hn : finrank ℝ E = 2) (μ : Measure E)
    (x : E) :
    ∫⁻ y, ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) (x - y) ∂μ = ∞ * μ univ := by
  simp_rw [iSup_meanValueKernel_of_eq_two hn]
  exact lintegral_const ∞

/-! ## Claim 3: the plane -/

/-- **§2, claim 3** (p. 573): there are no nonzero subharmonic functions in `L^p(ℝ²)`,
`1 ≤ p < ∞`: if `Δu = μ` weakly on `E`, `dim E = 2`, `μ` finite on compact sets and
`u ∈ L^p(E)`, then `u = 0` a.e. and `μ = 0`. -/
theorem subharmonic_Lp_plane (hn : finrank ℝ E = 2) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    u =ᵐ[volume] 0 ∧ μ = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have H := ae_ofReal_neg_eq_lintegral_iSup hp hμ hu h
  simp_rw [lintegral_iSup_meanValueKernel_of_eq_two hn μ] at H
  have hμ0 : μ univ = 0 := by
    obtain ⟨x, -, hx⟩ := H.exists
    by_contra hne
    rw [ENNReal.top_mul hne] at hx
    exact ENNReal.ofReal_ne_top hx
  refine ⟨?_, Measure.measure_univ_eq_zero.1 hμ0⟩
  filter_upwards [H] with x ⟨hle, hx⟩
  rw [hμ0, mul_zero, ENNReal.ofReal_eq_zero] at hx
  exact le_antisymm hle (neg_nonpos.1 hx)

/-! ## Claim 4: `n ≥ 3`, Newtonian potentials -/

/-- **Newtonian representation** (p. 573), `ℝ≥0∞` form: for a.e. `x`, `u(x) ≤ 0` and
`−u(x) = c_n ∫ |x − y|^{2−n} dμ(y)`. -/
theorem ae_ofReal_neg_eq_rieszPotential (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p)
    {u : E → ℝ} {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    ∀ᵐ x, u x ≤ 0 ∧
      ENNReal.ofReal (-u x) = ENNReal.ofReal (newtonConst E) * rieszPotential 2 μ x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact (ae_ofReal_neg_eq_lintegral_iSup hp hμ hu h).mono fun x hx ↦
    ⟨hx.1, hx.2.trans (lintegral_iSup_meanValueKernel_of_three_le hn μ x)⟩

/-- `T₂μ ∈ L^p(E)` when `Δu = μ` for some `u ∈ L^p(E)`, `n ≥ 3`. -/
theorem lintegral_rieszPotential_rpow_lt_top_of_subharmonic (hn : 3 ≤ finrank ℝ E) {p : ℝ}
    (hp : 1 ≤ p) {u : E → ℝ} {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    ∫⁻ x, rieszPotential 2 μ x ^ p < ∞ :=
  sorry

/-- `T_α μ(x) < ∞` a.e. when `T_α μ ∈ L^p`, `p > 0`. -/
theorem ae_rieszPotential_lt_top {α p : ℝ} (hp : 0 < p) {μ : Measure E}
    (hT : ∫⁻ x, rieszPotential α μ x ^ p < ∞) : ∀ᵐ x, rieszPotential α μ x < ∞ :=
  sorry

omit [FiniteDimensional ℝ E] in
/-- `T_α μ(x) < ∞` forces `μ{x} = 0` when `α < n`. -/
theorem measure_singleton_eq_zero_of_rieszPotential_lt_top {α : ℝ} (hα : α < finrank ℝ E)
    {μ : Measure E} {x : E} (hx : rieszPotential α μ x < ∞) : μ {x} = 0 :=
  sorry

/-- The Newtonian potential as a Bochner integral: `∫ Γ(x − y) dμ(y) = −c_n T₂μ(x)` when
`T₂μ(x) < ∞`, `n ≥ 3`. -/
theorem integral_fundSol_eq_neg_rieszPotential (hn : 3 ≤ finrank ℝ E) {μ : Measure E} {x : E}
    (hx : rieszPotential 2 μ x < ∞) :
    ∫ y, fundSol (x - y) ∂μ = -(newtonConst E * (rieszPotential 2 μ x).toReal) :=
  sorry

/-- **§2, claim 4** (p. 573), with M01's normalisation: `u = Γ * μ` a.e., i.e.
`u(x) = ∫ Γ(x − y) dμ(y) = −c_n ∫ |x − y|^{2−n} dμ(y)` for a.e. `x`. -/
theorem subharmonic_Lp_ae_eq_integral_fundSol (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p)
    {u : E → ℝ} {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    u =ᵐ[volume] fun x ↦ ∫ y, fundSol (x - y) ∂μ :=
  sorry

/-! ### `p > n/(n − 2)` unless `μ = 0` -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem exists_measure_ball_pos {μ : Measure E} (hμ0 : μ ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ 0 < μ (ball (0 : E) ρ) :=
  sorry

omit [FiniteDimensional ℝ E] in
/-- Far from `B(a, ρ)`: `μ(B(a, ρ)) (2|x − a|)^{α−n} ≤ T_α μ(x)` when `ρ ≤ |x − a|`, `α ≤ n`. -/
theorem measure_ball_mul_le_rieszPotential {α : ℝ} (hα : α ≤ finrank ℝ E) (μ : Measure E)
    (a : E) {ρ : ℝ} {x : E} (hx : ρ ≤ dist a x) :
    μ (ball a ρ) * (2 * edist a x) ^ (α - finrank ℝ E) ≤ rieszPotential α μ x :=
  sorry

/-- `∫_{|x − y| ≥ ρ} |x − y|^{−s} dy = ∞` for `s ≤ n`, `ρ > 0`. -/
theorem lintegral_compl_ball_edist_rpow_eq_top [Nontrivial E] (x : E) {ρ s : ℝ} (hρ : 0 < ρ)
    (hs : s ≤ finrank ℝ E) : ∫⁻ y in (ball x ρ)ᶜ, edist x y ^ (-s) = ∞ :=
  sorry

/-- p. 573: "unless `μ` is identically zero, `|u(x)|` dominates `|x|^{2−n}` for large `|x|`". -/
theorem subharmonic_Lp_dominates (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) (hμ0 : μ ≠ 0) :
    ∃ C ρ : ℝ, 0 < C ∧ ∀ᵐ x, ρ ≤ ‖x‖ → C * ‖x‖ ^ (2 - (finrank ℝ E : ℝ)) ≤ |u x| :=
  sorry

/-- If `T₂μ ∈ L^p(E)`, `n ≥ 3`, `p > 0` and `μ ≠ 0`, then `p > n/(n − 2)`. -/
theorem div_lt_of_lintegral_rieszPotential_rpow_lt_top (hn : 3 ≤ finrank ℝ E) {p : ℝ}
    (hp : 0 < p) {μ : Measure E} (hμ0 : μ ≠ 0) (hT : ∫⁻ x, rieszPotential 2 μ x ^ p < ∞) :
    (finrank ℝ E : ℝ) / (finrank ℝ E - 2) < p :=
  sorry

/-- **§2, claim 4b** (p. 573): if `n ≥ 3` and there is a subharmonic `u ∈ L^p(E)` with
`Δu = μ ≠ 0`, then `p > n/(n − 2)`. -/
theorem subharmonic_Lp_exponent (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) (hμ0 : μ ≠ 0) :
    (finrank ℝ E : ℝ) / (finrank ℝ E - 2) < p :=
  div_lt_of_lintegral_rieszPotential_rpow_lt_top hn (by linarith) hμ0
    (lintegral_rieszPotential_rpow_lt_top_of_subharmonic hn hp hμ hu h)

/-- **§2, claim 4** (p. 573): for `n ≥ 3` and `1 ≤ p < ∞`, a subharmonic `u ∈ L^p(E)` with
`Δu = μ` (`μ` finite on compact sets) is the Newtonian potential of `μ`:
`u ≤ 0` and `−u(x) = c_n ∫ |x − y|^{2−n} dμ(y)` for a.e. `x`, `c_n = 1/((n − 2)σ_n)`,
`σ_n = n · vol(B(0,1))`; the Riesz potential `T₂μ` is in `L^p(E)`; and `p > n/(n − 2)` unless
`μ = 0`. -/
theorem subharmonic_Lp_newtonian (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    (∀ᵐ x, u x ≤ 0 ∧ ENNReal.ofReal (-u x) =
        ENNReal.ofReal
            ((((finrank ℝ E : ℝ) - 2) * (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹) *
          rieszPotential 2 μ x) ∧
      ∫⁻ x, rieszPotential 2 μ x ^ p < ∞ ∧
      (μ ≠ 0 → (finrank ℝ E : ℝ) / (finrank ℝ E - 2) < p) :=
  ⟨ae_ofReal_neg_eq_rieszPotential hn hp hμ hu h,
    lintegral_rieszPotential_rpow_lt_top_of_subharmonic hn hp hμ hu h,
    fun hμ0 ↦ subharmonic_Lp_exponent hn hp hμ hu h hμ0⟩

/-! ## The converse: Newtonian potentials in `L^p` solve `Δu = μ` -/

omit [FiniteDimensional ℝ E] in
/-- `T_α μ(x₀) < ∞` at one point forces `μ` to be finite on compact sets (`α ≤ n`). -/
theorem measure_lt_top_of_rieszPotential_lt_top {α : ℝ} (hα : α ≤ finrank ℝ E) {μ : Measure E}
    {x₀ : E} (hx₀ : rieszPotential α μ x₀ < ∞) {K : Set E} (hK : IsCompact K) : μ K < ∞ :=
  sorry

/-- `T_α μ ∈ L^p`, `p ≥ 1`, is integrable on compact sets. -/
theorem setLIntegral_rieszPotential_lt_top {α p : ℝ} (hp : 1 ≤ p) {μ : Measure E}
    (hT : ∫⁻ x, rieszPotential α μ x ^ p < ∞) {K : Set E} (hK : IsCompact K) :
    ∫⁻ x in K, rieszPotential α μ x < ∞ :=
  sorry

/-- `c · T₂μ ∈ L^p` when `T₂μ ∈ L^p` (`toReal` is harmless: `T₂μ < ∞` a.e.). -/
theorem memLp_newtonPotential {p : ℝ} (hp : 0 < p) {μ : Measure E} (c : ℝ)
    (hT : ∫⁻ x, rieszPotential 2 μ x ^ p < ∞) :
    MemLp (fun x ↦ -(c * (rieszPotential 2 μ x).toReal)) (ENNReal.ofReal p) volume :=
  sorry

/-- Fubini's hypothesis for `∫∫ Γ(x − y) ΔΦ(x) dx dμ(y)`, when `T₂μ` is integrable on compact
sets (e.g. `T₂μ ∈ L^p`, `p ≥ 1`, by `setLIntegral_rieszPotential_lt_top`, or `T₂μ` bounded). -/
theorem integrable_fundSol_mul_laplacian (hn : 3 ≤ finrank ℝ E) {μ : Measure E} [SFinite μ]
    (hT : ∀ K : Set E, IsCompact K → ∫⁻ x in K, rieszPotential 2 μ x < ∞) {Φ : E → ℝ}
    (hΦ : IsTestFunction univ Φ) :
    Integrable (Function.uncurry fun x y ↦ fundSol (x - y) * Δ Φ x) (volume.prod μ) :=
  sorry

/-- The Newtonian potential `−c_n T₂μ` solves `Δu = μ` weakly on `E` when `T₂μ` is integrable
on compact sets (e.g. `T₂μ ∈ L^p`, `p ≥ 1`, or `T₂μ` bounded), `n ≥ 3` (Fubini and `Φ = Γ * ΔΦ`;
no finiteness hypothesis on `μ` is needed). -/
theorem isWeakLaplacian_newtonPotential (hn : 3 ≤ finrank ℝ E) {μ : Measure E}
    (hT : ∀ K : Set E, IsCompact K → ∫⁻ x in K, rieszPotential 2 μ x < ∞) :
    IsWeakLaplacian univ (fun x ↦ -(newtonConst E * (rieszPotential 2 μ x).toReal)) μ :=
  sorry

/-- **§2, converse of claim 4** (p. 573, "exactly those Newtonian potentials belonging to
`L^p`"): for `n ≥ 3`, `1 ≤ p < ∞`, if `T₂μ ∈ L^p(E)` then `u = −c_n T₂μ` is in `L^p(E)` and
solves `Δu = μ` weakly on `E`. -/
theorem subharmonic_Lp_of_rieszPotential (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure E} (hT : ∫⁻ x, rieszPotential 2 μ x ^ p < ∞) :
    MemLp (fun x ↦ -((((finrank ℝ E : ℝ) - 2) * (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹ *
        (rieszPotential 2 μ x).toReal)) (ENNReal.ofReal p) volume ∧
      IsWeakLaplacian univ (fun x ↦ -((((finrank ℝ E : ℝ) - 2) *
        (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹ * (rieszPotential 2 μ x).toReal)) μ :=
  ⟨memLp_newtonPotential (by linarith) _ hT,
    isWeakLaplacian_newtonPotential hn fun _ hK ↦ setLIntegral_rieszPotential_lt_top hp hT hK⟩

/-! ## Claim 5: existence of subharmonic `L^p` solutions -/

/-- **§2, claim 5** (p. 573): for `n ≥ 3` and `1 ≤ p < ∞`, there is a subharmonic `u ∈ L^p(E)`
with `Δu = μ` iff the Riesz potential of order `2` of `μ` is in `L^p(E)`. -/
theorem exists_subharmonic_Lp_iff (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) volume ∧ IsWeakLaplacian univ u μ) ↔
      ∫⁻ x, rieszPotential 2 μ x ^ p < ∞ :=
  ⟨fun ⟨_, hu, h⟩ ↦ lintegral_rieszPotential_rpow_lt_top_of_subharmonic hn hp hμ hu h,
    fun hT ↦ ⟨_, subharmonic_Lp_of_rieszPotential hn hp hT⟩⟩

/-- **§2, claim 5 for `n = 2`** (p. 573, "the question only makes sense for `n > 2`"): a
subharmonic `u ∈ L^p(E)` with `Δu = μ` exists iff `μ = 0`. -/
theorem exists_subharmonic_Lp_iff_of_eq_two (hn : finrank ℝ E = 2) {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) volume ∧ IsWeakLaplacian univ u μ) ↔ μ = 0 := by
  refine ⟨fun ⟨_, hu, h⟩ ↦ (subharmonic_Lp_plane hn hp hμ hu h).2, ?_⟩
  rintro rfl
  exact ⟨0, MemLp.zero, isWeakLaplacian_zero_iff.2 ⟨locallyIntegrableOn_zero, fun Φ _ ↦ by simp⟩⟩

/-! ## `p = ∞`: claim 5 for bounded solutions -/

/-- **`L^∞` form of the limit identity** (any `n ≥ 1`): if `u ∈ L^∞(E)` and `Δu = μ` weakly on `E`
(`μ` finite on compact sets), there is `C` with `∫ sup_k ψ_{0,k+1}(x − y) dμ(y) ≤ C` for a.e. `x`
(M02's identity, `|u * η_R(x)| ≤ c_E |B₁| ‖u‖_∞` uniformly in `R`, monotone convergence). -/
theorem exists_ae_lintegral_iSup_meanValueKernel_le [Nontrivial E] {u : E → ℝ} {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) (hu : MemLp u ∞ volume)
    (h : IsWeakLaplacian univ u μ) :
    ∃ C : ℝ, ∀ᵐ x, ∫⁻ y, ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) (x - y) ∂μ ≤ ENNReal.ofReal C :=
  sorry

/-- `c · T₂μ ∈ L^∞` when `T₂μ` is bounded a.e. -/
theorem memLp_top_newtonPotential {μ : Measure E} (c : ℝ) {C : ℝ}
    (hC : ∀ᵐ x, rieszPotential 2 μ x ≤ ENNReal.ofReal C) :
    MemLp (fun x ↦ -(c * (rieszPotential 2 μ x).toReal)) ∞ volume :=
  sorry

/-- **§2, claim 5 for `p = ∞`, `n ≥ 3`** (p. 571 announces `1 ≤ p ≤ ∞`; NOTEBOOK N11-1): there is
a bounded `u` with `Δu = μ` weakly on `E` iff the Riesz potential `T₂μ` is bounded a.e. -/
theorem exists_subharmonic_Linfty_iff (hn : 3 ≤ finrank ℝ E) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u ∞ volume ∧ IsWeakLaplacian univ u μ) ↔
      ∃ C : ℝ, ∀ᵐ x, rieszPotential 2 μ x ≤ ENNReal.ofReal C :=
  sorry

/-- **§2, claim 5 for `p = ∞`, `n = 2`**: there is a bounded `u` with `Δu = μ` weakly on `E` iff
`μ = 0`. -/
theorem exists_subharmonic_Linfty_iff_of_eq_two (hn : finrank ℝ E = 2) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u ∞ volume ∧ IsWeakLaplacian univ u μ) ↔ μ = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine ⟨fun ⟨_, hu, h⟩ ↦ ?_, ?_⟩
  · obtain ⟨C, hC⟩ := exists_ae_lintegral_iSup_meanValueKernel_le hμ hu h
    simp_rw [lintegral_iSup_meanValueKernel_of_eq_two hn μ] at hC
    obtain ⟨_, hx⟩ := hC.exists
    refine Measure.measure_univ_eq_zero.1 (by_contra fun hne ↦ ?_)
    rw [ENNReal.top_mul hne, top_le_iff] at hx
    exact ENNReal.ofReal_ne_top hx
  · rintro rfl
    exact ⟨0, MemLp.zero, isWeakLaplacian_zero_iff.2 ⟨locallyIntegrableOn_zero, fun Φ _ ↦ by simp⟩⟩

end BrOC
