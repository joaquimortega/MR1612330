# M12 — The kernels of the disc, Lemma 4.1, `ℙ`, and `v = ℙ[v] + 𝕂[Δv]` (§4.1)

**Paper.** §4 intro and §4.1, journal pp. 582–583 (PDF pp. 13–14), TeX ll. 639–704. Theorem 4.2
(p. 583) and §4.2 (p. 584) are M13. The `p = 1` remark at the end of §4.1 (TeX ll. 742–763, the
operators `ℙ₀`, `𝕂₀`) is **not formalized** (README §4): its kernels are only described through
cited estimates ([And], [Pas]).

**Lean files** (import chain `Calculus ← Flat`, `Kernel ← Projection`, `Flat + Projection ← RegKernel
← Decomposition`): `BrunaOrtegaCerda/Disc/Calculus.lean` (product rules, derivatives, elementary
inequalities), `BrunaOrtegaCerda/Disc/Kernel.lean`, `BrunaOrtegaCerda/Disc/Projection.lean`,
`BrunaOrtegaCerda/Disc/Flat.lean` (cutoffs, flat functions, extended Green identity),
`BrunaOrtegaCerda/Disc/RegKernel.lean` (regularized kernel, good points),
`BrunaOrtegaCerda/Disc/Decomposition.lean`. (README planned three files; split for the
1500-line limit.) Main statements: `BrOC.lemma4_1`, `BrOC.disc_decomposition`. Internal lemmas live
in namespace `BrOC.Disc`.

**Depends on.**
- M00 (`Defs.lean`): `disc`, `discKernel`, `discSolution`, `harmonicBergmanKernel`,
  `harmonicProj`, `IsWeakLaplacian`, `IsTestFunction`. (M12 does **not** use M02: everything is
  2D and comes from the vendored `OC` library.)
- Vendored `OC` (`OrtegaCerdaMultipliers/`):
  - `Potential/GlobalKernels.lean`: `OC.kDisc`, `OC.kDisc_eq`, `OC.abs_kDisc_le` (estimate (5)
    with constant `4/π`).
  - `Potential/Fundamental.lean`: `OC.integral_log_pseudoHyp_mul_laplacian`,
    `OC.integral_log_norm_sub_mul_laplacian`, `OC.integral_mul_laplacian_of_contDiffOn`,
    `OC.integral_mul_laplacian_eq_zero_of_harmonicOnNhd`,
    `OC.integrable_mul_of_tsupport_subset_real`, `OC.locallyIntegrable_log_norm_sub`,
    `OC.integrableOn_log_norm_sub_closedBall`, `OC.integrableOn_log_norm_sub_uniform`,
    `OC.laplacian_eq_zero_of_notMem_tsupport`, `OC.continuous_laplacian`,
    `OC.hasCompactSupport_laplacian`, `OC.tsupport_laplacian_subset`,
    `OC.exists_abs_wFun_bump_le`, `OC.bump_pos`, `OC.bump_lt`.
  - `Potential/Radial.lean`: `OC.cutProfile`, `OC.contDiff_cutProfile`, `OC.cutProfile_of_le`,
    `OC.cutProfile_of_ge`, `OC.cutProfile_mem_Icc`, `OC.sFun`, `OC.wFun`, `OC.contDiff_sFun`,
    `OC.lap_sFun_normSq`, `OC.wFun_eq_zero`, `OC.kernel`.
  - `Potential/Weyl.lean`: `OC.bumpKernel` (`= OC.kernel (s²/4) s²`),
    `OC.ae_tendsto_integral_bumpKernel_mul` (Lebesgue points), `OC.integral_bumpKernel`,
    `OC.bumpKernel_le`, `OC.bumpKernel_eq_zero`, `OC.bumpKernel_nonneg`.
  - `Foundations/Basic.lean`, `Foundations/Wirtinger.lean`: `OC.lap`, `OC.laplacian_eq_four_mul_lap`,
    `OC.lap_comp_normSq`, `OC.lap_comp_sub`, `OC.lap_const_mul_normSq`, `OC.dz`, `OC.dbar`,
    `OC.cplx`, `OC.dbar_mul`, `OC.dz_mul`, `OC.dz_dbar_cplx`, `OC.dz_cplx_eq_conj_dbar`,
    `OC.dbar_cplx_comp_normSq`, `OC.fderiv_apply_eq_dz_dbar`, `OC.continuousOn_lap`.
  - `Foundations/DiscGeometry.lean`: `OC.norm_one_sub_conj_mul_sq_sub`,
    `OC.one_sub_mul_le_norm_one_sub_conj_mul`, `OC.norm_one_sub_conj_mul_le`,
    `OC.norm_one_sub_conj_mul_pos`, `OC.norm_one_sub_conj_mul_self`, `OC.pseudoHyp`
    (`OC.Defs`), `OC.pseudoHyp_lt_one`.
  - `ModelKernels.lean`: `OC.lintegral_disc_rpow_div_normSq` (Forelli–Rudin), the proof pattern of
    `OC.schur_test`.
  - `Foundations/Polar.lean`: `OC.lintegral_ball_comp_norm_sub`, `OC.lintegral_inv_norm_sub_ball`.
- Mathlib: see each proof.

**Provides** (used by M13, M14, M15, M17).
- `BrOC.lemma4_1`; `BrOC.Disc.harmonicProj_bounded` (`ℙ` bounded on `L^p`).
- `BrOC.disc_decomposition`; `BrOC.Disc.harmonicProj_ae_eq_self`; `BrOC.Disc.disc_decomposition_smooth`.
- `BrOC.Disc.isWeakLaplacian_discSolution` (`Δ𝕂[μ] = μ` when `∫(1−|ζ|²)² dμ < ∞`),
  `BrOC.Disc.ae_integrable_discKernel`, `BrOC.Disc.stronglyMeasurable_discSolution`,
  `BrOC.Disc.lintegral_lt_top_of_ae_integrable`, `BrOC.Disc.solution_memLp_iff`,
  `BrOC.Disc.discSolution_minimal`, `BrOC.Disc.integral_discSolution_mul_eq_zero`.
- The kernel facts `BrOC.Disc.abs_discKernel_le` (estimate (5)), `discKernel_eq_log_pseudoHyp`,
  `integral_discKernel_mul_laplacian`, `isWeakLaplacian_discKernel`, `memLp_two_discKernel_left`,
  `integrableOn_discKernel_right`, `exists_integral_abs_discKernel_le`, `discKernel_le_neg`.
- The extended Green identity `BrOC.Disc.integral_eq_integral_mul_laplacian_of_isFlat`
  (`IsFlat`, `cutoff`), the Blaschke-type bound `lintegral_one_sub_normSq_sq_lt_top`,
  `measure_lt_top_of_lintegral`, `sigmaFinite_restrict_disc`, `IsFlat.integrable`,
  `integral_eq_setIntegral_of_isTestFunction`; `regKernel` and the a.e. lemmas
  `ae_measure_singleton_eq_zero`, `ae_integrableOn_log_norm_sub`, `ae_integrable_discKernel`.
- Calculus helpers (`Disc/Calculus.lean`): `laplacian_mul`, `laplacian_comp_normSq_mul`,
  `fderiv_comp_normSq_apply`, `fderiv_log_normSq_apply`, `fderiv_re_apply`, `log_one_sub_add_le`,
  `sq_div_two_le_and_le_sq`, `sq_log_le_four_div`, `mul_abs_log_le`; kernel bounds
  `abs_discKernel_le_log` (★), `abs_discKernel_le_log'` (★★).
- `BrOC.Disc.schur_test_weighted` (general weighted Schur test; possibly useful to M08).

---

## 0. Overview, conventions, route changes

**Notation.** `𝔻 = disc = ball 0 1`, `dA = volume` on `ℂ`, `Δ` Mathlib's Laplacian
(`Δ = 4 ∂∂̄ = 4 OC.lap`), `ρ(ζ, z) = OC.pseudoHyp ζ z = |ζ − z|/|1 − ζ̄z|`, `D = |1 − ζ̄ z|`.
Lean conventions used throughout: `x / 0 = 0`, `Real.log 0 = 0`, `Real.log |x| = Real.log x`.

**The kernels.** `K(z, ζ) = discKernel z ζ` (Defs, with `1/4π`):
`K(z, ζ) = (4π)⁻¹ {log |ζ − z|²/|1 − ζ̄z|² + (1−|ζ|²)(1−|z|²)/|1 − ζ̄z|² + |z|²((1−|ζ|²)/|1 − ζ̄z|)²}`;
`P(z, ζ) = harmonicBergmanKernel z ζ = 2 Re (1 − ζ̄ z)⁻² − 1`; `ℙv(z) = π⁻¹ ∫_𝔻 v(ζ) P(z, ζ) dA(ζ)`;
`𝕂[μ](z) = discSolution μ z = ∫_𝔻 K(z, ζ) dμ(ζ)` (Bochner; `0` when not integrable).

**Key identities (all checked with sympy, see NOTEBOOK N12-1):**
1. `K(z, ζ) = (2π)⁻¹ log ρ(ζ, z) + (4π)⁻¹ (1 − |ζ|²) Re((1 + ζ̄ z)/(1 − ζ̄ z))`, and the second
   term is harmonic in `z` (`(1 − |w|²)/|1 − w|² = Re((1 + w)/(1 − w))` with `w = ζ̄ z`).
   Hence `Δ_z K(·, ζ) = δ_ζ` on `𝔻`.
2. In the *second* variable: `Δ_ζ K(z, ζ) = −π⁻¹ P(z, ζ)` for `ζ ≠ z`, because
   `Δ_ζ[(1 − |ζ|²) Re F(ζ)] = −4(Re F + Re(ζ F′)) = −4 Re((1 + 2w − w²)/(1 − w)²) = −4 P(z, ζ)` with
   `F(ζ) = (1 + z̄ζ)/(1 − z̄ζ)`, `w = z̄ζ`. And `K(z, ·)` vanishes to second order on `∂𝔻`:
   with `t = (1 − |ζ|²)(1 − |z|²)/|1 − ζ̄z|² = 1 − ρ²`,
   `4π K = log(1 − t) + t + |z|²(1 − |ζ|²)²/|1 − ζ̄z|² = O((1 − |ζ|)²)` (this is (5)).

**Route for the decomposition (NOTEBOOK N12-4, S/D).** The paper invokes "a regularization
argument" with references [And], [Pas]. We prove it from scratch:
- (i) **Extended Green identity** (`integral_eq_integral_mul_laplacian_of_isFlat`, §3.6): if
  `v ∈ L¹(𝔻)`, `Δv = μ ≥ 0` weakly and `Ψ` is *flat* (smooth near `closedBall 0 1`,
  `|Ψ| ≤ C(1 − |ζ|)²` on `𝔻`), then `∫_𝔻 Ψ dμ = ∫_𝔻 v ΔΨ`. Proof by radial cutoffs `χ_k` whose
  transition annulus has width `≍ 2^{−k}`: `Δ(χ_k Ψ)` stays bounded because `|Ψ| ≲ 4^{−k}`,
  `|∇Ψ| ≲ 2^{−k}` there. With `Ψ = (1 − |ζ|²)²` (Fatou) this gives `∫_𝔻 (1 − |ζ|²)² dμ < ∞`.
- (ii) **The regularized kernel** `regKernel s z = K(z, ·) − (4π)⁻¹ W_s(· − z)`, where `W_s` is
  `OC`'s compactly supported smooth correction of `log |·|²` (`W_s = log|·|² + S_s(|·|²)`, `0` off
  `B(0, s)`). It is flat for `s ≤ (1 − |z|)/2` and `Δ regKernel s z = k_s(· − z) − π⁻¹ P(z, ·)`
  (`k_s = OC.bumpKernel s`, a smooth radial probability density supported in `B(0, s)`). So (i)
  gives `∫_𝔻 regKernel s z dμ = ∫_𝔻 v k_s(· − z) − ℙv(z)`.
- (iii) **`s → 0`** at every `z ∈ 𝔻` which is a Lebesgue point of `v`, not an atom of `μ`, and such
  that `log |· − z|` is `μ`-integrable near `z` (a.e. `z`, by Tonelli): the left side tends to
  `𝕂[μ](z)`, the right side to `v(z) − ℙv(z)`.

No Weyl lemma, no Fourier series, no Green formula with boundary terms, no reproducing property of
`ℙ` is needed; `ℙh = h` for weakly harmonic `h ∈ L¹(𝔻)` is the case `μ = 0` of the decomposition.

**What is formalized from p. 582.**
- "`v = ℙ[v] + 𝕂[Δv]` for an arbitrary subharmonic `v ∈ L¹(𝔻)`": `BrOC.disc_decomposition`
  (a.e.; with `∫(1 − |ζ|²)² dμ < ∞` and the a.e. absolute convergence of `𝕂[μ]` as conclusions).
  NB: `𝕂[μ]` and `ℙ[v]` need **not** be in `L¹(𝔻)` separately (`∫_𝔻 |K(z, ζ)| dA(z) ≍
  (1 − |ζ|²)² log(e/(1 − |ζ|²))`, NOTEBOOK N12-5); only `L¹_loc`.
- "For smooth `v` … `v = ℙ[v] + 𝕂[Δv]`" (any sign of `Δv`): `disc_decomposition_smooth`.
- "Hence `𝕂[μ]` is the solution of `Δu = μ` with minimal `L²` norm": `discSolution_minimal`
  (+ orthogonality to `L²` harmonic functions, `integral_discSolution_mul_eq_zero`).
- Lemma 4.1: `BrOC.lemma4_1`. "`ℙ` is bounded in `L^p(𝔻)`": `harmonicProj_bounded`.
- "`Δu = μ` has a solution in `L^p(𝔻)`, `1 < p < ∞`, iff `𝕂[μ] ∈ L^p(𝔻)`": `solution_memLp_iff`,
  where "`𝕂[μ] ∈ L^p`" is read as "the integral converges absolutely a.e. and the result is in
  `L^p`" (NOTEBOOK N12-6, D).
- Estimate (5): `abs_discKernel_le` (constant `4/π`).
- "For `1 < p < ∞`, `p ≠ 2` something similar can be said": no precise claim; not formalized.

**Measures.** "`μ` a positive measure on `𝔻`" is used only through local finiteness on `𝔻`:
the hypothesis is written `hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞` (this is the type of
`IsRadonOn.lt_top_of_isCompact`, so callers pass `h.lt_top_of_isCompact`). The part of `μ` outside
`𝔻` is never seen (`𝕂[μ]` integrates over `𝔻`, test functions live in `𝔻`). Local finiteness is
needed: `v = 0`, `μ = ∞ · δ₀` satisfies `IsWeakLaplacian disc 0 μ` (every `∫ Φ dμ` is `0` as a
Bochner integral) but `∫ (1 − |ζ|²)² dμ = ∞`.

---

## 1. `Disc/Kernel.lean`

### 1.1 `poissonPart`, `discKernel_eq_kDisc`, `discKernel_eq_log_pseudoHyp`

`poissonPart ζ z := (1 − ‖ζ‖²) · ((1 + conj ζ * z)/(1 − conj ζ * z)).re`.

**`discKernel_eq_kDisc`** (`z, ζ ∈ 𝔻`). Let `D = ‖1 − conj ζ * z‖ > 0`
(`OC.norm_one_sub_conj_mul_pos hζ hz`), `ρ = OC.pseudoHyp ζ z = ‖ζ − z‖/D`. By `OC.kDisc_eq hz hζ`,
`kDisc z ζ = (4π)⁻¹(log(ρ²) + (1 − ρ²) + ‖z‖²(1 − ‖ζ‖²)²/D²)`. Unfold `discKernel`:
`log(‖ζ − z‖²/D²) = log(ρ²)` (`div_pow`); `(1 − ‖ζ‖²)(1 − ‖z‖²)/D² = 1 − ρ²` by
`OC.norm_one_sub_conj_mul_sq_sub ζ z : D² − ‖ζ − z‖² = (1 − ‖ζ‖²)(1 − ‖z‖²)` and `field_simp`;
`‖z‖²((1 − ‖ζ‖²)/D)² = ‖z‖²(1 − ‖ζ‖²)²/D²` (`div_pow`). Close with `field_simp; ring` (or
`linear_combination`).

**`discKernel_eq_log_pseudoHyp`** (all `z, ζ`). Put `w = conj ζ * z`, `D = ‖1 − w‖`.
- Case `1 − w = 0`: every term on both sides contains `/ 0` or `log(·/0)`: `discKernel z ζ = 0`
  (`div_zero`, `Real.log_zero`, `zero_pow`, `mul_zero`), `log (pseudoHyp ζ z) = log (‖ζ−z‖/0) = 0`,
  `poissonPart ζ z = (1 − ‖ζ‖²)·((1 + w)/0).re = 0`. Both sides `0`.
- Case `1 − w ≠ 0`: `log(‖ζ−z‖²/D²) = log((‖ζ−z‖/D)²) = 2 log ρ` (`div_pow`, `Real.log_pow`), so
  `(4π)⁻¹ log(…) = (2π)⁻¹ log ρ`. Next
  `((1 + w)/(1 − w)).re = (1 − ‖w‖²)/‖1 − w‖²` (compute with `Complex.div_re`,
  `Complex.normSq_apply`, `Complex.sq_norm`; exactly as in the proof of `OC.kDisc_eq`, step `hX`,
  or `Complex.normSq` algebra: `(1 + w)(1 − w̄) = 1 − |w|² + (w − w̄)` and `Re(w − w̄) = 0`).
  With `‖w‖² = ‖ζ‖²‖z‖²` (`norm_mul`, `Complex.norm_conj`):
  `(1 − ‖ζ‖²)(1 − ‖ζ‖²‖z‖²)/D² = [(1 − ‖ζ‖²)(1 − ‖z‖²) + ‖z‖²(1 − ‖ζ‖²)²]/D²` (`ring`), which is
  the sum of the last two terms of `discKernel`. `field_simp; ring`.

### 1.2 `harmonicOnNhd_poissonPart`

On the open set `Ω_ζ = {z | 1 − conj ζ * z ≠ 0}` the function `F(z) = (1 + conj ζ z)/(1 − conj ζ z)`
is analytic (`AnalyticAt.div` of affine maps, denominator `≠ 0`). `AnalyticAt.harmonicAt_re` gives
`HarmonicAt (fun z ↦ (F z).re) z`, and `HarmonicAt.const_smul` (scalar `1 − ‖ζ‖²`) gives
harmonicity of `poissonPart ζ` (rewrite `poissonPart ζ = (1 − ‖ζ‖²) • (re ∘ F)` by `funext`).

### 1.3 `measurable_discKernel`

`Function.uncurry discKernel` is built from `Real.log`, norms, products, quotients and
`starRingEnd ℂ` (continuous); `by unfold discKernel; fun_prop` (or `measurability`).

### 1.4 `abs_discKernel_le` (estimate (5), p. 582)

`z, ζ ∈ 𝔻`. Write `D = ‖1 − conj ζ z‖`.
- `z ≠ ζ`: `discKernel_eq_kDisc` and `OC.abs_kDisc_le hz hζ hne` give
  `|K| ≤ 4/π · ((1 − ‖ζ‖²)/D)² · (1 + log(1/ρ(ζ, z)))`, and
  `1/ρ = D/‖ζ − z‖` (`OC.pseudoHyp`, `one_div_div`).
- `z = ζ`: `D = 1 − ‖z‖² > 0` (`OC.norm_one_sub_conj_mul_self`), so
  `K(z, z) = (4π)⁻¹ (log 0 + 1 + ‖z‖²) = (4π)⁻¹(1 + ‖z‖²) ≤ (2π)⁻¹`, while the right side is
  `4/π · 1 · (1 + log(D/0)) = 4/π`.

The paper's form `(1 − |ζ|²)²/|1 − ζ̄z|² (1 + log |(1 − ζ̄z)/(ζ − z)|)` is exactly this.
(Numerically the ratio `|K|/RHS` is at most `≈ 0.098` on random samples up to `1 − |ζ| = 10⁻⁶`.)

### 1.5 `integral_discKernel_mul_laplacian` (`Δ_z K(·, ζ) = δ_ζ`)

Hypotheses: `ζ ∈ 𝔻`, `Φ ∈ C²`, compact support, `tsupport Φ ⊆ 𝔻`. Let `Ω = {z | 1 − conj ζ z ≠ 0}`
(open: `isOpen_ne_fun`; `𝔻 ⊆ Ω` by `OC.one_sub_conj_mul_ne_zero_of_mem`).
1. By `discKernel_eq_log_pseudoHyp`, pointwise
   `K(z, ζ) ΔΦ(z) = (2π)⁻¹ (log ρ(ζ, z) ΔΦ(z)) + (4π)⁻¹ (poissonPart ζ z · ΔΦ(z))`.
2. Integrability of the second summand: `OC.integrable_mul_of_tsupport_subset_real hΩ`
   (`poissonPart ζ` continuous on `Ω` from 1.2, `ΔΦ` continuous (`OC.continuous_laplacian`) with
   compact support (`OC.hasCompactSupport_laplacian`), `tsupport (ΔΦ) ⊆ tsupport Φ ⊆ 𝔻 ⊆ Ω`
   (`OC.tsupport_laplacian_subset`)).
   First summand: a.e. (`z ≠ ζ`) and on `tsupport` (`1 − conj ζ z ≠ 0`),
   `log ρ(ζ, z) ΔΦ(z) = log‖z − ζ‖ ΔΦ(z) − log‖1 − conj ζ z‖ ΔΦ(z)` (`Real.log_div`,
   `norm_sub_rev`; off `tsupport Φ`, `ΔΦ = 0`); both pieces integrable exactly as in the proof of
   `OC.integral_log_pseudoHyp_mul_laplacian` (`(OC.locallyIntegrable_log_norm_sub ζ)
   .integrable_smul_right_of_hasCompactSupport`, and `OC.integrable_mul_of_tsupport_subset_real`).
3. `integral_add`, `integral_const_mul`;
   `∫ log ρ(ζ, ·) ΔΦ = 2π Φ(ζ)` (`OC.integral_log_pseudoHyp_mul_laplacian hΦ hc hs hζ`) and
   `∫ poissonPart ζ · ΔΦ = 0` (`OC.integral_mul_laplacian_eq_zero_of_harmonicOnNhd hΩ
   (harmonicOnNhd_poissonPart ζ) hΦ hc (hs.trans h𝔻Ω)`). Result `(2π)⁻¹ · 2πΦ(ζ) = Φ(ζ)`.

### 1.6 `memLp_two_discKernel_left`, `integrableOn_discKernel_left`, `integrableOn_discKernel_right`

**Pointwise bounds `abs_discKernel_le_log` (★) and `abs_discKernel_le_log'` (★★).** For `z, ζ ∈ 𝔻`,
`z ≠ ζ`, write `D = ‖1 − conj ζ z‖`. Then
`1 − ‖ζ‖ ≤ 1 − ‖ζ‖‖z‖ ≤ D ≤ 2` (`OC.one_sub_mul_le_norm_one_sub_conj_mul`, `OC.norm_one_sub_conj_mul_le`),
so `(1 − ‖ζ‖²)/D ≤ (1 + ‖ζ‖)(1 − ‖ζ‖)/(1 − ‖ζ‖) ≤ 2`; and `log(D/‖ζ − z‖) ≤ log 2 + |log ‖z − ζ‖|`.
Hence by 1.4
`(★) |K(z, ζ)| ≤ 16/π · (1 + log 2 + |log ‖z − ζ‖|)` on `𝔻 × 𝔻` (also at `z = ζ`, where `|K| ≤ 1/(2π)`).

Symmetrically, using `D ≥ 1 − ‖z‖` and `1 − ‖ζ‖² ≤ 1`:
`(★★) |K(z, ζ)| ≤ 4/π · (1 − ‖z‖)⁻² · (1 + log 2 + |log ‖z − ζ‖|)`.

- `memLp_two_discKernel_left`: measurability from 1.3 (`Measurable.of_uncurry_right`). By (★) and
  `(a + b)² ≤ 2a² + 2b²`, it suffices that `z ↦ (log ‖z − ζ‖)²` is integrable on `𝔻 ⊆ closedBall ζ 2`.
  Elementary: `(log s)² ≤ 4/s` for `0 < s ≤ 2`
  (`sq_log_le_four_div`, §3.2), and `z ↦ ‖z − ζ‖⁻¹` is integrable on balls (`OC.integrableOn_inv_sub_ball` /
  `OC.lintegral_inv_norm_sub_ball`). Conclude with `memLp_two_iff_integrable_sq` and
  `Integrable.mono'`.
- `integrableOn_discKernel_left`: `MemLp.integrable` (`volume.restrict disc` is finite,
  `1 ≤ 2`).
- `integrableOn_discKernel_right` (`z ∈ 𝔻`): by (★★), dominated by
  `C_z (1 + log 2 + |log ‖ζ − z‖|)`, integrable on `𝔻 ⊆ closedBall z 2` by
  `OC.integrableOn_log_norm_sub_closedBall z (r := 2)` (`norm_sub_rev`).

### 1.7 `isWeakLaplacian_discKernel`

`LocallyIntegrableOn`: `(integrableOn_discKernel_left hζ).locallyIntegrableOn`. For a test function
`Φ` (`hΦ.1 : ContDiff ℝ ⊤ Φ`, use `hΦ.1.of_le` to get `C²`): 1.5 gives `∫ K(·, ζ) ΔΦ = Φ ζ`, and
`∫ Φ ∂(dirac ζ) = Φ ζ` (`MeasureTheory.integral_dirac`).

### 1.8 `exists_integral_abs_discKernel_le` (`r < 1`)

Let `r₊ = max r 0 < 1`. For `|z| ≤ r₊`, `ζ ∈ 𝔻`: `D = ‖1 − conj ζ z‖ ≥ 1 − r₊` and `D ≤ 2`, so by 1.4
`|K(z, ζ)| ≤ 4/π (1 − r₊)⁻² (1 − ‖ζ‖²)² (1 + log 2 + |log ‖z − ζ‖|)` (`z ≠ ζ`; the point `z = ζ` is
`volume`-null, `Measure.ae_ne`). Let `M` be the constant of
`OC.integrableOn_log_norm_sub_uniform (isCompact_closedBall 0 r₊) (isCompact_closedBall 0 1)`:
`∫_{closedBall 0 r₊} |log ‖z − a‖| ≤ M` for `‖a‖ ≤ 1`. Then
`C := 4/π (1 − r₊)⁻² ((1 + log 2) π + M)` works (`volume (closedBall 0 r₊) ≤ π`,
`Complex.volume_closedBall`). Integrability on `closedBall 0 r` from the same majorant
(`Integrable.mono'`, measurability from 1.3).

### 1.9 `discKernel_le_neg` (`|z| ≤ 1/4`, `3/4 ≤ |ζ| < 1`)

`ζ ≠ z`. With `D = ‖1 − conj ζ z‖ ∈ [3/4, 5/4]`, `t = (1 − ‖ζ‖²)(1 − ‖z‖²)/D² = 1 − ρ²`:
by `discKernel_eq_kDisc` and `OC.kDisc_eq` (or directly) `4π K = log(1 − t) + t + ‖z‖²(1 − ‖ζ‖²)²/D²`.
- `0 < t < 1` (`ρ > 0` as `ζ ≠ z`, `ρ < 1` by `OC.pseudoHyp_lt_one`), and
  `t ≥ (1 − ‖ζ‖²)(15/16)/(25/16) = (3/5)(1 − ‖ζ‖²)`.
- **Elementary** (`log_one_sub_add_le`, §3.2): `log(1 − t) + t ≤ −t²/2` on `[0, 1)`.
- `‖z‖²(1 − ‖ζ‖²)²/D² ≤ (1/16)(16/9)(1 − ‖ζ‖²)² = (1/9)(1 − ‖ζ‖²)²`.
So `4πK ≤ (−9/50 + 1/9)(1 − ‖ζ‖²)² = −(31/450)(1 − ‖ζ‖²)² ≤ −(1/16)(1 − ‖ζ‖²)²`, i.e.
`K ≤ −(64π)⁻¹(1 − ‖ζ‖²)²` (numerically the best constant is `≈ 2.24/(64π)`).

---

## 2. `Disc/Projection.lean`

### 2.1 `schur_test_weighted`

Setting: `[SFinite ν]`, `k` measurable (uncurried), `h` measurable with `0 < h < ∞` `ν`-a.e.,
`p.HolderConjugate q`, `hA`, `hB` as in the statement, `F` a.e.-measurable. Replace `F` by
`hF.mk F` (as in `OC.schur_test`; both sides unchanged by `lintegral_congr_ae`).
1. **Pointwise Hölder** (a.e. `x` where `hA` holds): for `ν`-a.e. `y` (where `0 < h y < ∞`),
   `k x y · F y = (k x y^{1/q} · h y) · (k x y^{1/p} · F y · (h y)⁻¹)`
   (`ENNReal.rpow_add_of_nonneg` with `1/q + 1/p = 1`, valid also when `k x y ∈ {0, ∞}`;
   `ENNReal.mul_inv_cancel`). `ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq.symm` gives
   `∫ k F ≤ (∫ k h^q)^{1/q} (∫ k F^p h^{−p})^{1/p}`
   (`(k^{1/q} h)^q = k h^q`, `(k^{1/p} F h⁻¹)^p = k F^p h^{−p}` by `ENNReal.mul_rpow_of_nonneg`,
   `ENNReal.rpow_inv_rpow`, `ENNReal.inv_rpow`).
   With `hA`: `(∫ k F)^p ≤ (A h(x)^q)^{p/q} ∫ k F^p h^{−p} = A^{p/q} h(x)^p ∫_y k(x, y) F(y)^p h(y)^{−p}`
   (`ENNReal.rpow_mul`, `(h^q)^{p/q} = h^p`).
2. **Integrate in `x`**, Tonelli (`lintegral_lintegral_swap`, measurability from `hk`, `hh`,
   `hF.measurable_mk`): `∫_x A^{p/q} h(x)^p ∫_y k F^p h^{−p} = A^{p/q} ∫_y F(y)^p h(y)^{−p} ∫_x k(x, y) h(x)^p`
   `≤ A^{p/q} ∫_y F(y)^p h(y)^{−p} B h(y)^p = A^{p/q} B ∫ F^p` (using `hB` a.e. and
   `h^{−p} h^p = 1` a.e.). Use `lintegral_mono_ae`, `lintegral_const_mul'`/`lintegral_const_mul''`.
(~80 lines; no case split on `A, B = ∞` is needed.)

### 2.2 `lintegral_inv_normSq_mul_rpow_le` and the primed version

`z ∈ 𝔻`, `0 < s < 1`. For `ζ ∈ 𝔻`:
`ofReal(‖1 − z conj ζ‖⁻¹²) · ofReal((1 − ‖ζ‖)^{−s}) = ofReal((1 − ‖ζ‖)^{−s}/‖1 − conj z * ζ‖²)`
(`ENNReal.ofReal_mul` (nonneg), `‖1 − z conj ζ‖ = ‖1 − conj z ζ‖` since
`1 − conj z * ζ = conj (1 − z * conj ζ)` (`map_sub`, `map_one`, `map_mul`, `Complex.conj_conj`) and
`Complex.norm_conj`; `inv_pow`, `div_eq_mul_inv`, `mul_comm`). Apply
`OC.lintegral_disc_rpow_div_normSq hs0 hs1 hz` (with `a := z`; note `OC.𝔻 = disc` definitionally,
both are `ball (0 : ℂ) 1`) and split `ofReal(2π/(s(1−s)) · (1 − ‖z‖)^{−s})` with `ENNReal.ofReal_mul`.
Use `setLIntegral_congr_fun measurableSet_ball` for the pointwise rewrite.
The primed version is the same with `a := ζ` (now `‖1 − z conj ζ‖ = ‖1 − conj ζ z‖` by `mul_comm`).

### 2.3 `BrOC.lemma4_1` (Lemma 4.1, p. 582)

`p > 1`, `q = p/(p − 1)` (`Real.HolderConjugate.conjExponent hp`), `ν = volume.restrict disc`
(`SFinite` by instance). Kernel `k z ζ = ofReal(‖1 − z conj ζ‖⁻¹²)` (measurable). Weight
`h ζ = ofReal((1 − ‖ζ‖)^{−a})`, `a = 1/(2pq)`; on `𝔻`, `0 < h < ∞` (`ENNReal.ofReal_pos`,
`Real.rpow_pos_of_pos`); `ν`-a.e. `ζ ∈ 𝔻` (`ae_restrict_mem measurableSet_ball`).
On `𝔻`: `h^q = ofReal((1 − ‖ζ‖)^{−s₁})`, `s₁ = aq = 1/(2p)`, and `h^p = ofReal((1 − ‖ζ‖)^{−s₂})`,
`s₂ = ap = 1/(2q) = (p − 1)/(2p)` (`ENNReal.ofReal_rpow_of_nonneg`, `← Real.rpow_mul`). Both
`s₁, s₂ ∈ (0, 1/2)`.
- `hA` from 2.2 with `s = s₁`: `A = ofReal(2π/(s₁(1 − s₁)))`.
- `hB` from 2.2′ with `s = s₂`: `B = ofReal(2π/(s₂(1 − s₂)))`.
`schur_test_weighted` gives the bound with `A^{p/q} B = ofReal C`,
`C := (2π/(s₁(1 − s₁)))^{p/q} · 2π/(s₂(1 − s₂))` (`ENNReal.ofReal_rpow_of_nonneg`,
`ENNReal.ofReal_mul`), `C ≥ 0`. (The paper cites [Rudin, Prop. 1.4.10] = Forelli–Rudin; NOTEBOOK
N12-7.)

### 2.4 Kernel of `ℙ`: `measurable_harmonicBergmanKernel`, `harmonicBergmanKernel_comm`, bounds, harmonicity

- Measurable: `fun_prop`/`measurability` (`measurable_inv`, `Measurable.inv`).
- Symmetric: `1 − conj z * ζ = conj (1 − conj ζ * z)`; `((conj w)⁻¹ ^ 2).re = (conj (w⁻¹ ^ 2)).re =
  (w⁻¹ ^ 2).re` (`map_inv₀`, `map_pow`, `Complex.conj_re`).
- `abs_harmonicBergmanKernel_le`: `w = 1 − conj ζ z`, `‖w‖ = ‖1 − z conj ζ‖` (`mul_comm`),
  `0 < ‖w‖ ≤ 2`. `|2 Re(w⁻²) − 1| ≤ 2‖w‖⁻² + 1` (`Complex.abs_re_le_norm`, `norm_pow`, `norm_inv`)
  and `1 ≤ 4‖w‖⁻²`; total `≤ 6‖w‖⁻²`.
- `abs_harmonicBergmanKernel_le_of_norm_le`: if `r < 0` there is no `z`; else
  `‖w‖ ≥ 1 − ‖ζ‖‖z‖ ≥ 1 − r > 0` (`OC.one_sub_mul_le_norm_one_sub_conj_mul ζ z`), so
  `|P| ≤ 2(1 − r)⁻² + 1`.
- `harmonicOnNhd_harmonicBergmanKernel`: `P(·, ζ) = re ∘ (z ↦ 2(1 − conj ζ z)⁻² − 1)`
  (`Complex.sub_re`, `simp`), analytic on `{1 − conj ζ z ≠ 0}`; `AnalyticAt.harmonicAt_re`.

### 2.5 `isWeakLaplacian_harmonicProj` (`v ∈ L¹(𝔻)`)

Let `ν = volume.restrict disc`, `ṽ = hv.1.mk` (strongly measurable, `ṽ = v` `ν`-a.e.); then
`harmonicProj v = harmonicProj ṽ` pointwise (`integral_congr_ae`).
1. *Measurability*: `harmonicProj ṽ = fun z ↦ π⁻¹ * ∫ ζ, ṽ ζ * P z ζ ∂ν`, strongly measurable by
   `MeasureTheory.StronglyMeasurable.integral_prod_right` (uncurried integrand measurable).
2. *Local integrability on `𝔻`*: a compact `L ⊆ 𝔻` lies in `closedBall 0 r`, `r < 1`
   (`IsCompact.exists_bound_of_continuousOn` for `‖·‖` plus `max`); there
   `|ℙv(z)| ≤ π⁻¹ (2(1 − r)⁻² + 1) ‖v‖_{L¹(𝔻)}` (2.4 and `norm_integral_le_integral_norm`), so
   `IntegrableOn` on `L` (`Measure.integrableOn_of_bounded`). Conclude with
   `locallyIntegrableOn_iff` / `IsOpen.locallyIntegrableOn_iff` (`isOpen_ball`).
3. For a test function `Φ` with `tsupport Φ ⊆ closedBall 0 r ⊆ 𝔻`, `r < 1`:
   `∫ ℙv ΔΦ = π⁻¹ ∫_x ∫_ζ v(ζ) P(x, ζ) ΔΦ(x) dν dx`; the integrand is integrable on
   `volume.prod ν` (bounded by `|v(ζ)| (2(1 − r)⁻² + 1) |ΔΦ(x)|`, `Integrable.mul_prod`), so by
   `integral_integral_swap` it equals `π⁻¹ ∫_ζ v(ζ) (∫_x P(x, ζ) ΔΦ(x) dx) dν(ζ)`, and the inner integral
   is `0` for `ζ ∈ 𝔻` by `OC.integral_mul_laplacian_eq_zero_of_harmonicOnNhd` with
   `Ω = {x | 1 − conj ζ x ≠ 0} ⊇ closedBall 0 1` (2.4). Hence `= 0 = ∫ Φ ∂0`.

### 2.6 `harmonicProj_bounded` (`ℙ` bounded on `L^p`, `1 < p < ∞`)

Let `C₁` from `lemma4_1 hp` and `C := 6/π · C₁^{1/p}`. For `z ∈ 𝔻`:
`‖ℙv(z)‖ₑ ≤ π⁻¹ ∫⁻_𝔻 ‖v‖ₑ |P(z, ·)| ≤ 6/π ∫⁻_𝔻 ofReal(‖1 − z conj ζ‖⁻¹²) ‖v ζ‖ₑ`
(`eNorm_integral_le_lintegral_eNorm`, 2.4). Raise to `p`, integrate, apply `lemma4_1` with
`F = ‖v‖ₑ` (a.e.-measurable): `∫⁻ ‖ℙv‖ₑ^p ≤ (6/π)^p C₁ ∫⁻ ‖v‖ₑ^p`. Translate with
`eLpNorm_eq_lintegral_rpow_eNorm_toReal` (`ofReal p ≠ 0, ≠ ∞`; `(ofReal p).toReal = p`) and
`ENNReal.rpow` algebra. `MemLp` = measurability (2.5 step 1) + finite `eLpNorm`.

### 2.7 `integral_harmonicProj_mul_eq` (symmetry on `L²`)

Both sides equal `π⁻¹ ∬_{𝔻×𝔻} u(ζ) P(z, ζ) w(z) dζ dz` (use `harmonicBergmanKernel_comm` for the right
side and `integral_const_mul`). Fubini (`integral_integral_swap`) is justified by
`∬ |u(ζ)| |P(z, ζ)| |w(z)| ≤ 6 ∫⁻_z ‖w z‖ₑ T(‖u‖ₑ)(z) ≤ 6 ‖w‖₂ ‖T‖u‖ₑ‖₂ ≤ 6 C₁^{1/2} ‖w‖₂ ‖u‖₂ < ∞`
(`T` the operator of Lemma 4.1 with `p = 2`; Cauchy–Schwarz `ENNReal.lintegral_mul_le_Lp_mul_Lq`
with `Real.HolderConjugate.two_two`), via `integrable_prod_iff` and `lintegral_prod`.

---

## 3. `Disc/Calculus.lean` and `Disc/Flat.lean`

### 3.1 Cutoffs (`Disc/Flat.lean`)

`cutProf k = OC.cutProfile a_k b_k` with `a_k = 1 − 2·2^{−k}`, `b_k = 1 − 2^{−k}`, so
`cutProf k t = 1 − smoothTransition((t − a_k) 2^k)` (`b_k − a_k = 2^{−k} > 0`), and
`cutoff k ζ = cutProf k (‖ζ‖²)`.
- `contDiff_cutProf`: `OC.contDiff_cutProfile`. `contDiff_cutoff`: compose with
  `contDiff_norm_sq ℝ`.
- `cutoff_mem_Icc`: `OC.cutProfile_mem_Icc`. `cutoff_eq_one`: `OC.cutProfile_of_le` (`a_k < b_k`).
  `cutoff_eq_zero`: `OC.cutProfile_of_ge`.
- `hasCompactSupport_cutoff`: `cutoff k = 0` off `closedBall 0 1` (`‖ζ‖² ≥ 1 ≥ b_k`);
  `HasCompactSupport.intro (isCompact_closedBall 0 1)`.
- `tsupport_cutoff_subset`: `support ⊆ {ζ | ‖ζ‖² ≤ b_k}` (closed: `isClosed_le`), so
  `tsupport ⊆ {‖ζ‖² ≤ b_k}` (`closure_minimal`), and `‖ζ‖² ≤ b_k < 1 ⇒ ‖ζ‖ < 1`.
- `eventually_cutoff_eq_one`: for `ζ ∈ 𝔻` put `τ = (1 + ‖ζ‖²)/2 < 1`, `U = {w | ‖w‖² < τ}` (open,
  `ζ ∈ U`). Since `2·2^{−k} → 0` (`tendsto_pow_atTop_nhds_zero_of_lt_one`), eventually
  `τ ≤ a_k`; then `cutoff k = 1` on `U` (`cutoff_eq_one`).
- `exists_abs_deriv_smoothTransition_le`: let `σ = Real.smoothTransition`. `σ′`, `σ″` are continuous
  (`Real.smoothTransition.contDiff`, `ContDiff.continuous_deriv`, `ContDiff.iterate_deriv`) and vanish on
  `(−∞, 0) ∪ (1, ∞)` (`σ` is constant there: `Real.smoothTransition.zero_of_nonpos`,
  `.one_of_one_le`, so `deriv` vanishes on the open sets, `Filter.EventuallyEq.deriv_eq`), hence have
  compact support and are bounded: `M₁ = sup|σ′|`, `M₂ = sup|σ″|`
  (`Continuous.bounded_above_of_compact_support`).
- `exists_deriv_cutProf_le`: chain rule:
  `deriv (cutProf k) t = −2^k σ′((t − a_k)2^k)`, `deriv (deriv (cutProf k)) t = −4^k σ″((t − a_k)2^k)`
  (`HasDerivAt.comp`, `HasDerivAt.const_sub`, `hasDerivAt_mul_const`; `(2⁻¹)^k⁻¹ = 2^k`). For
  `t ∉ [a_k, b_k]`, `(t − a_k)2^k ∉ [0, 1]`, so both vanish.

### 3.2 `Disc/Calculus.lean`: product rules, derivatives, elementary inequalities

- **`laplacian_mul`** (`f, g` real, `C²` at `ζ`):
  `Δ(fg)(ζ) = fΔg + gΔf + 2(Df(ζ)1 · Dg(ζ)1 + Df(ζ)I · Dg(ζ)I)`. Proof with the `OC` Wirtinger
  calculus (`Δ = 4 lap`, `(lap φ z : ℂ) = dz (dbar (cplx φ)) z` for `C²` real `φ`, `OC.dz_dbar_cplx`):
  `cplx (f g) = cplx f * cplx g`; `OC.dbar_mul`, then `OC.dz_mul` on both products (the functions
  `dbar (cplx f)` etc. are differentiable at `ζ`: `OC.differentiableAt_dbar`,
  `OC.differentiableAt_fderiv_of_contDiffAt`), `OC.dz_dbar_cplx`, and for real `f`,
  `dz (cplx f) = conj (dbar (cplx f))` (`OC.dz_cplx_eq_conj_dbar`): the cross terms give
  `lap(fg) = f lap g + g lap f + 2 Re(dz (cplx f) · dbar (cplx g))`. Finally
  `dz (cplx f) = ½(Df 1 − i Df I)`, `dbar (cplx g) = ½(Dg 1 + i Dg I)` (`OC.dz`, `OC.dbar`,
  `OC.fderiv_cplx`), so `2 Re(…) = ½(Df1·Dg1 + DfI·DgI)`; multiply by 4. (Alternative: Mathlib's
  `laplacian_eq_iteratedFDeriv_complexPlane` and the Leibniz rule for `iteratedFDeriv`.) ~50 lines.
- **`fderiv_comp_normSq_apply`**: `HasDerivAt.comp_hasFDerivAt` with `hasStrictFDerivAt_norm_sq`;
  `⟪ζ, h⟫_ℝ = ζ.re h.re + ζ.im h.im` (`Complex.inner`); compare `OC.dbar_cplx_comp_normSq`.
- **`laplacian_comp_normSq_mul`**: `laplacian_mul` with `f = c ∘ ‖·‖²`:
  `Δf = 4(c′(t) + t c″(t))` (`OC.lap_comp_normSq`, `OC.laplacian_eq_four_mul_lap`) and
  `Df(ζ)1 · DΨ 1 + Df(ζ)I · DΨ I = 2c′(t)(ζ.re DΨ 1 + ζ.im DΨ I) = 2c′(t) DΨ(ζ)[ζ]`
  (`fderiv_comp_normSq_apply`; `ζ = ζ.re • 1 + ζ.im • I`, linearity of `DΨ(ζ)`).
  Check: `c(t) = t`, `Ψ = re` gives `Δ(x(x² + y²)) = 8x = 0 + 4x + 4x`. ✓
- **`fderiv_log_normSq_apply`** (`g` holomorphic at `z`, `g z ≠ 0`):
  `log ‖g‖² = Real.log ∘ Complex.normSq ∘ g`; chain rule (`Real.hasDerivAt_log`,
  `HasFDerivAt` of `normSq`: `D(normSq)(w)[k] = 2 Re(conj w · k)`, and `Dg(z)[h] = g′(z) h`):
  `D(log‖g‖²)(z)[h] = 2 Re(conj(g z) g′(z) h)/‖g z‖² = 2 Re(g′(z) h / g z)`
  (`Complex.div_re`/`field_simp` with `conj(g) g = ‖g‖²`).
- **`fderiv_re_apply`**: `(hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ)` composed with
  `Complex.reCLM` (`HasFDerivAt.comp`); `HasFDerivAt.fderiv`.
- **`log_one_sub_add_le`**: `g(t) = log(1 − t) + t + t²/2`, `g(0) = 0`, `g′(t) = −t²/(1 − t) ≤ 0` on
  `[0, 1)` (`antitoneOn_of_deriv_nonpos` on `Ico 0 1`, `convex_Ico`).
- **`sq_div_two_le_and_le_sq`** (`f(t) = (1 − t) log(1 − t) + t`): at `t = 1`, `f = 1` (`Real.log_zero`).
  For `t < 1`: upper bound `⟺ (1 − t) log(1 − t) ≤ −t(1 − t) ⟺ log(1 − t) ≤ −t`
  (`Real.log_le_sub_one_of_pos`); lower bound: `φ = f − t²/2`, `φ(0) = 0`,
  `φ′(t) = −log(1 − t) − t ≥ 0` (same inequality), `monotoneOn_of_deriv_nonneg` on `Ico 0 1`.
- **`sq_log_le_four_div`** (`0 < s ≤ 2`): for `s ≤ 1`, `−log s = 2 log(1/√s) ≤ 2(1/√s − 1) ≤ 2/√s`
  (`Real.log_le_sub_one_of_pos`), square; for `1 ≤ s ≤ 2`, `0 ≤ log s ≤ s − 1 ≤ 1 ≤ 4/s`.
- **`mul_abs_log_le`** (`0 ≤ t ≤ 1`): `t = 0` trivial; else `|log t| = log(1/t)` and
  `log y ≤ y/e` (`Real.log_le_sub_one_of_pos` at `y/e`, `Real.log_exp`), so `t log(1/t) ≤ e⁻¹`.

### 3.3 `IsFlat` and its consequences (`Disc/Flat.lean`)

`IsFlat Ψ :⇔ ∃ U open, closedBall 0 1 ⊆ U, ContDiffOn ℝ ⊤ Ψ U, ∃ C, ∀ ζ ∈ 𝔻, |Ψ ζ| ≤ C(1 − ‖ζ‖)²`.

**`isFlat_one_sub_normSq_sq`**: `U = univ`; `(1 − ‖ζ‖²)² = (1 − ‖ζ‖)²(1 + ‖ζ‖)² ≤ 4(1 − ‖ζ‖)²`.

**`IsFlat.exists_norm_fderiv_le`** (`‖DΨ(ζ)‖ ≤ C(1 − ‖ζ‖)` on `𝔻`):
1. *Bounds.* `fderiv ℝ Ψ` is `C¹` on `U` (`ContDiffOn.fderiv_of_isOpen`, `ContDiffOn.continuousOn_fderiv_of_isOpen`),
   so `M₂ := sup_{A} ‖fderiv ℝ (fderiv ℝ Ψ) ζ‖ < ∞` on the compact annulus
   `A = {1/2 ≤ ‖ζ‖ ≤ 1} ⊆ closedBall 0 1 ⊆ U` and `M₁ := sup_{closedBall 0 (1/2)} ‖fderiv ℝ Ψ‖ < ∞`
   (`IsCompact.exists_bound_of_continuousOn`).
2. *`Ψ = 0` on the unit circle* (`IsFlat.eq_zero_of_norm_eq_one`): for `‖ω‖ = 1`,
   `Ψ (r ω) → Ψ ω` as `r → 1⁻` (continuity at `ω ∈ U`) and `|Ψ(rω)| ≤ C(1 − r)² → 0`
   (`tendsto_nhds_unique`).
3. *`DΨ(ω) = 0` for `‖ω‖ = 1`* (`IsFlat.fderiv_eq_zero_of_norm_eq_one`): radial direction: `g(r) = Ψ((r : ℂ) ω)` has
   `HasDerivAt g (DΨ(ω) ω) 1` (chain rule), `g 1 = 0`, and `|slope g 1 r| = |g r|/(1 − r) ≤ C(1 − r)`
   for `r < 1`; `hasDerivAt_iff_tendsto_slope` restricted to `𝓝[<] 1` and `tendsto_nhds_unique`
   give `DΨ(ω) ω = 0`. Tangential: `θ ↦ Ψ(ω exp(iθ)) ≡ 0` by step 2, its derivative at `0` is
   `DΨ(ω)(i ω) = 0`. Any `v = Re(v ω̄) • ω + Im(v ω̄) • (i ω)` (since `‖ω‖ = 1`), so `DΨ(ω) = 0`
   (`ContinuousLinearMap.ext`).
4. *Mean value along the radius*: for `1/2 ≤ ‖ζ‖ < 1`, `ω = ζ/‖ζ‖`; on
   `r ∈ [‖ζ‖, 1]`, `r ↦ DΨ(r ω)` has derivative of norm `≤ M₂` (`‖ω‖ = 1`, segment in `A`), so
   `‖DΨ(ζ)‖ = ‖DΨ(ζ) − DΨ(ω)‖ ≤ M₂ (1 − ‖ζ‖)` (`norm_image_sub_le_of_norm_deriv_le_segment'`).
5. For `‖ζ‖ < 1/2`: `‖DΨ(ζ)‖ ≤ M₁ ≤ 2M₁(1 − ‖ζ‖)`. Take `C = max M₂ (2M₁)`.

**`IsFlat.exists_abs_laplacian_le`**: `Δ Ψ` is continuous on `U` (`Δ = 4 lap`, `OC.continuousOn_lap`)
and `closedBall 0 1 ⊆ U` is compact.

**`integral_eq_setIntegral_of_isTestFunction`**: `ΔΦ = 0` off `tsupport Φ ⊆ 𝔻`
(`OC.laplacian_eq_zero_of_notMem_tsupport`) and `Φ = 0` off `𝔻`;
`setIntegral_eq_integral_of_forall_compl_eq_zero` (no integrability needed).

**`IsFlat.isTestFunction_cutoff_mul`**: `ContDiff ℝ ⊤ (χ_k Ψ)` via `contDiff_iff_contDiffAt`: at
`x ∈ U`, product of `contDiff_cutoff k` and `hΨ.contDiffAt (U ∈ 𝓝 x)`; at `x ∉ U`,
`x ∉ tsupport (cutoff k)` (`tsupport_cutoff_subset`, `𝔻 ⊆ U`), so `χ_k Ψ =ᶠ[𝓝 x] 0`
(`notMem_tsupport_iff_eventuallyEq`) and `contDiffAt_const.congr_of_eventuallyEq`.
`HasCompactSupport.mul_right`; `tsupport_mul_subset_left` + `tsupport_cutoff_subset`.

**`IsFlat.exists_abs_laplacian_cutoff_mul_le`**: for `ζ ∈ 𝔻`, `t = ‖ζ‖²`, by 3.2
`|Δ(χ_k Ψ)(ζ)| ≤ |ΔΨ(ζ)| + 4(|c′| + t|c″|)|Ψ(ζ)| + 4|c′| ‖DΨ(ζ)‖ ‖ζ‖` (`|c| ≤ 1`,
`ContinuousLinearMap.le_opNorm`). If `t ∉ [a_k, b_k]`: `c′ = c″ = 0`. Else
`1 − ‖ζ‖ ≤ 1 − t ≤ 1 − a_k = 2·2^{−k}`, so `|Ψ| ≤ 4C·4^{−k}`, `‖DΨ‖ ≤ 2C′2^{−k}` and the bound is
`B := C_Δ + 16 C (M₁ + M₂) + 8 M₁ C′` (constants of 3.1 and of the two lemmas above; take `C, C′ ≥ 0`).

### 3.4 `lintegral_one_sub_normSq_sq_lt_top` (Blaschke-type condition)

`Ψ₀ = (1 − ‖ζ‖²)²`, `Φ_k = χ_k Ψ₀ ≥ 0` test functions (3.3), `B` from 3.3. For each `k`:
- `hΔ.2 Φ_k`: `∫ v ΔΦ_k = ∫ Φ_k dμ`.
- `|∫ v ΔΦ_k| ≤ B ∫_𝔻 |v|` (`ΔΦ_k = 0` off `tsupport Φ_k ⊆ 𝔻`: `OC.laplacian_eq_zero_of_notMem_tsupport`;
  `setIntegral_eq_integral_of_forall_compl_eq_zero`; `norm_integral_le_of_norm_le`).
- `Φ_k` is continuous with compact support `⊆ 𝔻`, so `μ`-integrable
  (`μ (tsupport Φ_k) < ∞` by `hμ`; `Continuous.integrable_of_hasCompactSupport` needs a finite
  measure on the support — use `IntegrableOn` on `tsupport` + `integrableOn_iff_integrable_of_support_subset`,
  or `OC.integrable_of_measure_tsupport_lt_top` from `Potential/Weyl.lean`), and
  `ENNReal.ofReal (∫ Φ_k dμ) = ∫⁻ ofReal (Φ_k) dμ` (`ofReal_integral_eq_lintegral_ofReal`).
So `∫⁻_𝔻 ofReal Φ_k dμ ≤ ofReal(B ‖v‖_{L¹(𝔻)})`. Pointwise on `𝔻`, `Φ_k → Ψ₀` (eventually equal,
3.1), so Fatou (`lintegral_liminf_le`, integrands measurable) gives
`∫⁻_𝔻 ofReal Ψ₀ dμ ≤ liminf ∫⁻_𝔻 ofReal Φ_k dμ ≤ ofReal(B‖v‖₁) < ∞`.

### 3.5 `measure_lt_top_of_lintegral`, `sigmaFinite_restrict_disc`, `IsFlat.integrable`

- `measure_lt_top_of_lintegral`: a compact `K ⊆ 𝔻` lies in `closedBall 0 r` with `r < 1`
  (max of `‖·‖` on `K`, `IsCompact.exists_isMaxOn`); on `K`, `ofReal((1 − r²)²) ≤ ofReal((1 − ‖ζ‖²)²)`,
  so `ofReal((1 − r²)²) μ K ≤ ∫⁻_K … ≤ ∫⁻_𝔻 … < ∞` (`lintegral_mono_set`),
  and divide (`ENNReal.mul_lt_top_iff`, `(1 − r²)² > 0`).
- `sigmaFinite_restrict_disc`: `S n = closedBall 0 (1 − 1/(n + 2)) ∪ discᶜ`; `(μ.restrict disc) (S n) =
  μ (closedBall … ∩ disc) ≤ μ (closedBall …) < ∞` (`hμ`), `S` monotone, `⋃ S n = univ`;
  `Measure.FiniteSpanningSetsIn.sigmaFinite` (or `Measure.sigmaFinite_of_countable` with a cover).
- `IsFlat.integrable`: `|Ψ| ≤ C(1 − ‖ζ‖)² ≤ C(1 − ‖ζ‖²)²` on `𝔻` (`1 − ‖ζ‖ ≤ 1 − ‖ζ‖²`), so
  `∫⁻_𝔻 ‖Ψ‖ₑ dμ ≤ ofReal C · ∫⁻_𝔻 ofReal((1 − ‖ζ‖²)²) dμ < ∞` (take `C ≥ 0`: `max C 0`);
  measurability: `ContinuousOn.aestronglyMeasurable` on `𝔻` (`measurableSet_ball`).
  `HasFiniteIntegral` + `AEStronglyMeasurable` ⇒ `Integrable`.

### 3.6 `integral_eq_integral_mul_laplacian_of_isFlat` (extended Green identity)

`Φ_k = χ_k Ψ` (test functions, 3.3). For each `k`, `∫ v ΔΦ_k = ∫ Φ_k dμ` (`hΔ.2`), and both sides
are integrals over `𝔻` (`integral_eq_setIntegral_of_isTestFunction`).
- Left (`tendsto_setIntegral_mul_laplacian_cutoff_mul`): `∫_𝔻 v ΔΦ_k → ∫_𝔻 v ΔΨ` by dominated convergence
  (`tendsto_integral_of_dominated_convergence` on `volume.restrict disc`, bound `B |v|` from 3.3,
  pointwise: for `ζ ∈ 𝔻`, eventually `χ_k = 1` near `ζ` (3.1), so `Φ_k =ᶠ[𝓝 ζ] Ψ` and
  `ΔΦ_k ζ = ΔΨ ζ` (`laplacian_congr_nhds`); measurability: `ΔΦ_k` continuous).
- Right (`tendsto_setIntegral_cutoff_mul`, needs only `hfin`): `∫_𝔻 Φ_k dμ → ∫_𝔻 Ψ dμ` by
  dominated convergence on
  `μ.restrict disc` with bound `|Ψ|` (`|χ_k| ≤ 1`), integrable by 3.4 + `IsFlat.integrable`.
- `tendsto_nhds_unique`. The integrability half of the conclusion is `IsFlat.integrable`.

## 4. `Disc/RegKernel.lean`

### 4.1 The regularized kernel

`regKernel s z ζ = (4π)⁻¹(−S_s(‖ζ − z‖²) − log ‖1 − conj z ζ‖² + (1 − ‖ζ‖²) Re((1 + conj z ζ)/(1 − conj z ζ)))`
with `S_s = OC.sFun (s²/4) (s²)` (so that `OC.bumpKernel s = OC.kernel (s²/4) (s²)` and
`OC.wFun (s²/4) (s²) x = log ‖x‖² + S_s(‖x‖²)` match). Let `Ω_z = {ζ | 1 − conj z ζ ≠ 0}`.

- **`contDiffOn_regKernel`** (`s > 0`): `S_s` smooth (`OC.contDiff_sFun (OC.bump_pos hs) (OC.bump_lt hs)`)
  composed with `contDiff_norm_sq`; `ζ ↦ log ‖1 − conj z ζ‖²` smooth on `Ω_z`
  (`Real.contDiffAt_log` at nonzero points, `contDiff_norm_sq`); the last term is `re ∘` an analytic
  map on `Ω_z` times a smooth function (`ContDiffOn.restrict_scalars`, `Complex.reCLM.contDiff.comp_contDiffOn`).
- **`laplacian_regKernel`** (`ζ ∈ Ω_z`): Laplacian is additive and commutes with constants
  (`ContDiffAt.laplacian_add`, `ContDiffAt.laplacian_sub`, `laplacian_smul` / `laplacian_neg`); the three
  pieces are the helper lemmas `laplacian_sFun_normSq_sub`, `laplacian_log_normSq_one_sub_eq_zero`,
  `laplacian_one_sub_normSq_mul_re`:
  * `Δ_ζ(−S_s(‖ζ − z‖²)) = −4 lap(…) = −4(−π k_s(ζ − z)) = 4π k_s(ζ − z)`
    (`OC.laplacian_eq_four_mul_lap`, `OC.lap_comp_sub`, `OC.lap_sFun_normSq (OC.bump_pos hs) (OC.bump_lt hs)`,
    `OC.bumpKernel` unfolds to `OC.kernel (s²/4) (s²)`).
  * `Δ_ζ log ‖1 − conj z ζ‖² = 0`: `log ‖g‖² = 2 log ‖g‖` (`Real.log_pow`) with `g` analytic, `g ζ ≠ 0`:
    `AnalyticAt.harmonicAt_log_norm`; a harmonic function has `Δ = 0` (`HarmonicAt` is
    `ContDiffAt ∧ Δ =ᶠ 0`; use `.2.self_of_nhds` as in `OC.integral_mul_laplacian_eq_zero_of_harmonicOnNhd`).
  * `Δ_ζ[(1 − ‖ζ‖²) Re F(ζ)] = −4 P(z, ζ)` with `F(ζ) = (1 + w)/(1 − w)`, `w = conj z ζ`:
    `laplacian_comp_normSq_mul` with `c(t) = 1 − t` (`c′ = −1`, `c″ = 0`) gives
    `(1 − t)Δ(Re F) − 4 Re F − 4 D(Re F)(ζ)[ζ]`, `Δ(Re F) = 0` (`AnalyticAt.harmonicAt_re`),
    `D(Re F)(ζ)[ζ] = Re(F′(ζ) ζ)` (`fderiv_re_apply`), `F′(ζ) = 2 conj z/(1 − w)²`.
    Algebra: `F + ζF′ = (1 + w)/(1 − w) + 2w/(1 − w)² = (1 + 2w − w²)/(1 − w)²`, and
    `P(z, ζ) = 2 Re((1 − conj ζ z)⁻²) − 1 = 2 Re((1 − w)⁻²) − 1 = Re((1 + 2w − w²)/(1 − w)²)`
    since `1 − conj ζ z = conj(1 − w)` (`Complex.conj_re` after `map_inv₀`, `map_pow`); `field_simp; ring` in `ℂ`
    then `congrArg re`.
  Total `(4π)⁻¹(4π k_s(ζ − z) − 4P(z, ζ)) = k_s(ζ − z) − π⁻¹ P(z, ζ)`. (sympy check: N12-1.)
- **`regKernel_eq_sub_wFun`** (`ζ ≠ z`, `ζ ∈ Ω_z`): by `discKernel_eq_log_pseudoHyp`-type algebra:
  `log(‖ζ − z‖²/‖1 − conj ζ z‖²) = log ‖ζ − z‖² − log ‖1 − conj z ζ‖²` (`Real.log_div`, both `≠ 0`;
  `‖1 − conj ζ z‖ = ‖1 − conj z ζ‖`), the rational terms equal `(1 − ‖ζ‖²) Re F` as in 1.1
  (note `Re((1 + w̄)/(1 − w̄)) = Re((1 + w)/(1 − w))`), and `OC.wFun … (ζ − z) = log ‖ζ − z‖² + S_s(‖ζ − z‖²)`
  (definitional: `OC.wFun a b x = OC.wFn (OC.planeProfile a b) b x`, `OC.wFn p b x = log ‖x‖² + OC.sFn p b ‖x‖²`).
- **`regKernel_eq_discKernel`** (`0 < s ≤ ‖ζ − z‖`): `OC.wFun_eq_zero (OC.bump_pos hs) (OC.bump_lt hs)
  (pow_le_pow_left₀ hs.le hsz 2)` and the previous item (`ζ ≠ z` since `‖ζ − z‖ ≥ s > 0`).
- **`exists_abs_regKernel_sub_le`**: `C₀` from `OC.exists_abs_wFun_bump_le`; by
  `regKernel_eq_sub_wFun`, `|regKernel − K| = (4π)⁻¹|W_s(ζ − z)| ≤ (4π)⁻¹(|log‖ζ − z‖²| + C₀)` and
  `|log ‖x‖²| = 2|log ‖x‖|` (`Real.log_pow`).
- **`isFlat_regKernel`** (`0 < s ≤ (1 − ‖z‖)/2`, `z ∈ 𝔻`): `U = Ω_z` (open, `isOpen_ne_fun`;
  `closedBall 0 1 ⊆ Ω_z` because `‖conj z ζ‖ ≤ ‖z‖ < 1`). Bound with `ρ₀ = (1 + ‖z‖)/2`:
  * `‖ζ‖ ≥ ρ₀`, `ζ ∈ 𝔻`: `‖ζ − z‖ ≥ (1 − ‖z‖)/2 ≥ s`, so `regKernel = K(z, ζ)` and by 1.4 with
    `D ≥ 1 − ‖z‖`, `D ≤ 2`, `‖ζ − z‖ ≥ (1 − ‖z‖)/2`, `(1 − ‖ζ‖²)² ≤ 4(1 − ‖ζ‖)²`:
    `|regKernel| ≤ 16/π (1 − ‖z‖)⁻² (1 + log(4/(1 − ‖z‖))) (1 − ‖ζ‖)²`.
  * `‖ζ‖ < ρ₀`: `|regKernel| ≤ M` (continuous on the compact `closedBall 0 ρ₀ ⊆ Ω_z`) and
    `1 − ‖ζ‖ > (1 − ‖z‖)/2`, so `|regKernel| ≤ 4M(1 − ‖z‖)⁻² (1 − ‖ζ‖)²`.
- **`integral_regKernel_eq`**: 3.6 with `Ψ = regKernel s z` and the formula for `ΔΨ` on `𝔻 ⊆ Ω_z`:
  `∫_𝔻 v(ζ)(k_s(ζ − z) − π⁻¹P(z, ζ)) = ∫_𝔻 v k_s(· − z) − π⁻¹ ∫_𝔻 v P(z, ·)` (`integral_sub`; both
  integrable: `k_s ≤ 4/(π s²)` (`OC.bumpKernel_le`), `|P(z, ·)| ≤ 2(1 − ‖z‖)⁻² + 1` on `𝔻` (2.4)),
  and `harmonicProj v z = π⁻¹ ∫_𝔻 v P(z, ·)` by definition (`integral_const_mul`).

### 4.2 Good points

- **`ae_measure_singleton_eq_zero`**: `ν = μ.restrict disc` is `σ`-finite (3.5). The diagonal
  `Δ = {(z, ζ) | z = ζ}` is measurable (`measurableSet_diagonal`). Tonelli
  (`lintegral_lintegral_swap`, or `Measure.prod_apply` both ways):
  `∫⁻_{z ∈ 𝔻} ν {z} dA = ∫⁻ ζ, volume (disc ∩ {ζ}) dν = 0` (`Measure.measure_singleton`/`NoAtoms`
  for `volume` on `ℂ`). Hence `ν {z} = 0` for a.e. `z ∈ 𝔻` (`lintegral_eq_zero_iff`, measurability of
  `z ↦ ν {z}` by `measurable_measure_prodMk_left`), and for `z ∈ 𝔻`, `ν {z} = μ {z}`.
- **`ae_integrableOn_log_norm_sub`**: for `n ≥ 2`, `R = 1 − 1/n`, `B = ball 0 R`, `μ B < ∞` (`hμ` with
  `closedBall 0 R`). With `M` from `OC.integrableOn_log_norm_sub_uniform (closedBall 0 1) (closedBall 0 1)`:
  `∫⁻_{z∈B} ∫⁻_{ζ∈B} ‖log ‖ζ − z‖‖ₑ dμ dA = ∫⁻_{ζ∈B} ∫⁻_{z∈B} … dA dμ ≤ ofReal M · μ B < ∞`
  (Tonelli; `norm_sub_rev`; `ofReal_integral_eq_lintegral_ofReal`). So for a.e. `z ∈ B`,
  `∫⁻_{ζ ∈ B} ‖log ‖ζ − z‖‖ₑ dμ < ∞` (`ae_lt_top`), i.e. `IntegrableOn (log ‖· − z‖) B μ`
  (measurable integrand); take `r = R − ‖z‖ > 0`, `ball z r ⊆ B`. Glue over `n`:
  `disc = ⋃ₙ ball 0 (1 − 1/(n+2))` and `ae_restrict_iUnion_iff`.
- **`tendsto_integral_regKernel`**: fix `z ∈ 𝔻` with `μ {z} = 0` and `hlog` on `ball z r`. Let
  `s₀ = min 1 (min ((1 − ‖z‖)/2) r) > 0` and `B₀ = ball z s₀` (`closure ⊆ 𝔻` compact, so `μ B₀ < ∞` by
  `measure_lt_top_of_lintegral hfin`). For `0 < s ≤ s₀`:
  * `regKernel s z` is flat (4.1), hence `μ|𝔻`-integrable (`IsFlat.integrable hfin`).
  * On `𝔻 ∖ {z}`: `regKernel s z ζ − K(z, ζ) = −(4π)⁻¹ W_s(ζ − z)` (4.1), which vanishes unless
    `‖ζ − z‖ < s` (`regKernel_eq_discKernel`) and is bounded by `(4π)⁻¹(2|log ‖ζ − z‖| + C₀)`
    (`exists_abs_regKernel_sub_le`, `s ≤ 1`).
  * Hence `K(z, ·) = regKernel s₀ z + (4π)⁻¹ W_{s₀}(· − z)` `μ|𝔻`-a.e. (the exceptional point `z` is
    `μ`-null), and the second term is bounded by `(2|log ‖· − z‖| + C₀) 1_{B₀}`, integrable
    (`hlog` restricted to `B₀ ⊆ ball z r`, `μ B₀ < ∞`). So `Integrable (discKernel z) (μ.restrict disc)`.
  * `|∫_𝔻 regKernel s z dμ − ∫_𝔻 K(z, ·) dμ| ≤ (4π)⁻¹ ∫ (2|log ‖ζ − z‖| + C₀) 1_{ball z s ∖ {z}}(ζ) dμ → 0`
    as `s → 0⁺` (dominated convergence along `𝓝[>] 0`, `tendsto_integral_filter_of_dominated_convergence`;
    pointwise the indicator tends to `0` for `ζ ≠ z`). So the limit is `discSolution μ z`.
- **`ae_integrable_discKernel`**: `hμ := measure_lt_top_of_lintegral hfin`; `filter_upwards`
  `ae_restrict_mem measurableSet_ball`, `ae_measure_singleton_eq_zero hμ`,
  `ae_integrableOn_log_norm_sub hμ`, and take the first half of `tendsto_integral_regKernel`.

## 5. `Disc/Decomposition.lean`

### 5.1 `BrOC.disc_decomposition`

1. `lintegral_one_sub_normSq_sq_lt_top hv hμ hΔ` (first conjunct; call it `hfin`).
2. `ae_integrable_discKernel hfin` (second conjunct).
3. Let `g = disc.indicator v` (integrable, hence `LocallyIntegrable`). `filter_upwards` over
   `ae_restrict_mem`, `ae_measure_singleton_eq_zero hμ`, `ae_integrableOn_log_norm_sub hμ`, and
   `ae_restrict_of_ae (OC.ae_tendsto_integral_bumpKernel_mul hg)`. At such `z ∈ 𝔻`:
   * `A(s) := ∫_𝔻 v k_s(· − z) = ∫ k_s(w − z) g(w) dw` (`integral_indicator`, `mul_comm`)
     `→ g z = v z` as `s → 0⁺`.
   * For `0 < s ≤ (1 − ‖z‖)/2`: `∫_𝔻 regKernel s z dμ = A(s) − ℙv(z)` (`integral_regKernel_eq`).
   * `∫_𝔻 regKernel s z dμ → 𝕂[μ](z)` (`tendsto_integral_regKernel`).
   So `𝕂[μ](z) = v(z) − ℙv(z)` (`tendsto_nhds_unique` after `Tendsto.congr'` with
   `eventually_nhdsWithin_of_forall`/`Ioo_mem_nhdsGT`). `linarith`.

### 5.2 Consequences

- **`harmonicProj_ae_eq_self`**: 5.1 with `μ = 0` (`hμ` trivial; `discSolution 0 = 0` by
  `Measure.restrict_zero`, `integral_zero_measure`).
- **`disc_decomposition_smooth`**: `Δv` is continuous on `U ⊇ closedBall 0 1` compact, so
  `Δv ≥ −4M` on `closedBall 0 1` for some `M ≥ 0`. Put `v₁ = v + M‖·‖²`, `v₂ = M‖·‖²` (both `C²` on `U`,
  `Δ(M‖·‖²) = 4M` by `OC.lap_const_mul_normSq` and `OC.laplacian_eq_four_mul_lap`), and
  `μᵢ = (volume.restrict disc).withDensity (ofReal ∘ Δvᵢ)` (`Δv₁ = Δv + 4M ≥ 0`, `Δv₂ = 4M` on `𝔻`).
  * `IsWeakLaplacian disc vᵢ μᵢ` (`isWeakLaplacian_withDensity_of_contDiffOn`): local integrability (continuous on `𝔻`); for a test function `Φ`,
    `∫ vᵢ ΔΦ = ∫ Δvᵢ Φ` (`OC.integral_mul_laplacian_of_contDiffOn hU`) `= ∫_𝔻 Δvᵢ Φ`
    (`Φ = 0` off `𝔻`) `= ∫ Φ dμᵢ` (`integral_withDensity_eq_integral_smul₀`, `ENNReal.toReal_ofReal`
    with `Δvᵢ ≥ 0` on `𝔻`). Local finiteness of `μᵢ`: bounded density.
  * `vᵢ ∈ L¹(𝔻)` (continuous on the compact closed disc).
  * Apply 5.1 to both, subtract a.e.: `v = (ℙv₁ − ℙv₂) + (𝕂μ₁ − 𝕂μ₂)`; `ℙ` is linear on `L¹(𝔻)`
    (`integral_sub`), and `𝕂μ₁(z) − 𝕂μ₂(z) = ∫_𝔻 K(z, ζ)(Δv(ζ) + 4M) − ∫_𝔻 K(z, ζ) 4M = ∫_𝔻 K(z, ζ) Δv(ζ)`
    (`integral_withDensity_eq_integral_smul₀`, `integrableOn_discKernel_right`, `Δv` bounded on `𝔻`).
- **`stronglyMeasurable_discSolution`**: `haveI := sigmaFinite_restrict_disc hμ`;
  `(measurable_discKernel.stronglyMeasurable).integral_prod_right` (`MeasureTheory.StronglyMeasurable.integral_prod_right`
  with `ν := μ.restrict disc`).
- **`isWeakLaplacian_discSolution`** (`hfin`): `hμ := measure_lt_top_of_lintegral hfin`,
  `ν = μ.restrict disc` σ-finite.
  1. *`L¹_loc`* (helper `exists_lintegral_discKernel_le`): for compact `L ⊆ 𝔻 ⊆ closedBall 0 r`
     (`r < 1`):
     `∫⁻_L ‖𝕂μ‖ₑ ≤ ∫⁻_{closedBall 0 r} ∫⁻ ‖K(z, ζ)‖ₑ dν dA = ∫⁻ ∫⁻_{closedBall 0 r} ‖K(z, ζ)‖ₑ dA dν
     ≤ ofReal C_r ∫⁻ ofReal((1 − ‖ζ‖²)²) dν < ∞` (`eNorm_integral_le_lintegral_eNorm`, Tonelli,
     `exists_integral_abs_discKernel_le`); measurability from `stronglyMeasurable_discSolution`.
  2. For a test function `Φ` (`tsupport Φ ⊆ closedBall 0 r`, `r < 1`):
     `∫ 𝕂μ ΔΦ = ∫_x ∫_ζ K(x, ζ) ΔΦ(x) dν dx` (`integral_mul_const`) `= ∫_ζ ∫_x K(x, ζ) ΔΦ(x) dx dν`
     (`integral_integral_swap`; integrable on `volume.prod ν` because
     `∫_ζ ∫_x |K||ΔΦ| ≤ ‖ΔΦ‖_∞ C_r ∫ (1 − ‖ζ‖²)² dν < ∞`, `integrable_prod_iff'`)
     `= ∫_ζ Φ(ζ) dν` (1.5 for `ν`-a.e. `ζ ∈ 𝔻`) `= ∫ Φ dμ` (`setIntegral_eq_integral_of_forall_compl_eq_zero`).
- **`lintegral_lt_top_of_ae_integrable`**: the set of good `z` in `ball 0 (1/4) ⊆ 𝔻` has full measure
  there and `volume (ball 0 (1/4)) > 0`, so there is `z₀`, `‖z₀‖ < 1/4`, with `K(z₀, ·) ∈ L¹(ν)`
  (`Measure.exists_mem_of_measure_ne_zero_of_ae` / `ae_iff` + `measure_pos_of_nonempty_interior`).
  Split `𝔻 = closedBall 0 (3/4) ∪ {3/4 < ‖ζ‖ < 1}`: on the first,
  `∫⁻ ofReal((1 − ‖ζ‖²)²) dμ ≤ μ(closedBall 0 (3/4)) < ∞` (`hμ`); on the second,
  `(1 − ‖ζ‖²)² ≤ 64π |K(z₀, ζ)|` (`discKernel_le_neg`), so `≤ ofReal(64π) ∫⁻ ‖K(z₀, ·)‖ₑ dν < ∞`.
- **`solution_memLp_iff`** (`1 < p`). (⇒) `u ∈ L^p(𝔻)` ⇒ `u ∈ L¹(𝔻)` (`MemLp.integrable`,
  `IsFiniteMeasure (volume.restrict disc)`, `1 ≤ ofReal p`). `disc_decomposition` gives the a.e.
  integrability and `𝕂μ =ᵐ u − ℙu`; `u − ℙu ∈ L^p` (`harmonicProj_bounded hp`, `MemLp.sub`);
  `MemLp.ae_eq`. (⇐) `hfin := lintegral_lt_top_of_ae_integrable hμ hint`; `u := discSolution μ`,
  `isWeakLaplacian_discSolution hfin`.
- **`integral_discSolution_mul_eq_zero`**: `u ∈ L²(𝔻) ⊆ L¹(𝔻)`; by 5.1, `𝕂μ =ᵐ u − ℙu`, so
  `∫ 𝕂μ h = ∫ u h − ∫ ℙu h` (`integral_congr_ae`, `integral_sub`; products integrable by
  `MemLp.integrable_mul` with `L² × L²`, `ℙu ∈ L²` by `harmonicProj_bounded` with `p = 2`,
  `ENNReal.ofReal 2 = 2`). `∫ ℙu · h = ∫ u · ℙh` (2.7) `= ∫ u h` (`harmonicProj_ae_eq_self`, `h ∈ L¹`).
- **`discSolution_minimal`**: (1) `𝕂μ =ᵐ u − ℙu ∈ L²`. (2) `isWeakLaplacian_discSolution` with
  `hfin` from 5.1. (3) `u =ᵐ ℙu + 𝕂μ`, so `∫ u² = ∫ (ℙu)² + 2∫ ℙu 𝕂μ + ∫ 𝕂μ²` and
  `∫ 𝕂μ · ℙu = 0` (previous item with `h = ℙu`: `ℙu ∈ L²`, `isWeakLaplacian_harmonicProj`);
  hence `∫ 𝕂μ² ≤ ∫ u²` (`∫ (ℙu)² ≥ 0`, `integral_nonneg`).

---

## 6. Lean statements

(Verbatim from the scaffold; proofs elided as `sorry`.)

```lean
-- BrunaOrtegaCerda/Disc/Calculus.lean
namespace BrOC

namespace Disc

/-! ## Product rules -/

/-- **Product rule for the Laplacian** of real functions on `ℂ`:
`Δ(fg) = f Δg + g Δf + 2 ⟨∇f, ∇g⟩`. -/
theorem laplacian_mul {f g : ℂ → ℝ} {ζ : ℂ} (hf : ContDiffAt ℝ 2 f ζ) (hg : ContDiffAt ℝ 2 g ζ) :
    Δ (fun w ↦ f w * g w) ζ =
      f ζ * Δ g ζ + g ζ * Δ f ζ +
        2 * (fderiv ℝ f ζ 1 * fderiv ℝ g ζ 1 + fderiv ℝ f ζ I * fderiv ℝ g ζ I) := sorry

/-- The derivative of `w ↦ c(|w|²)`: `D[c(|·|²)](ζ)[h] = 2 c′(|ζ|²) ⟨ζ, h⟩`. -/
theorem fderiv_comp_normSq_apply {c : ℝ → ℝ} {ζ : ℂ} (hc : DifferentiableAt ℝ c (‖ζ‖ ^ 2))
    (h : ℂ) :
    fderiv ℝ (fun w ↦ c (‖w‖ ^ 2)) ζ h = 2 * deriv c (‖ζ‖ ^ 2) * (ζ.re * h.re + ζ.im * h.im) := sorry

/-- **Radial factor times a function**:
`Δ(c(|ζ|²) Ψ) = c ΔΨ + 4 (c′ + |ζ|² c″) Ψ + 4 c′ DΨ(ζ)[ζ]`. -/
theorem laplacian_comp_normSq_mul {c : ℝ → ℝ} {Ψ : ℂ → ℝ} {ζ : ℂ} (hc : ContDiff ℝ 2 c)
    (hΨ : ContDiffAt ℝ 2 Ψ ζ) :
    Δ (fun w ↦ c (‖w‖ ^ 2) * Ψ w) ζ =
      c (‖ζ‖ ^ 2) * Δ Ψ ζ +
        4 * (deriv c (‖ζ‖ ^ 2) + ‖ζ‖ ^ 2 * deriv (deriv c) (‖ζ‖ ^ 2)) * Ψ ζ +
        4 * deriv c (‖ζ‖ ^ 2) * fderiv ℝ Ψ ζ ζ := sorry

/-- `D(log |g|²)(z)[h] = 2 Re(g′(z) h / g(z))` for `g` holomorphic at `z`, `g z ≠ 0`. -/
theorem fderiv_log_normSq_apply {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z)
    (hz : g z ≠ 0) (h : ℂ) :
    fderiv ℝ (fun w ↦ Real.log (‖g w‖ ^ 2)) z h = 2 * (deriv g z * h / g z).re := sorry

/-- `D(Re F)(z)[h] = Re(F′(z) h)` for `F` holomorphic at `z`. -/
theorem fderiv_re_apply {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z) (h : ℂ) :
    fderiv ℝ (fun w ↦ (F w).re) z h = (deriv F z * h).re := sorry

/-! ## Elementary inequalities -/

/-- `log(1 − t) + t ≤ −t²/2` for `0 ≤ t < 1`. -/
theorem log_one_sub_add_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    Real.log (1 - t) + t ≤ -(t ^ 2 / 2) := sorry

/-- `t²/2 ≤ (1 − t) log(1 − t) + t ≤ t²` for `0 ≤ t ≤ 1` (with `0 · log 0 = 0` at `t = 1`). -/
theorem sq_div_two_le_and_le_sq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    t ^ 2 / 2 ≤ (1 - t) * Real.log (1 - t) + t ∧ (1 - t) * Real.log (1 - t) + t ≤ t ^ 2 := sorry

/-- `(log s)² ≤ 4/s` for `0 < s ≤ 2`. -/
theorem sq_log_le_four_div {s : ℝ} (h0 : 0 < s) (h2 : s ≤ 2) : Real.log s ^ 2 ≤ 4 / s := sorry

/-- `t |log t| ≤ e⁻¹` for `0 ≤ t ≤ 1`. -/
theorem mul_abs_log_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t * |Real.log t| ≤ Real.exp (-1) := sorry

end Disc

end BrOC
```

```lean
-- BrunaOrtegaCerda/Disc/Kernel.lean
namespace BrOC

namespace Disc

/-- The part of `K(·, ζ)` that is harmonic on `{z : ζ̄ z ≠ 1}`:
`(1 − |ζ|²) Re((1 + ζ̄ z)/(1 − ζ̄ z)) = (1 − |ζ|²)(1 − |ζ|²|z|²)/|1 − ζ̄ z|²`. -/
def poissonPart (ζ z : ℂ) : ℝ :=
  (1 - ‖ζ‖ ^ 2) * ((1 + conj ζ * z) / (1 - conj ζ * z)).re

/-- The kernel `K` of `Defs` agrees with the kernel `OC.kDisc` of the vendored library on
`𝔻 × 𝔻`. -/
theorem discKernel_eq_kDisc {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    discKernel z ζ = OC.kDisc z ζ := sorry

/-- **The clean form of (4).**  For all `z, ζ ∈ ℂ` (both sides vanish when `ζ̄ z = 1`):
`K(z, ζ) = (2π)⁻¹ log ρ(ζ, z) + (4π)⁻¹ (1 − |ζ|²) Re((1 + ζ̄ z)/(1 − ζ̄ z))`. -/
theorem discKernel_eq_log_pseudoHyp (z ζ : ℂ) :
    discKernel z ζ =
      (2 * Real.pi)⁻¹ * Real.log (OC.pseudoHyp ζ z) + (4 * Real.pi)⁻¹ * poissonPart ζ z := sorry

/-- `z ↦ (1 − |ζ|²) Re((1 + ζ̄ z)/(1 − ζ̄ z))` is harmonic where `ζ̄ z ≠ 1`. -/
theorem harmonicOnNhd_poissonPart (ζ : ℂ) :
    InnerProductSpace.HarmonicOnNhd (poissonPart ζ) {z | 1 - conj ζ * z ≠ 0} := sorry

/-- The uncurried kernel is Borel measurable. -/
theorem measurable_discKernel : Measurable (Function.uncurry discKernel) := sorry

/-- **Estimate (5)** (p. 582), with the explicit constant `4/π`:
`|K(z, ζ)| ≤ (4/π) ((1 − |ζ|²)/|1 − ζ̄ z|)² (1 + log |(1 − ζ̄ z)/(ζ − z)|)` on `𝔻 × 𝔻`
(at `z = ζ` the logarithm is `log 0 = 0` in Lean and the bound still holds). -/
theorem abs_discKernel_le {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    |discKernel z ζ| ≤
      4 / Real.pi * ((1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖) ^ 2 *
        (1 + Real.log (‖1 - conj ζ * z‖ / ‖ζ - z‖)) := sorry

/-- **(★) Bound uniform in `ζ`**: `|K(z, ζ)| ≤ (16/π)(1 + log 2 + |log |z − ζ||)` on `𝔻 × 𝔻`
(from (5), `(1 − |ζ|²)/|1 − ζ̄ z| ≤ 2` and `|1 − ζ̄ z| ≤ 2`). -/
theorem abs_discKernel_le_log {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    |discKernel z ζ| ≤ 16 / Real.pi * (1 + Real.log 2 + |Real.log ‖z - ζ‖|) := sorry

/-- **(★★) Bound in the second variable**:
`|K(z, ζ)| ≤ (4/π)(1 − |z|)⁻² (1 + log 2 + |log |z − ζ||)` on `𝔻 × 𝔻`
(from (5), `|1 − ζ̄ z| ≥ 1 − |z|` and `1 − |ζ|² ≤ 1`). -/
theorem abs_discKernel_le_log' {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    |discKernel z ζ| ≤ 4 / Real.pi * (1 - ‖z‖)⁻¹ ^ 2 * (1 + Real.log 2 + |Real.log ‖z - ζ‖|) := sorry

/-- **`Δ_z K(·, ζ) = δ_ζ`** against `C²` functions with compact support in `𝔻`. -/
theorem integral_discKernel_mul_laplacian {ζ : ℂ} (hζ : ζ ∈ disc) {Φ : ℂ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hc : HasCompactSupport Φ) (hs : tsupport Φ ⊆ disc) :
    ∫ z, discKernel z ζ * Δ Φ z = Φ ζ := sorry

/-- `K(·, ζ) ∈ L²(𝔻)` (it is bounded by `C (1 + |log |z − ζ||)` on `𝔻`). -/
theorem memLp_two_discKernel_left {ζ : ℂ} (hζ : ζ ∈ disc) :
    MemLp (fun z ↦ discKernel z ζ) 2 (volume.restrict disc) := sorry

/-- `K(·, ζ) ∈ L¹(𝔻)`. -/
theorem integrableOn_discKernel_left {ζ : ℂ} (hζ : ζ ∈ disc) :
    IntegrableOn (fun z ↦ discKernel z ζ) disc := sorry

/-- `K(z, ·) ∈ L¹(𝔻)` for `z ∈ 𝔻` (it is bounded by `C_z (1 + |log |ζ − z||)` on `𝔻`). -/
theorem integrableOn_discKernel_right {z : ℂ} (hz : z ∈ disc) :
    IntegrableOn (discKernel z) disc := sorry

/-- `Δ K(·, ζ) = δ_ζ` on `𝔻` in the sense of `IsWeakLaplacian`. -/
theorem isWeakLaplacian_discKernel {ζ : ℂ} (hζ : ζ ∈ disc) :
    IsWeakLaplacian disc (fun z ↦ discKernel z ζ) (Measure.dirac ζ) := sorry

/-- **Local `L¹` bound in the first variable.** For `r < 1` there is `C` with
`∫_{|z| ≤ r} |K(z, ζ)| dA(z) ≤ C (1 − |ζ|²)²` for every `ζ ∈ 𝔻`. -/
theorem exists_integral_abs_discKernel_le {r : ℝ} (hr : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ disc,
      IntegrableOn (fun z ↦ discKernel z ζ) (closedBall 0 r) ∧
        ∫ z in closedBall 0 r, |discKernel z ζ| ≤ C * (1 - ‖ζ‖ ^ 2) ^ 2 := sorry

/-- **A pointwise lower bound for `−K`.** For `|z| ≤ 1/4` and `3/4 ≤ |ζ| < 1`,
`K(z, ζ) ≤ −(1 − |ζ|²)² / (64π)`. -/
theorem discKernel_le_neg {z ζ : ℂ} (hz : ‖z‖ ≤ 1 / 4) (hζ1 : 3 / 4 ≤ ‖ζ‖) (hζ : ζ ∈ disc) :
    discKernel z ζ ≤ -(64 * Real.pi)⁻¹ * (1 - ‖ζ‖ ^ 2) ^ 2 := sorry

end Disc

end BrOC
```

```lean
-- BrunaOrtegaCerda/Disc/Projection.lean
namespace BrOC

namespace Disc

/-- **Weighted Schur test.** Let `k ≥ 0` be a measurable kernel on a `σ`-finite (s-finite) measure
space, `h` a weight with `0 < h < ∞` a.e., `p, q` conjugate exponents, and
`∫ k(x, y) h(y)^q dν(y) ≤ A h(x)^q`, `∫ k(x, y) h(x)^p dν(x) ≤ B h(y)^p` (a.e.).  Then
`∫ (∫ k(x, y) F(y) dν(y))^p dν(x) ≤ A^{p/q} B ∫ F^p dν`. -/
theorem schur_test_weighted {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {k : X → X → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) {h : X → ℝ≥0∞} (hh : Measurable h)
    (h0 : ∀ᵐ x ∂ν, h x ≠ 0) (htop : ∀ᵐ x ∂ν, h x ≠ ∞) {p q : ℝ} (hpq : p.HolderConjugate q)
    {A B : ℝ≥0∞} (hA : ∀ᵐ x ∂ν, ∫⁻ y, k x y * h y ^ q ∂ν ≤ A * h x ^ q)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, k x y * h x ^ p ∂ν ≤ B * h y ^ p) {F : X → ℝ≥0∞}
    (hF : AEMeasurable F ν) :
    ∫⁻ x, (∫⁻ y, k x y * F y ∂ν) ^ p ∂ν ≤ A ^ (p / q) * B * ∫⁻ x, F x ^ p ∂ν := sorry

/-- **Forelli–Rudin** (the case needed for Lemma 4.1): for `0 < s < 1` and `z ∈ 𝔻`,
`∫_𝔻 |1 − z ζ̄|⁻² (1 − |ζ|)^{−s} dA(ζ) ≤ 2π/(s(1−s)) (1 − |z|)^{−s}`. -/
theorem lintegral_inv_normSq_mul_rpow_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ}
    (hz : z ∈ disc) :
    ∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ENNReal.ofReal ((1 - ‖ζ‖) ^ (-s)) ≤
      ENNReal.ofReal (2 * Real.pi / (s * (1 - s))) * ENNReal.ofReal ((1 - ‖z‖) ^ (-s)) := sorry

/-- The same Forelli–Rudin bound, integrating in the first variable. -/
theorem lintegral_inv_normSq_mul_rpow_le' {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {ζ : ℂ}
    (hζ : ζ ∈ disc) :
    ∫⁻ z in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ENNReal.ofReal ((1 - ‖z‖) ^ (-s)) ≤
      ENNReal.ofReal (2 * Real.pi / (s * (1 - s))) * ENNReal.ofReal ((1 - ‖ζ‖) ^ (-s)) := sorry

end Disc

/-- **Lemma 4.1** (p. 582). The kernel `|1 − z ζ̄|⁻²` defines a bounded integral operator on
`L^p(𝔻)`, `1 < p < ∞`: there is `C` with
`∫_𝔻 (∫_𝔻 |1 − z ζ̄|⁻² F(ζ) dA(ζ))^p dA(z) ≤ C ∫_𝔻 F^p dA` for every measurable `F ≥ 0`. -/
theorem lemma4_1 {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℂ → ℝ≥0∞, AEMeasurable F (volume.restrict disc) →
      ∫⁻ z in disc, (∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * F ζ) ^ p ≤
        ENNReal.ofReal C * ∫⁻ z in disc, F z ^ p := sorry

namespace Disc

/-- The kernel of `ℙ` is measurable. -/
theorem measurable_harmonicBergmanKernel :
    Measurable (Function.uncurry harmonicBergmanKernel) := sorry

/-- The kernel of `ℙ` is symmetric. -/
theorem harmonicBergmanKernel_comm (z ζ : ℂ) :
    harmonicBergmanKernel z ζ = harmonicBergmanKernel ζ z := sorry

/-- `|P(z, ζ)| ≤ 6 |1 − z ζ̄|⁻²` on `𝔻 × 𝔻`. -/
theorem abs_harmonicBergmanKernel_le {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    |harmonicBergmanKernel z ζ| ≤ 6 * ‖1 - z * conj ζ‖⁻¹ ^ 2 := sorry

/-- For `|z| ≤ r < 1` and `|ζ| ≤ 1`, `|P(z, ζ)| ≤ 2/(1 − r)² + 1`. -/
theorem abs_harmonicBergmanKernel_le_of_norm_le {r : ℝ} (hr : r < 1) {z ζ : ℂ} (hz : ‖z‖ ≤ r)
    (hζ : ‖ζ‖ ≤ 1) : |harmonicBergmanKernel z ζ| ≤ 2 / (1 - r) ^ 2 + 1 := sorry

/-- `P(·, ζ)` is harmonic where `1 − ζ̄ z ≠ 0` (in particular on a neighbourhood of the closed
disc when `ζ ∈ 𝔻`). -/
theorem harmonicOnNhd_harmonicBergmanKernel (ζ : ℂ) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ harmonicBergmanKernel z ζ)
      {z | 1 - conj ζ * z ≠ 0} := sorry

/-- For `v ∈ L¹(𝔻)`, `ℙ v` is weakly harmonic on `𝔻` (Fubini and `∫ P(·, ζ) ΔΦ = 0`). -/
theorem isWeakLaplacian_harmonicProj {v : ℂ → ℝ} (hv : IntegrableOn v disc) :
    IsWeakLaplacian disc (harmonicProj v) 0 := sorry

/-- **`ℙ` is bounded on `L^p(𝔻)`, `1 < p < ∞`** (p. 582, after Lemma 4.1). -/
theorem harmonicProj_bounded {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℂ → ℝ, MemLp v (ENNReal.ofReal p) (volume.restrict disc) →
      MemLp (harmonicProj v) (ENNReal.ofReal p) (volume.restrict disc) ∧
        eLpNorm (harmonicProj v) (ENNReal.ofReal p) (volume.restrict disc) ≤
          ENNReal.ofReal C * eLpNorm v (ENNReal.ofReal p) (volume.restrict disc) := sorry

/-- `ℙ` is symmetric on `L²(𝔻)`: `∫ ℙu · w = ∫ u · ℙw`. -/
theorem integral_harmonicProj_mul_eq {u w : ℂ → ℝ} (hu : MemLp u 2 (volume.restrict disc))
    (hw : MemLp w 2 (volume.restrict disc)) :
    ∫ z in disc, harmonicProj u z * w z = ∫ z in disc, u z * harmonicProj w z := sorry

end Disc

end BrOC
```

```lean
-- BrunaOrtegaCerda/Disc/Flat.lean
namespace BrOC

namespace Disc

/-! ## Radial cutoffs -/

/-- The radial profile of the `k`-th cutoff: `1` on `t ≤ 1 − 2^{1−k}`, `0` on `t ≥ 1 − 2^{−k}`. -/
def cutProf (k : ℕ) : ℝ → ℝ :=
  OC.cutProfile (1 - 2 * (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ k)

/-- The `k`-th cutoff `χ_k(ζ) = c_k(|ζ|²)`: smooth, `1` on `|ζ|² ≤ 1 − 2^{1−k}`, `0` on
`|ζ|² ≥ 1 − 2^{−k}`. -/
def cutoff (k : ℕ) (ζ : ℂ) : ℝ :=
  cutProf k (‖ζ‖ ^ 2)

theorem contDiff_cutProf (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutProf k) := sorry

theorem contDiff_cutoff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutoff k) := sorry

theorem cutoff_mem_Icc (k : ℕ) (ζ : ℂ) : cutoff k ζ ∈ Icc (0 : ℝ) 1 := sorry

theorem cutoff_eq_one {k : ℕ} {ζ : ℂ} (h : ‖ζ‖ ^ 2 ≤ 1 - 2 * (2 : ℝ)⁻¹ ^ k) :
    cutoff k ζ = 1 := sorry

theorem cutoff_eq_zero {k : ℕ} {ζ : ℂ} (h : 1 - (2 : ℝ)⁻¹ ^ k ≤ ‖ζ‖ ^ 2) : cutoff k ζ = 0 := sorry

theorem hasCompactSupport_cutoff (k : ℕ) : HasCompactSupport (cutoff k) := sorry

theorem tsupport_cutoff_subset (k : ℕ) : tsupport (cutoff k) ⊆ disc := sorry

/-- Every `ζ ∈ 𝔻` has a neighbourhood on which `χ_k = 1` for all large `k`. -/
theorem eventually_cutoff_eq_one {ζ : ℂ} (hζ : ζ ∈ disc) :
    ∀ᶠ k in atTop, cutoff k =ᶠ[𝓝 ζ] fun _ ↦ 1 := sorry

/-- The derivatives of `smoothTransition` are bounded. -/
theorem exists_abs_deriv_smoothTransition_le :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ x : ℝ,
      |deriv Real.smoothTransition x| ≤ M₁ ∧ |deriv (deriv Real.smoothTransition) x| ≤ M₂ := sorry

/-- Derivative bounds of the profiles: `|c_k′| ≤ M₁ 2^k`, `|c_k″| ≤ M₂ 4^k`, and both vanish
outside the transition interval `[1 − 2^{1−k}, 1 − 2^{−k}]`. -/
theorem exists_deriv_cutProf_le :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ (k : ℕ) (t : ℝ),
      |deriv (cutProf k) t| ≤ M₁ * 2 ^ k ∧ |deriv (deriv (cutProf k)) t| ≤ M₂ * 4 ^ k ∧
        (t ∉ Icc (1 - 2 * (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ k) →
          deriv (cutProf k) t = 0 ∧ deriv (deriv (cutProf k)) t = 0) := sorry

/-! ## Flat functions -/

/-- `Ψ` is **flat** at `∂𝔻`: smooth on an open neighbourhood of the closed disc and
`|Ψ(ζ)| ≤ C (1 − |ζ|)²` on `𝔻`. -/
def IsFlat (Ψ : ℂ → ℝ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ closedBall (0 : ℂ) 1 ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) Ψ U ∧
    ∃ C : ℝ, ∀ ζ ∈ disc, |Ψ ζ| ≤ C * (1 - ‖ζ‖) ^ 2

/-- `(1 − |ζ|²)²` is flat. -/
theorem isFlat_one_sub_normSq_sq : IsFlat fun ζ ↦ (1 - ‖ζ‖ ^ 2) ^ 2 := sorry

/-- A flat function vanishes on the unit circle. -/
theorem IsFlat.eq_zero_of_norm_eq_one {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) {ω : ℂ} (hω : ‖ω‖ = 1) :
    Ψ ω = 0 := sorry

/-- The derivative of a flat function vanishes on the unit circle (radial direction by the
`O((1 − r)²)` bound, tangential direction because `Ψ = 0` on the circle). -/
theorem IsFlat.fderiv_eq_zero_of_norm_eq_one {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) {ω : ℂ}
    (hω : ‖ω‖ = 1) : fderiv ℝ Ψ ω = 0 := sorry

/-- The gradient of a flat function is `O(1 − |ζ|)` on `𝔻` (mean value inequality along radii). -/
theorem IsFlat.exists_norm_fderiv_le {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ disc, ‖fderiv ℝ Ψ ζ‖ ≤ C * (1 - ‖ζ‖) := sorry

/-- The Laplacian of a flat function is bounded on the closed disc. -/
theorem IsFlat.exists_abs_laplacian_le {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) :
    ∃ C : ℝ, ∀ ζ ∈ closedBall (0 : ℂ) 1, |Δ Ψ ζ| ≤ C := sorry

/-- `χ_k Ψ` is a test function on `𝔻`. -/
theorem IsFlat.isTestFunction_cutoff_mul {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) (k : ℕ) :
    IsTestFunction disc fun ζ ↦ cutoff k ζ * Ψ ζ := sorry

/-- `Δ(χ_k Ψ)` is bounded on `𝔻` uniformly in `k`. -/
theorem IsFlat.exists_abs_laplacian_cutoff_mul_le {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) :
    ∃ B : ℝ, ∀ (k : ℕ), ∀ ζ ∈ disc, |Δ (fun w ↦ cutoff k w * Ψ w) ζ| ≤ B := sorry

/-! ## Measures on the disc -/

/-- The condition `∫_𝔻 (1 − |ζ|²)² dμ < ∞` gives local finiteness on `𝔻`. -/
theorem measure_lt_top_of_lintegral {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞ := sorry

/-- Local finiteness on `𝔻` makes `μ|𝔻` `σ`-finite. -/
theorem sigmaFinite_restrict_disc {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) : SigmaFinite (μ.restrict disc) := sorry

/-- Flat functions are `μ`-integrable on `𝔻` when `∫_𝔻 (1 − |ζ|²)² dμ < ∞`. -/
theorem IsFlat.integrable {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    Integrable Ψ (μ.restrict disc) := sorry

/-! ## The extended Green identity -/

/-- For a test function `Φ` on `𝔻`, `∫ v ΔΦ = ∫_𝔻 v ΔΦ` and `∫ Φ dμ = ∫_𝔻 Φ dμ`. -/
theorem integral_eq_setIntegral_of_isTestFunction {Φ : ℂ → ℝ} (hΦ : IsTestFunction disc Φ)
    (v : ℂ → ℝ) (μ : Measure ℂ) :
    ∫ ζ, v ζ * Δ Φ ζ = ∫ ζ in disc, v ζ * Δ Φ ζ ∧ ∫ ζ, Φ ζ ∂μ = ∫ ζ in disc, Φ ζ ∂μ := sorry

/-- **Blaschke-type condition.** If `v ∈ L¹(𝔻)` and `Δv = μ` (`μ` locally finite on `𝔻`), then
`∫_𝔻 (1 − |ζ|²)² dμ < ∞` (Fatou with `χ_k (1 − |ζ|²)²`). -/
theorem lintegral_one_sub_normSq_sq_lt_top {v : ℂ → ℝ} {μ : Measure ℂ}
    (hv : IntegrableOn v disc) (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hΔ : IsWeakLaplacian disc v μ) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞ := sorry

/-- Left side of the extended Green identity: `∫_𝔻 v Δ(χ_k Ψ) → ∫_𝔻 v ΔΨ`. -/
theorem tendsto_setIntegral_mul_laplacian_cutoff_mul {v : ℂ → ℝ} (hv : IntegrableOn v disc)
    {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) :
    Tendsto (fun k ↦ ∫ ζ in disc, v ζ * Δ (fun w ↦ cutoff k w * Ψ w) ζ) atTop
      (𝓝 (∫ ζ in disc, v ζ * Δ Ψ ζ)) := sorry

/-- Right side of the extended Green identity: `∫_𝔻 χ_k Ψ dμ → ∫_𝔻 Ψ dμ`. -/
theorem tendsto_setIntegral_cutoff_mul {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) {Ψ : ℂ → ℝ}
    (hΨ : IsFlat Ψ) :
    Tendsto (fun k ↦ ∫ ζ in disc, cutoff k ζ * Ψ ζ ∂μ) atTop (𝓝 (∫ ζ in disc, Ψ ζ ∂μ)) := sorry

/-- **Extended Green identity.** If `v ∈ L¹(𝔻)`, `Δv = μ` weakly (`μ` locally finite on `𝔻`),
and `Ψ` is flat, then `Ψ ∈ L¹(μ|𝔻)` and `∫_𝔻 Ψ dμ = ∫_𝔻 v ΔΨ`. -/
theorem integral_eq_integral_mul_laplacian_of_isFlat {v : ℂ → ℝ} {μ : Measure ℂ}
    (hv : IntegrableOn v disc) (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hΔ : IsWeakLaplacian disc v μ) {Ψ : ℂ → ℝ} (hΨ : IsFlat Ψ) :
    Integrable Ψ (μ.restrict disc) ∧ ∫ ζ in disc, Ψ ζ ∂μ = ∫ ζ in disc, v ζ * Δ Ψ ζ := sorry

end Disc

end BrOC
```

```lean
-- BrunaOrtegaCerda/Disc/RegKernel.lean
namespace BrOC

namespace Disc

/-! ## Laplacians of the pieces -/

/-- `Δ_ζ S_s(|ζ − z|²) = −4π k_s(ζ − z)` (`S_s = OC.sFun (s²/4) s²`). -/
theorem laplacian_sFun_normSq_sub {s : ℝ} (hs : 0 < s) (z ζ : ℂ) :
    Δ (fun w ↦ OC.sFun (s ^ 2 / 4) (s ^ 2) (‖w - z‖ ^ 2)) ζ =
      -(4 * Real.pi) * OC.bumpKernel s (ζ - z) := sorry

/-- `ζ ↦ log |1 − z̄ ζ|²` is harmonic where `z̄ ζ ≠ 1`. -/
theorem laplacian_log_normSq_one_sub_eq_zero {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    Δ (fun w ↦ Real.log (‖1 - conj z * w‖ ^ 2)) ζ = 0 := sorry

/-- **`Δ_ζ[(1 − |ζ|²) Re((1 + z̄ ζ)/(1 − z̄ ζ))] = −4 P(z, ζ)`** (where `z̄ ζ ≠ 1`). -/
theorem laplacian_one_sub_normSq_mul_re {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    Δ (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2) * ((1 + conj z * w) / (1 - conj z * w)).re : ℝ)) ζ =
      -4 * harmonicBergmanKernel z ζ := sorry

/-! ## The regularized kernel -/

/-- `K(z, ·)` with the logarithmic singularity at `z` smoothed at scale `s`:
`(4π)⁻¹ {−S_s(|ζ − z|²) − log |1 − z̄ ζ|² + (1 − |ζ|²) Re((1 + z̄ ζ)/(1 − z̄ ζ))}`, where
`S_s = OC.sFun (s²/4) s²` equals `−log` on `[s², ∞)`. -/
def regKernel (s : ℝ) (z ζ : ℂ) : ℝ :=
  (4 * Real.pi)⁻¹ *
    (-OC.sFun (s ^ 2 / 4) (s ^ 2) (‖ζ - z‖ ^ 2) - Real.log (‖1 - conj z * ζ‖ ^ 2) +
      (1 - ‖ζ‖ ^ 2) * ((1 + conj z * ζ) / (1 - conj z * ζ)).re)

theorem contDiffOn_regKernel {s : ℝ} (hs : 0 < s) (z : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (regKernel s z) {ζ | 1 - conj z * ζ ≠ 0} := sorry

/-- `Δ_ζ regKernel s z ζ = k_s(ζ − z) − π⁻¹ P(z, ζ)`. -/
theorem laplacian_regKernel {s : ℝ} (hs : 0 < s) {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    Δ (regKernel s z) ζ = OC.bumpKernel s (ζ - z) - Real.pi⁻¹ * harmonicBergmanKernel z ζ := sorry

/-- Off `ζ = z`, `regKernel s z = K(z, ·) − (4π)⁻¹ W_s(· − z)`. -/
theorem regKernel_eq_sub_wFun {s : ℝ} {z ζ : ℂ} (hζz : ζ ≠ z) (h : 1 - conj z * ζ ≠ 0) :
    regKernel s z ζ = discKernel z ζ - (4 * Real.pi)⁻¹ * OC.wFun (s ^ 2 / 4) (s ^ 2) (ζ - z) := sorry

/-- `regKernel s z ζ = K(z, ζ)` for `|ζ − z| ≥ s`. -/
theorem regKernel_eq_discKernel {s : ℝ} (hs : 0 < s) {z ζ : ℂ} (hsz : s ≤ ‖ζ - z‖)
    (h : 1 - conj z * ζ ≠ 0) : regKernel s z ζ = discKernel z ζ := sorry

/-- Near the pole: `|regKernel s z ζ − K(z, ζ)| ≤ (4π)⁻¹ (2 |log |ζ − z|| + C₀)` for
`0 < s ≤ 1`, `ζ ≠ z` in `𝔻`. -/
theorem exists_abs_regKernel_sub_le :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ z ∈ disc, ∀ ζ ∈ disc, ζ ≠ z →
      |regKernel s z ζ - discKernel z ζ| ≤ (4 * Real.pi)⁻¹ * (2 * |Real.log ‖ζ - z‖| + C₀) := sorry

/-- `regKernel s z` is flat for `0 < s ≤ (1 − |z|)/2`. -/
theorem isFlat_regKernel {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ disc)
    (hsz : s ≤ (1 - ‖z‖) / 2) : IsFlat (regKernel s z) := sorry

/-- The Green identity for `regKernel`:
`∫_𝔻 regKernel s z dμ = ∫_𝔻 v k_s(· − z) − ℙ v(z)`. -/
theorem integral_regKernel_eq {v : ℂ → ℝ} {μ : Measure ℂ} (hv : IntegrableOn v disc)
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) (hΔ : IsWeakLaplacian disc v μ)
    {z : ℂ} (hz : z ∈ disc) {s : ℝ} (hs : 0 < s) (hsz : s ≤ (1 - ‖z‖) / 2) :
    ∫ ζ in disc, regKernel s z ζ ∂μ =
      (∫ ζ in disc, v ζ * OC.bumpKernel s (ζ - z)) - harmonicProj v z := sorry

/-! ## Almost every point is good -/

/-- For a.e. `z ∈ 𝔻`, `z` is not an atom of `μ` (Tonelli on the diagonal). -/
theorem ae_measure_singleton_eq_zero {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∀ᵐ z ∂(volume.restrict disc), μ {z} = 0 := sorry

/-- For a.e. `z ∈ 𝔻`, `log |· − z|` is `μ`-integrable near `z` (Tonelli and the uniform `L¹`
bound `OC.integrableOn_log_norm_sub_uniform`). -/
theorem ae_integrableOn_log_norm_sub {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∀ᵐ z ∂(volume.restrict disc),
      ∃ r : ℝ, 0 < r ∧ IntegrableOn (fun ζ ↦ Real.log ‖ζ - z‖) (ball z r) μ := sorry

/-- At a good point `z`, `K(z, ·) ∈ L¹(μ|𝔻)` and `∫_𝔻 regKernel s z dμ → 𝕂[μ](z)` as `s → 0⁺`. -/
theorem tendsto_integral_regKernel {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) {z : ℂ} (hz : z ∈ disc)
    (h1 : μ {z} = 0) {r : ℝ} (hr : 0 < r)
    (hlog : IntegrableOn (fun ζ ↦ Real.log ‖ζ - z‖) (ball z r) μ) :
    Integrable (discKernel z) (μ.restrict disc) ∧
      Tendsto (fun s ↦ ∫ ζ in disc, regKernel s z ζ ∂μ) (𝓝[>] 0) (𝓝 (discSolution μ z)) := sorry

/-- If `∫_𝔻 (1 − |ζ|²)² dμ < ∞`, the integral defining `𝕂[μ](z)` converges absolutely for a.e.
`z ∈ 𝔻`. -/
theorem ae_integrable_discKernel {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    ∀ᵐ z ∂(volume.restrict disc), Integrable (discKernel z) (μ.restrict disc) := sorry

end Disc

end BrOC
```

```lean
-- BrunaOrtegaCerda/Disc/Decomposition.lean
namespace BrOC

/-- **The decomposition `v = ℙ[v] + 𝕂[Δv]`** (p. 582). Let `v ∈ L¹(𝔻)` with `Δv = μ ≥ 0` in the
sense of distributions, `μ` finite on compact subsets of `𝔻` (i.e. `v` is subharmonic).  Then
`∫_𝔻 (1 − |ζ|²)² dμ < ∞`, the integral defining `𝕂[μ](z)` converges absolutely for a.e. `z ∈ 𝔻`,
and `v = ℙ[v] + 𝕂[μ]` a.e. on `𝔻`. -/
theorem disc_decomposition {v : ℂ → ℝ} {μ : Measure ℂ} (hv : IntegrableOn v disc)
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) (hΔ : IsWeakLaplacian disc v μ) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞ ∧
      (∀ᵐ z ∂(volume.restrict disc), Integrable (discKernel z) (μ.restrict disc)) ∧
        ∀ᵐ z ∂(volume.restrict disc), v z = harmonicProj v z + discSolution μ z := sorry

namespace Disc

/-- **`ℙ` reproduces harmonic functions in `L¹(𝔻)`** (the case `μ = 0`). -/
theorem harmonicProj_ae_eq_self {h : ℂ → ℝ} (hh : IntegrableOn h disc)
    (hΔ : IsWeakLaplacian disc h 0) :
    ∀ᵐ z ∂(volume.restrict disc), harmonicProj h z = h z := sorry

/-- A function that is `C²` on a neighbourhood of the closed disc with `Δv ≥ 0` on `𝔻` satisfies
`Δv = (Δv) dA` on `𝔻` weakly (integration by parts, `OC.integral_mul_laplacian_of_contDiffOn`). -/
theorem isWeakLaplacian_withDensity_of_contDiffOn {v : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hcl : closedBall (0 : ℂ) 1 ⊆ U) (hv : ContDiffOn ℝ 2 v U) (hpos : ∀ ζ ∈ disc, 0 ≤ Δ v ζ) :
    IsWeakLaplacian disc v
      ((volume.restrict disc).withDensity fun ζ ↦ ENNReal.ofReal (Δ v ζ)) := sorry

/-- **The decomposition for smooth `v`** (p. 582, "for smooth `v`"; `Δv` of any sign): if `v` is
`C²` on a neighbourhood of the closed disc, then `v = ℙ[v] + ∫_𝔻 K(·, ζ) Δv(ζ) dA(ζ)` a.e. on `𝔻`
(apply `disc_decomposition` to `v + M|z|²` and `M|z|²`). -/
theorem disc_decomposition_smooth {v : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hcl : closedBall (0 : ℂ) 1 ⊆ U) (hv : ContDiffOn ℝ 2 v U) :
    ∀ᵐ z ∂(volume.restrict disc),
      v z = harmonicProj v z + ∫ ζ in disc, discKernel z ζ * Δ v ζ := sorry

/-- `𝕂[μ]` is strongly measurable when `μ` is locally finite on `𝔻`. -/
theorem stronglyMeasurable_discSolution {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    StronglyMeasurable (discSolution μ) := sorry

/-- **Local `L¹` bound for `𝕂[μ]`**: for `r < 1`,
`∫_{|z| ≤ r} ∫_𝔻 |K(z, ζ)| dμ(ζ) dA(z) ≤ C_r ∫_𝔻 (1 − |ζ|²)² dμ` (Tonelli and
`exists_integral_abs_discKernel_le`). -/
theorem exists_lintegral_discKernel_le {r : ℝ} (hr : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ, (∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) →
      ∫⁻ z in closedBall (0 : ℂ) r, ∫⁻ ζ in disc, ‖discKernel z ζ‖ₑ ∂μ ≤
        ENNReal.ofReal C * ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ := sorry

/-- **`Δ 𝕂[μ] = μ`** on `𝔻` whenever `∫_𝔻 (1 − |ζ|²)² dμ < ∞` (Fubini and
`integral_discKernel_mul_laplacian`). -/
theorem isWeakLaplacian_discSolution {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    IsWeakLaplacian disc (discSolution μ) μ := sorry

/-- If the integral defining `𝕂[μ](z)` converges absolutely for a.e. `z ∈ 𝔻` (`μ` locally finite
on `𝔻`), then `∫_𝔻 (1 − |ζ|²)² dμ < ∞` (by `discKernel_le_neg` at one good `z` with
`|z| ≤ 1/4`). -/
theorem lintegral_lt_top_of_ae_integrable {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hint : ∀ᵐ z ∂(volume.restrict disc), Integrable (discKernel z) (μ.restrict disc)) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞ := sorry

/-- **`Δu = μ` has a solution in `L^p(𝔻)`, `1 < p < ∞`, iff `𝕂[μ] ∈ L^p(𝔻)`** (p. 582), where
"`𝕂[μ] ∈ L^p`" means that the integral defining `𝕂[μ](z)` converges absolutely for a.e. `z` and
the resulting function is in `L^p`. -/
theorem solution_memLp_iff {p : ℝ} (hp : 1 < p) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    (∃ u : ℂ → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict disc) ∧ IsWeakLaplacian disc u μ) ↔
      (∀ᵐ z ∂(volume.restrict disc), Integrable (discKernel z) (μ.restrict disc)) ∧
        MemLp (discSolution μ) (ENNReal.ofReal p) (volume.restrict disc) := sorry

/-- **`𝕂[μ]` is orthogonal to the harmonic functions in `L²(𝔻)`** (when `Δu = μ` has an `L²`
solution): `𝕂[μ] = u − ℙu`, `ℙ` is symmetric and `ℙh = h`. -/
theorem integral_discSolution_mul_eq_zero {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict disc)) (hΔ : IsWeakLaplacian disc u μ) {h : ℂ → ℝ}
    (hh : MemLp h 2 (volume.restrict disc)) (hhΔ : IsWeakLaplacian disc h 0) :
    ∫ z in disc, discSolution μ z * h z = 0 := sorry

/-- **`𝕂[μ]` is the solution of `Δu = μ` with minimal `L²(𝔻)` norm** (p. 582). -/
theorem discSolution_minimal {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict disc)) (hΔ : IsWeakLaplacian disc u μ) :
    MemLp (discSolution μ) 2 (volume.restrict disc) ∧ IsWeakLaplacian disc (discSolution μ) μ ∧
      ∫ z in disc, discSolution μ z ^ 2 ≤ ∫ z in disc, u z ^ 2 := sorry

end Disc

end BrOC
```

---

## 7. NOTEBOOK candidates

Journal pages, TeX line numbers of `literature/brunadef2.tex`. All formulas checked against the PDF
renders of pp. 582–583 (PDF pp. 13–14). The source-difference audit (`fixed/SOURCE_DIFFERENCES.md`)
lists E-01, E-11, E-12 (M13), E-23 for these pages; the entries below confirm and complement it.

- **N12-1 (E, = SOURCE_DIFFERENCES E-01). Constant of (4).** p. 582, l. 667. Printed
  `K = (1/2π){…}`; correct `(1/4π){…}` for the standard `Δ` (`Defs.discKernel`). Checks (this
  module, sympy + scipy, scratch scripts):
  (a) with `(1/4π)`, `K = (2π)⁻¹ log ρ + (4π)⁻¹(1 − |ζ|²) Re((1 + ζ̄z)/(1 − ζ̄z))` and `Δ_z K = 0` off `ζ`,
  so `Δ_z K(·, ζ) = δ_ζ` exactly (the `log ρ` term has `Δ = 2π δ`); with `1/2π` one gets `2δ_ζ`;
  (b) `Δ_ζ K(z, ζ) = −π⁻¹ P(z, ζ)` off `z` (sympy, random points, residual `< 10⁻¹⁵`);
  (c) `Δ_z G = K_{1/4π}` for the `G` of Lemma 4.3;
  (d) numerical decomposition `v = ℙv + 𝕂[Δv]` for `v = |z|⁴ + x³` at `z = 0, 0.5, 0.3+0.4i,
  −0.7+0.1i` (error `≤ 10⁻⁶`); fails by a factor 2 on `𝕂` with `1/2π`.
- **N12-2 (T). Estimate (5), p. 582, l. 676–679.** Correct as printed (exponents `(1 − |ζ|²)²/|1 − ζ̄z|²`
  and `1 + log |(1 − ζ̄z)/(ζ − z)|`); constant `4/π` suffices (`OC.abs_kDisc_le`, numerically
  `|K|/RHS ≤ 0.098`). No change.
- **N12-3 (G). "A regularization argument shows …" (p. 582, l. 681–683).** The decomposition for
  subharmonic `v ∈ L¹(𝔻)` is only referred to [And, p. 147], [Pas]. Proof supplied (§§3–5: flat test
  functions with radial cutoffs `χ_k` of width `2^{−k}`, the regularized kernel and Lebesgue points).
  Also implicit in the paper and made explicit here: `∫_𝔻 (1 − |ζ|²)² dμ < ∞` (needed for `𝕂[μ]` to
  make sense) follows from `v ∈ L¹`, and the integral defining `𝕂[μ](z)` converges absolutely only
  for a.e. `z` (e.g. it diverges at every atom `z` of `μ`, where `K(z, ·)` has a logarithmic
  singularity carrying positive mass).
- **N12-4 (S/D). Route of the decomposition.** Instead of an orthogonal-decomposition/[And]
  argument, the Green identity `∫ Ψ dμ = ∫ v ΔΨ` is extended to flat `Ψ` and applied to
  `Ψ = K(z, ·)` regularized at `z` (using `Δ_ζ K(z, ζ) = −π⁻¹P(z, ζ)` and the second-order vanishing of
  `K(z, ·)` on `∂𝔻`). `ℙh = h` for harmonic `h ∈ L¹` and the minimality of `𝕂[μ]` are then
  consequences. The decomposition holds a.e. (D: values of `L¹` functions are classes).
- **N12-5 (G, clarification). `𝕂[μ]` is not an `L¹` function in general.** Under
  `∫(1 − |ζ|²)² dμ < ∞`, `𝕂[μ] ∈ L¹_loc(𝔻)` only (as the paper itself says on p. 587):
  `∫_𝔻 |K(z, ζ)| dA(z) ≍ (1 − |ζ|²)² log(e/(1 − |ζ|²))` (numerically, the ratio to `(1 − |ζ|²)²`
  grows like `(2π)⁻¹ log(1/(1 − |ζ|²))`: 0.21, 0.36, 0.67, 1.03, 1.39 at `|ζ| = 0.5, 0.9, 0.99, 0.999,
  0.9999`). In `v = ℙ[v] + 𝕂[μ]` for `v ∈ L¹` neither term need be in `L¹(𝔻)` (this is why the
  `p = 1` case needs `ℙ₀, 𝕂₀`). The formalized decomposition is pointwise a.e.
- **N12-6 (D). "`Δu = μ` has a solution in `L^p(𝔻)` iff `𝕂[μ] ∈ L^p(𝔻)`" (p. 582, l. 698–700).**
  Formalized as: (∃ `u ∈ L^p`, `Δu = μ`) ⟺ (the integral `∫ K(z, ζ) dμ(ζ)` converges absolutely for
  a.e. `z` and `𝕂[μ] ∈ L^p`), for `μ` locally finite on `𝔻`. The convergence clause is necessary in
  Lean (a divergent Bochner integral is `0`) and is the natural reading; it is equivalent to
  `∫(1 − |ζ|²)² dμ < ∞` (`lintegral_lt_top_of_ae_integrable`, via `K(z, ζ) ≤ −(1 − |ζ|²)²/(64π)` for
  `|z| ≤ 1/4 ≤ 3/4 ≤ |ζ|`).
- **N12-7 (S). Lemma 4.1 (p. 582, l. 688–696).** "Easy consequence of Schur's lemma ([Rudin, Prop.
  1.4.10])": supplied as the weighted Schur test with `h(ζ) = (1 − |ζ|)^{−1/(2pq)}` and the
  Forelli–Rudin bound `∫_𝔻 (1 − |ζ|)^{−s}|1 − zζ̄|⁻² dA(ζ) ≤ 2π/(s(1 − s)) (1 − |z|)^{−s}`
  (`0 < s < 1`, used with `s = 1/(2p)` and `s = 1/(2q)`). The unweighted Schur test fails
  (`∫_𝔻 |1 − zζ̄|⁻² dA(ζ) = π|z|⁻² log(1/(1 − |z|²))` is unbounded).
- **N12-8 (G, minor). "The lemma implies that `ℙ` is bounded in `L^p`".** Needs
  `|P(z, ζ)| ≤ 6|1 − zζ̄|⁻²` on `𝔻 × 𝔻` (`|1 − zζ̄| ≤ 2`). Supplied.
- **N12-9 (D). Measures.** "Positive measure on `𝔻`" is used only through local finiteness on `𝔻`
  (`∀ K compact ⊆ 𝔻, μ K < ∞`); this hypothesis is necessary (`v = 0`, `μ = ∞·δ₀` satisfies the
  weak equation in Lean's Bochner convention). `μ(𝔻ᶜ)` is never used.
- **N12-10 (S). `μ*_λ` in §4 (p. 582, l. 646).** The paper's `μ*_λ(z) = μ(B(z, λ(1 − |z|)))` is
  `Defs.localMaximal disc λ μ z` in dimension 2 (`r^{n−2} = 1`, the supremum over `r ≤ λδ` is
  attained at `r = λδ`): `BrOC.Disc.localMaximal_disc_eq` (M13). No change.
- **N12-11 (not formalized). The `p = 1` remark (p. 583, l. 742–763)**: `ℙ₀`, `𝕂₀` (minimal solution in
  `L²(𝔻, (1 − |ζ|²) dA)`) with cited kernel estimates; listed in README §4. Remark: with the stated
  estimates, `∫_𝔻 |1 − ζ̄z|⁻³ dA(z) ≍ (1 − |ζ|²)⁻¹`, so `‖u₂‖₁ ≍ ∫ (1 − |ζ|²)² dμ`, consistent with the
  claim.
- **N12-12 (T).** p. 583, l. 762: "from which if follows" → "it follows" (= E-23).

---

## 8. Requests

- **Coordinator / M00 — `IsRadonOn` vs inline local finiteness (decision needed).** README §2.4 says
  "a positive measure on `Ω`" is `IsRadonOn Ω μ`, and the task brief asks to use `BrOC.IsRadonOn` in
  statements. The M12/M13 statements (including the comparator-listed `BrOC.disc_decomposition`) use
  instead the weaker hypothesis `hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞` (README §2.8,
  minimal hypotheses): the field `measure_compl` (`μ 𝔻ᶜ = 0`) is never used, while local finiteness
  is necessary (`v = 0`, `μ = ∞·δ₀` satisfies `IsWeakLaplacian disc 0 μ` in Lean's Bochner convention,
  but `∫(1 − |ζ|²)² dμ = ∞`). A caller with `h : IsRadonOn disc μ` passes `h.lt_top_of_isCompact`.
  If the coordinator prefers `IsRadonOn disc μ` for uniformity, replace `hμ` by `(hμ : IsRadonOn disc μ)`
  and use `hμ.lt_top_of_isCompact` in the proofs (no other change). `theorem4_2` and
  `l2_criterion_localMaximal` need no measure hypothesis at all.

- **M00** (`Basic.lean`): M13 uses local copies `BrOC.Disc.bdist_disc_eq` and
  `BrOC.Disc.localMaximal_disc_eq` (`Disc/Theorem42.lean`); if M00 provides `BrOC.bdist_disc`
  (planned), the implementer of M13 may prove the local copy by it. No change to `Defs.lean` needed.
- **M14, M15, M17**: use `disc_decomposition` (a.e.), `isWeakLaplacian_discSolution` (needs only
  `∫_𝔻 (1 − |ζ|²)² dμ < ∞`), `ae_integrable_discKernel`, `solution_memLp_iff`, `lemma4_1`,
  `harmonicProj_bounded`, `abs_discKernel_le`. M17 (§5.3) needs the decomposition "at `0` of
  `u ∘ φ_z`" (pointwise values): with our a.e. statements, M17 should derive its `Q[u]` formula
  directly with the extended Green identity `integral_eq_integral_mul_laplacian_of_isFlat`
  (flat functions such as `ζ ↦ |z|²(1 − |ζ|²)²/|1 − ζ̄z|²` qualify), or from `disc_decomposition`
  plus a change of variables.
- **M08**: `BrOC.Disc.schur_test_weighted` is general (any s-finite measure space) and can serve
  the weighted Schur test of Theorem 3.4 if convenient.
