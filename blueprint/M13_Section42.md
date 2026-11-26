# M13 — Theorem 4.2, Lemma 4.3 and the `L²` energy criterion (§4.1 end, §4.2)

**Paper.** Theorem 4.2 and its proof, journal p. 583 (PDF p. 14), TeX ll. 706–740; §4.2 (finite
energy, Lemma 4.3, `H ≃ …`, the `L²` criterion), p. 584 (PDF p. 15), TeX ll. 765–830.

**Lean files.** `BrunaOrtegaCerda/Disc/Theorem42.lean` (Theorem 4.2),
`BrunaOrtegaCerda/Disc/Biharmonic.lean` (`G`, `regGreen`, the pairing, Lemma 4.3, `Δ²G = δ`),
`BrunaOrtegaCerda/Disc/Energy.lean` (energy identity and `L²` criteria; split from `Biharmonic.lean`
for the 1500-line limit). Imports: `Decomposition + Basic (M00) ← Theorem42`,
`Decomposition ← Biharmonic`, `Biharmonic + Theorem42 ← Energy`.
Main statements: `BrOC.theorem4_2`, `BrOC.lemma4_3`. Internal lemmas in namespace `BrOC.Disc`.

**Depends on.**
- M00 (`Defs.lean`, `Basic.lean`): `disc`, `bdist`, `localMaximal`, `discKernel`, `discSolution`,
  `harmonicProj`, `IsWeakLaplacian`, `IsTestFunction`; `BrOC.bdist_disc` (`δ(z) = 1 − ‖z‖` on `𝔻`),
  `BrOC.measurable_localMaximal` (`μ*_λ` is measurable on `ℂ`, any `λ`, any `μ`).
- M00 (`Basic.lean`, imported by `Disc/Theorem42.lean`): `BrOC.localMaximal_mono`
  (`localMaximal_mono (Ω) (μ) (x) (h : λ ≤ λ')`, used with `Ω = disc`).
- M02 (`WeakLaplacian.lean`, via M12's `Disc/Decomposition.lean`): `BrOC.IsTestFunction.laplacian`.
- M01 (`Foundations/Calculus.lean`, via M12's `Disc/Calculus.lean`): `BrOC.laplacian_mul` (only as
  an alternative in 4.4).
(rv3 F1/F2, rv2 #10: the former local copies `Disc.bdist_disc_eq`, `Disc.localMaximal_mono`,
`Disc.lowerSemicontinuous_measure_ball`, `Disc.aemeasurable_localMaximal_disc` were deleted in favour of
these upstream lemmas.)
- M12 (`Disc/Calculus.lean`, `Disc/Kernel.lean`, `Disc/Projection.lean`, `Disc/Flat.lean`,
  `Disc/RegKernel.lean`, `Disc/Decomposition.lean`):
  `BrOC.lemma4_1`; `BrOC.disc_decomposition`; `BrOC.Disc.abs_discKernel_le`,
  `discKernel_eq_log_pseudoHyp`, `poissonPart`, `harmonicOnNhd_poissonPart`, `measurable_discKernel`,
  `integral_discKernel_mul_laplacian`, `isWeakLaplacian_discKernel`, `memLp_two_discKernel_left`,
  `harmonicProj_bounded`, `isWeakLaplacian_harmonicProj`, `IsFlat`,
  `integral_eq_integral_mul_laplacian_of_isFlat`, `lintegral_one_sub_normSq_sq_lt_top`,
  `measure_lt_top_of_lintegral`, `sigmaFinite_restrict_disc`, `IsFlat.integrable`,
  `laplacian_comp_normSq_mul`, `fderiv_log_normSq_apply`, `sq_div_two_le_and_le_sq`,
  `mul_abs_log_le`, `abs_discKernel_le_log`, `isWeakLaplacian_discSolution`,
  `stronglyMeasurable_discSolution`, `ae_integrable_discKernel`, `discSolution_minimal`,
  `disc_decomposition`, `harmonicProj_bounded`, `isWeakLaplacian_harmonicProj`.
- **Not** M09: Theorem 4.2 is proved directly in the disc (the `u₁` term by the Hölder–Fubini
  argument of §3.5 redone here).
- Vendored `OC`: `OC.norm_sq_le_lintegral_ball` (sub-mean value of `|g|²`, `Foundations/LocalEstimates.lean`),
  `OC.lintegral_ball_comp_norm_sub` (`Foundations/Polar.lean`), `OC.sFun`, `OC.wFun`, `OC.sFun_of_ge`,
  `OC.sFun_scale`, `OC.contDiff_sFun`, `OC.exists_abs_sFun_le`, `OC.exists_abs_wFun_bump_le`,
  `OC.lap_comp_normSq`, `OC.lap_comp_sub`, `OC.laplacian_eq_four_mul_lap`,
  `OC.integral_mul_laplacian_of_contDiffOn`, `OC.norm_one_sub_conj_mul_sq_sub`,
  `OC.one_sub_mul_le_norm_one_sub_conj_mul`, `OC.norm_one_sub_conj_mul_le`,
  `OC.norm_one_sub_conj_mul_pos`, `OC.one_sub_conj_mul_ne_zero_of_mem`, `OC.bump_pos`, `OC.bump_lt`.
- Mathlib: see each proof.

**Provides.** `BrOC.theorem4_2` (+ `BrOC.Disc.theorem4_2_abs`), `BrOC.lemma4_3`,
`BrOC.Disc.biharmonicGreen` (+ comparability, positivity, `Δ_z G = K`, `Δ²G = δ`),
`BrOC.Disc.integral_discKernel_mul_eq_integral_green`, `BrOC.Disc.energy_identity`,
`BrOC.Disc.energy_identity_lintegral`, `BrOC.Disc.l2_criterion`, `BrOC.Disc.l2_criterion_localMaximal`;
helpers on `μ*_λ` in the disc: `localMaximal_disc_eq`, `measure_lt_top_of_ae_localMaximal_lt_top`,
`lintegral_one_sub_sq_lt_top_of_localMaximal` (useful for M14, M15). (Measurability and monotonicity of
`μ*_λ` are M00's `BrOC.measurable_localMaximal` and M06's `BrOC.localMaximal_mono`.)

---

## 0. Overview

**Theorem 4.2** (p. 583): `1 < p < ∞`, `μ` positive Borel with `μ*_λ ∈ L^p(𝔻)` ⇒ `𝕂[μ] ∈ L^p(𝔻)`.
Formalized statement (`BrOC.theorem4_2`): for every `λ > 0` (not only `λ < 1`: `μ*_λ` is monotone in
`λ`, so the hypothesis for `λ` implies it for `min λ (1/2)`), the integral defining `𝕂[μ](z)`
converges absolutely for a.e. `z ∈ 𝔻`, `𝕂[μ] ∈ L^p(𝔻)`, and `Δ𝕂[μ] = μ` on `𝔻`. The absolute form
`theorem4_2_abs` says `∫_𝔻 (∫_𝔻 |K(z, ζ)| dμ(ζ))^p dA(z) < ∞`. No local-finiteness hypothesis is
needed: it follows from `μ*_λ < ∞` a.e. (`measure_lt_top_of_ae_localMaximal_lt_top`).

Proof (the paper's): by (5) split `|K| ≲ u₁ + u₂` with radius `ε(1 − |z|)`, `ε = λ/8`:
- `u₁(z) = ∫_{D(z, ε(1−|z|))} (1 + log(ε(1−|z|)/|ζ − z|)) dμ(ζ)`: Hölder in `ζ`, Tonelli, the polar
  integral `∫_{D(a,R)} (1 + log(R/|z − a|))^p ≤ 2π(1 + 2p)^p R²`, and the geometric inclusions
  (the "repeat the same argument" of §3.5, p. 580);
- `u₂(z) = ∫_𝔻 (1 − |ζ|²)²/|1 − ζ̄z|² dμ(ζ)`: sub-mean value property of `w ↦ |1 − w̄z|⁻²` on
  `D(ζ, ε(1 − |ζ|))`, Tonelli, `E_w ⊂ D(w, λ(1 − |w|))`, Lemma 4.1.

**Lemma 4.3** (p. 584): `H(ζ, η) = ∫_𝔻 K(z, ζ) K(z, η) dA(z) = G(ζ, η)` with
`G(ζ, η) = (16π)⁻¹ {|ζ − η|² log |(ζ − η)/(1 − ζ̄η)|² + (1 − |ζ|²)(1 − |η|²)}` — true with the
corrected `K` (`1/4π`); with the printed `1/2π`, `H = 4G` (NOTEBOOK N13-1).
Route (S): instead of "Green's theorem" for `Δ_z G Δ_z G`, we prove the more general pairing
`∫_𝔻 K(z, η) u(z) dA(z) = ∫_𝔻 G(η, ζ) dμ(ζ)` for every `u ∈ L²(𝔻)` with `Δu = μ`
(`integral_discKernel_mul_eq_integral_green`), from the extended Green identity of M12 applied to the
flat function `regGreen s · η` (`G(·, η)` with the `|x|² log |x|²` singularity smoothed at scale `s`),
and let `s → 0`. Lemma 4.3 is the case `u = K(·, ζ)`, `μ = δ_ζ`. The same pairing gives the
energy identity rigorously.

**§4.2 claims.**
- `∫ 𝕂[μ]² = ∬ H dμ dμ` (p. 584): `energy_identity`, under the hypothesis that `Δu = μ` has an `L²`
  solution (equivalently `∬ G < ∞`), and `energy_identity_lintegral`, the same identity in `[0, ∞]`
  under `∫(1 − |ζ|²)² dμ < ∞` only (the hypothesis that makes `𝕂[μ]` meaningful); the paper's formal
  Fubini is not absolutely convergent in general (NOTEBOOK N13-6).
- "`H ≃ (1 − |ζ|²)(1 − |η|²)²/|1 − ζ̄η|²`" is wrong (missing square; E-04); proved corrected:
  `(32π)⁻¹ A ≤ G ≤ (16π)⁻¹ A`, `A = (1 − |ζ|²)²(1 − |η|²)²/|1 − ζ̄η|²` (`biharmonicGreen_comparable`).
- The criterion "`∬ A dμ dμ < ∞` iff there is `u ∈ L²(𝔻)` with `Δu = μ`": `l2_criterion`.
- "Its equivalence with `μ*_λ ∈ L²(𝔻)` can be checked directly": `l2_criterion_localMaximal`
  (`0 < λ < 1`; one direction by Theorem 4.2 with `p = 2`, the other by a direct geometric bound).
- "`H` is the Green function for the bilaplacian": `Δ_z G(z, η) = K(z, η)` off the pole
  (`laplacian_biharmonicGreen`), `Δ_z² G(·, η) = δ_η` on `𝔻` (`integral_biharmonicGreen_mul_bilaplacian`),
  and `0 ≤ G(z, η) ≤ π⁻¹(1 − |z|)²` (vanishing at `∂𝔻` together with the gradient; `biharmonicGreen_le`).

Notation as in M12 §0. `δ(z) = 1 − |z|`, `D(z, r) = ball z r`, `ν = μ.restrict disc`.

---

## 1. `Disc/Theorem42.lean` — `μ*_λ` in the disc

### 1.1 `δ(z) = 1 − ‖z‖` on `𝔻` (no local lemma)

M00's `BrOC.bdist_disc (hz : z ∈ disc) : bdist disc z = 1 − ‖z‖` (`Basic.lean`). (The former local copy
`Disc.bdist_disc_eq` was deleted, rv3 F2.)

### 1.2 `localMaximal_disc_eq` (`λ > 0`, `z ∈ 𝔻`: `μ*_λ(z) = μ(D(z, λ(1 − ‖z‖)))`)

Unfold `localMaximal`; `finrank ℝ ℂ = 2` (`Complex.finrank_real_complex`), so the exponent is
`(2 : ℝ) − 2 = 0` and `ENNReal.rpow_zero`, `mul_one`. With `BrOC.bdist_disc` (1.1), the supremum is over
`r ∈ Ioc 0 (λ(1 − ‖z‖))` of `μ(ball z r)`: `≤` by `measure_mono (ball_subset_ball hr.2)`
(`iSup₂_le`), `≥` by taking `r = λ(1 − ‖z‖) > 0` (`le_iSup₂_of_le`).

### 1.3 Measurability and monotonicity of `μ*_λ` (no local lemmas)

- *Measurability*: M00's `BrOC.measurable_localMaximal disc λ μ : Measurable (localMaximal disc λ μ)`
  (on all of `ℂ`, any `λ`, any `μ`); in particular `(measurable_localMaximal disc λ μ).aemeasurable` for
  any measure, e.g. `volume.restrict disc`.
- *Measurability of `w ↦ μ(D(w, ε(1 − ‖w‖)))` on `𝔻`* (`ε > 0`; used in 3.2 and by M14): on `𝔻` this
  function **is** `localMaximal disc ε μ` (1.2, pointwise for every `w ∈ 𝔻`). So in a (set) integral over
  `𝔻` rewrite it first (`setLIntegral_congr_fun measurableSet_ball (fun w hw ↦ (localMaximal_disc_eq hε μ hw).symm)`,
  or inside an integrand restricted to `𝔻` by an indicator) and then use `measurable_localMaximal`; for an
  a.e.-measurability statement w.r.t. `ν.restrict disc` (any `ν`) use
  `(measurable_localMaximal disc ε μ).aemeasurable.congr` with
  `(ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun w hw ↦ localMaximal_disc_eq hε μ hw)`.
  (The former variable-radius lemma `Disc.lowerSemicontinuous_measure_ball` was deleted, rv3 F1; M00's
  `BrOC.lowerSemicontinuous_measure_ball` has a constant radius and is not needed here.)
- *Monotonicity*: M00's `BrOC.localMaximal_mono disc μ z (h : λ ≤ λ′) : μ*_λ(z) ≤ μ*_{λ′}(z)`
  (`Basic.lean`).

### 1.4 `measure_lt_top_of_ae_localMaximal_lt_top` (`λ > 0`)

Let `λ′ = min λ 1`, so `μ*_{λ′} ≤ μ*_λ` (`localMaximal_mono disc μ w (min_le_left λ 1)`, 1.3). `K ⊆ 𝔻` compact lies in `closedBall 0 R`, `R < 1`
(max of the norm on `K`). Put `η = λ′(1 − R)/4`. For `w₀ ∈ K`: `ball w₀ η ⊆ 𝔻` has positive volume,
and the set of `w ∈ 𝔻` with `μ*_λ(w) = ∞` is null, so there is `w ∈ ball w₀ η` with `μ*_λ(w) < ∞`
(`Measure.exists_mem_of_measure_ne_zero_of_ae` / argue by `ae_iff` and
`measure_ball_pos`). Then `1 − ‖w‖ > (1 − R)(1 − λ′/4) ≥ (3/4)(1 − R)`, so
`ball w₀ η ⊆ ball w (2η) ⊆ ball w (λ′(1 − ‖w‖))` and `μ(ball w₀ η) ≤ μ*_{λ′}(w) ≤ μ*_λ(w) < ∞`.
Cover `K` by finitely many such balls (`IsCompact.elim_finite_subcover` with the open cover
`w₀ ↦ ball w₀ η`) and use `measure_biUnion_finset_le`.

### 1.5 `lintegral_one_sub_sq_lt_top_of_localMaximal` (`1 ≤ p`, `λ > 0`)

1. `μ*_λ < ∞` a.e. on `𝔻` (`ae_lt_top'` with `(measurable_localMaximal disc λ μ).aemeasurable.pow_const p`,
   1.3; `∫⁻ (μ*_λ)^p < ∞` and `p > 0`), so `μ` is locally
   finite on `𝔻` (1.4) and `ν` is σ-finite (`sigmaFinite_restrict_disc`).
2. `∫⁻_𝔻 μ*_λ dA < ∞`: for `p = 1` directly; for `p > 1` Hölder (`ENNReal.lintegral_mul_le_Lp_mul_Lq`
   with the constant `1`, `volume disc = π`).
3. Let `λ′ = min λ (1/2)`, `κ = λ′/(1 + λ′)`. For `ζ ∈ 𝔻`: `D(ζ, κδ(ζ)) ⊆ {z ∈ 𝔻 : |ζ − z| < λ′δ(z)}`
   (if `|z − ζ| < κδ(ζ)` then `δ(z) > (1 − κ)δ(ζ)` and `λ′δ(z) > λ′(1 − κ)δ(ζ) = κδ(ζ) > |z − ζ|`).
   Tonelli (`lintegral_lintegral_swap`, indicator of the open set `{(z, ζ) | ‖ζ − z‖ < λ′(1 − ‖z‖)}`):
   `∫⁻_𝔻 μ(D(z, λ′δ(z))) dA(z) = ∫⁻ ζ, volume {z ∈ 𝔻 | ‖ζ − z‖ < λ′δ(z)} dν(ζ) ≥ ∫⁻ πκ² δ(ζ)² dν`
   (note `D(z, λ′δ(z)) ⊆ 𝔻`, so `μ` and `ν` agree on it; `Complex.volume_ball`).
4. `(1 − ‖ζ‖²)² ≤ 4δ(ζ)²`, hence `∫⁻_𝔻 ofReal((1 − ‖ζ‖²)²) dμ ≤ 4/(πκ²) ∫⁻_𝔻 μ*_{λ′} < ∞` (1.2, 1.3).

---

## 2. `Disc/Theorem42.lean` — geometry, sub-mean value, splitting

### 2.1 `norm_sub_lt_of_norm_sub_lt` (`0 ≤ ε < 1`, `|w − ζ| < ε(1 − |ζ|)` ⇒ `|w − ζ| < ε/(1 − ε)·(1 − |w|)`)

`1 − ‖ζ‖ ≤ 1 − ‖w‖ + ‖w − ζ‖` (`norm_sub_norm_le`), so `(1 − ε)‖w − ζ‖ < ε(1 − ‖w‖)`; divide by
`1 − ε > 0` (`lt_div_iff₀`). (`ε(1 − ‖ζ‖) > 0` is forced by the hypothesis.)
This is the paper's `E_w ⊂ D(w, λ(1 − |w|))` once `ε/(1 − ε) ≤ λ`.

### 2.2 `ball_subset_ball_of_norm_sub_lt` (`|ζ − z| < ε(1 − |z|)` ⇒ `D(z, εδ(z)) ⊆ D(ζ, 2ε/(1 − ε)·δ(ζ))`)

For `ξ ∈ D(z, εδ(z))`: `‖ξ − ζ‖ < 2εδ(z)`, and `δ(z) ≤ δ(ζ) + ‖ζ − z‖ < δ(ζ) + εδ(z)` gives
`δ(z) < δ(ζ)/(1 − ε)`.

### 2.3 `inv_normSq_le_setLIntegral` (sub-mean value of `|1 − w̄ z|⁻²`)

`g(w) = (1 − conj z * w)⁻¹` is holomorphic on `ball ζ R ⊆ 𝔻` (`1 − conj z w ≠ 0` by
`OC.one_sub_conj_mul_ne_zero_of_mem`; `DifferentiableOn.inv`). `OC.norm_sq_le_lintegral_ball hR` gives
`ofReal(πR²‖g ζ‖²) ≤ ∫⁻_{ball ζ R} ofReal(‖g w‖²)`. Rewrite `‖g w‖² = ‖1 − conj w * z‖⁻²`:
`‖1 − conj z w‖ = ‖conj(1 − conj z w)‖ = ‖1 − z conj w‖ = ‖1 − conj w z‖` (`Complex.norm_conj`, `map_sub`,
`map_mul`, `Complex.conj_conj`, `mul_comm`), `norm_inv`, `inv_pow`.

### 2.4 `enorm_discKernel_le_split` (`0 < ε ≤ 1/2`)

`C := max (16/π (1 + log(3/ε))) (4/π (1 + log(1 + 2/ε)))`. Fix `z, ζ ∈ 𝔻`, `D = ‖1 − conj ζ z‖`.
Identity `1 − conj ζ z = (1 − ‖z‖²) + (conj z − conj ζ) z` gives `D ≤ 2δ(z) + ‖ζ − z‖`.
`‖K‖ₑ = ofReal |K|` (`Real.eNorm_eq_ofReal_abs`); by M12 (5), `|K| ≤ 4/π ((1 − ‖ζ‖²)/D)²(1 + log(D/‖ζ − z‖))`
and `(1 − ‖ζ‖²)/D ≤ 2`.
- `ζ = z`: `|K(z, z)| = (4π)⁻¹(1 + ‖z‖²) ≤ 1/(2π) ≤ C`, and the indicator term at `ζ = z` is
  `ofReal(1 + log(·/0)) = 1`.
- `0 < ‖ζ − z‖ < εδ(z)`: `D ≤ (2 + ε)δ(z) ≤ 3δ(z)`, so
  `log(D/‖ζ − z‖) ≤ log(3/ε) + log(εδ(z)/‖ζ − z‖)` (`Real.log_le_log`, `Real.log_mul`), both terms `≥ 0`,
  and `1 + a + b ≤ (1 + a)(1 + b)`: `|K| ≤ 16/π (1 + log(3/ε))(1 + log(εδ(z)/‖ζ − z‖))`.
- `‖ζ − z‖ ≥ εδ(z)`: `D ≤ (2/ε + 1)‖ζ − z‖`, `log(D/‖ζ − z‖) ≤ log(1 + 2/ε)`, so
  `|K| ≤ 4/π (1 + log(1 + 2/ε)) (1 − ‖ζ‖²)²/D²` (`div_pow`).
In each case keep one summand (`le_add_right`/`le_add_left`, `ENNReal.ofReal_mul`).

### 2.5 `setLIntegral_one_add_log_rpow_le` (`p > 0`, any `R`) and `rpow_setLIntegral_le`

`rpow_setLIntegral_le` (Hölder, `p ≥ 1`): for `p = 1` equality (`μ B ^ 0 = 1`); for `p > 1` let `q` be
the conjugate exponent (`Real.HolderConjugate.conjExponent`), apply `ENNReal.lintegral_mul_le_Lp_mul_Lq`
on `μ.restrict B` with `f = 1`, `g`: `∫_B g ≤ μ(B)^{1/q} (∫_B g^p)^{1/p}`; raise to `p`
(`ENNReal.rpow_le_rpow`, `ENNReal.mul_rpow_of_nonneg`, `← ENNReal.rpow_mul`, `p/q = p − 1`).

`setLIntegral_one_add_log_rpow_le` (no hypothesis on `R`, rv3 F7):

*Case `R ≤ 0`*: `ball a R = ∅` (`Metric.ball_eq_empty`), the left side is `0` (`Measure.restrict_empty`,
`lintegral_zero_measure`), `zero_le`.

*Case `R > 0`*: `OC.lintegral_ball_comp_norm_sub a R` with `F s = ofReal(1 + log(R/s))^p` (measurable):
`= ofReal(2π) ∫⁻_{s∈(0,R)} ofReal s · F s`. For `0 < s < R`: `log(R/s) ≤ 2p (R/s)^{1/(2p)}`
(`Real.log_le_rpow_div` with exponent `1/(2p)`) and `1 ≤ (R/s)^{1/(2p)}`, so
`F s ≤ ofReal((1 + 2p)^p (R/s)^{1/2})` (`ENNReal.ofReal_rpow_of_nonneg`, `Real.mul_rpow`,
`← Real.rpow_mul`). Then `∫_0^R s (R/s)^{1/2} ds = R^{1/2} ∫_0^R s^{1/2} ds = (2/3) R²`
(`integral_rpow`, `ofReal_integral_eq_lintegral_ofReal` on `Ioo 0 R`), and `2π (1 + 2p)^p (2/3) R² ≤
2π(1 + 2p)^p R²`.

---

## 3. `Disc/Theorem42.lean` — the two terms and Theorem 4.2

Throughout `0 < λ ≤ 1/2`, `ε = λ/8 ≤ 1/16`, `ε′ = ε/(1 − ε)`, `ε₂ = 2ε/(1 − ε)`. Numerics:
`ε′ ≤ (16/15)ε ≤ λ`, `ε₂ ≤ (16/15)(λ/4) = 4λ/15`, `ε₂/(1 − ε₂) ≤ λ`, `2ε₂/(1 − ε₂) ≤ (8λ/15)/(13/15) =
8λ/13 ≤ λ`. Local finiteness of `μ` on `𝔻` is a hypothesis of the two lemmas (it makes `ν` σ-finite
for Tonelli).

### 3.1 `lintegral_u2_le` (`1 < p`)

`C := (4/(πε²))^p · C₁`, `C₁` from `BrOC.lemma4_1 hp`. Let `u₂(z) = ∫⁻_𝔻 ofReal((1 − ‖ζ‖²)²/‖1 − conj ζ z‖²) dμ`.
1. *Pointwise* (helper `ofReal_div_le_setLIntegral`; `z, ζ ∈ 𝔻`, `R = εδ(ζ)`, `ball ζ R ⊆ 𝔻`): by 2.3
   and `(1 − ‖ζ‖²)² ≤ 4δ(ζ)² = 4R²/ε²`:
   `ofReal((1 − ‖ζ‖²)²/‖1 − conj ζ z‖²) ≤ ofReal(4/(πε²)) ∫⁻ w, 1[‖w − ζ‖ < εδ(ζ)] ofReal(‖1 − conj w z‖⁻²) dA`.
2. *Tonelli* (`lintegral_lintegral_swap`; the set `{(ζ, w) | ‖w − ζ‖ < ε(1 − ‖ζ‖)}` is open):
   `u₂(z) ≤ ofReal(4/(πε²)) ∫⁻_{w∈𝔻} ofReal(‖1 − z conj w‖⁻²) m(w) dA(w)`,
   `m(w) = ν {ζ | ‖w − ζ‖ < ε(1 − ‖ζ‖)}` (the paper's `μ(E_w)`; `w` ranges in `𝔻` because the balls are
   inside `𝔻`; `‖1 − conj w z‖ = ‖1 − z conj w‖`). `m` is measurable
   (`measurable_measure_prodMk_left`).
3. `m(w) ≤ μ*_λ(w)` for `w ∈ 𝔻` (helper `measure_Ew_le_localMaximal`, with `0 < ε < 1`,
   `ε/(1 − ε) ≤ λ`, which forces `λ > 0`): by 2.1, `E_w ⊆ D(w, ε′δ(w)) ⊆ D(w, λδ(w))`, and 1.2.
4. `BrOC.lemma4_1` with `F = m`, monotonicity of `t ↦ t^p`, `ENNReal.mul_rpow_of_nonneg`,
   `lintegral_const_mul'`: `∫⁻_𝔻 u₂^p ≤ ofReal(4/(πε²))^p ofReal C₁ ∫⁻_𝔻 (μ*_λ)^p`.

### 3.2 `lintegral_u1_le` (`1 ≤ p`)

`R(z) = εδ(z)`, `g_z(ζ) = ofReal(1 + log(R(z)/‖ζ − z‖))`, `u₁(z) = ∫⁻_{D(z,R(z))} g_z dμ`,
`N(z) = μ(D(z, R(z)))`, `R′(ζ) = ε′δ(ζ)`, `ρ₂(ζ) = ε₂δ(ζ)`, `N₂(ζ) = μ(D(ζ, ρ₂(ζ)))`
(`N`, `N₂` are `localMaximal disc ε μ`, `localMaximal disc ε₂ μ` on `𝔻` by 1.2, hence measurable after
rewriting as in 1.3; do this rewrite — `setLIntegral_congr_fun measurableSet_ball` in `z`, resp. in `ζ` —
before each Tonelli step, so that the integrands are built from `measurable_localMaximal`).
`C := 2(1 + 2p)^p ε′²/ε₂²`.
1. *Hölder* (`z ∈ 𝔻`): `u₁(z)^p ≤ N(z)^{p−1} ∫⁻_{D(z,R(z))} g_z^p dμ` (`rpow_setLIntegral_le`).
2. *Tonelli*: `∫⁻_𝔻 N(z)^{p−1} ∫⁻_{D(z,R(z))} g_z^p dμ dA = ∫⁻ ζ, ∫⁻_{z∈𝔻} 1[‖ζ − z‖ < R(z)] N(z)^{p−1} g_z(ζ)^p dA dν`
   (`D(z, R(z)) ⊆ 𝔻`).
3. *Inner integral* (helper `lintegral_inner_u1_le`; any `ζ` — `ζ ∈ 𝔻` was dropped, NOTEBOOK I-03 — `z` with `‖ζ − z‖ < R(z)`): `N(z) ≤ N₂(ζ)` (2.2);
   `R(z) ≤ R′(ζ)` (from `δ(z) < δ(ζ)/(1 − ε)`, as in 2.2), so `g_z(ζ) ≤ ofReal(1 + log(R′(ζ)/‖z − ζ‖))`
   (`Real.log_le_log`, `norm_sub_rev`); and `z ∈ D(ζ, R′(ζ))` (2.1 applied to the pair `(ζ, z)`).
   Hence by 2.5 the inner integral is `≤ N₂(ζ)^{p−1} ofReal(2π(1 + 2p)^p ε′² δ(ζ)²)`.
4. `δ(ζ)² = volume(D(ζ, ρ₂(ζ)))/(π ε₂²)` (`Complex.volume_ball`), and a second Tonelli (helper
   `lintegral_measure_ball_rpow_mul_volume_le`, steps 4–5; hypotheses `0 < ε₂ < 1`,
   `2ε₂/(1 − ε₂) ≤ λ`, local finiteness for σ-finiteness):
   `∫⁻ ζ, N₂(ζ)^{p−1} volume(D(ζ, ρ₂(ζ))) dν = ∫⁻_{w∈𝔻} ∫⁻ ζ, 1[‖w − ζ‖ < ρ₂(ζ)] N₂(ζ)^{p−1} dν dA(w)`.
5. For `‖w − ζ‖ < ρ₂(ζ)`: `D(ζ, ρ₂(ζ)) ⊆ D(w, 2ε₂/(1 − ε₂)·δ(w)) ⊆ D(w, λδ(w))` (2.2 with `ε := ε₂`),
   so `N₂(ζ) ≤ μ*_λ(w)`; and `ζ ∈ D(w, ε₂/(1 − ε₂)·δ(w)) ⊆ D(w, λδ(w))` (2.1). The inner integral is
   `≤ μ*_λ(w)^{p−1} μ(D(w, λδ(w))) = μ*_λ(w)^p` (1.2).
6. Collect: `∫⁻_𝔻 u₁^p ≤ ofReal(2(1 + 2p)^p ε′²/ε₂²) ∫⁻_𝔻 (μ*_λ)^p`.

### 3.3 `theorem4_2_abs`

`λ′ = min λ (1/2)`; `∫⁻ (μ*_{λ′})^p ≤ ∫⁻ (μ*_λ)^p < ∞` (`localMaximal_mono disc μ z (min_le_left _ _)`,
`lintegral_mono`, `ENNReal.rpow_le_rpow`). Local finiteness: `μ*_λ < ∞` a.e. on `𝔻` (`ae_lt_top'` with
`(measurable_localMaximal disc λ μ).aemeasurable`, `p > 0`), then 1.4. With `ε = λ′/8` and `C₀` from 2.4: for `z ∈ 𝔻`,
`∫⁻_𝔻 ‖K(z, ζ)‖ₑ dμ ≤ ofReal C₀ (u₁(z) + u₂(z))` (`lintegral_mono`, `lintegral_add_left`,
`lintegral_indicator` with `D(z, εδ(z)) ⊆ 𝔻` so `ν` and `μ` agree on it). Then
`(a + b)^p ≤ 2^{p−1}(a^p + b^p)` (`ENNReal.rpow_add_le_mul_rpow_add_rpow`) and 3.1, 3.2 (with `λ′`).

### 3.4 `BrOC.theorem4_2`

- Local finiteness as in 3.3 and `hfin := lintegral_one_sub_sq_lt_top_of_localMaximal hp.le hlam hμ`.
- *(i) a.e. absolute convergence*: `ae_integrable_discKernel hfin` (M12), or from 3.3:
  `(∫⁻ ‖K(z,·)‖ₑ dν)^p < ∞` a.e. (`ae_lt_top'`, measurability by `Measurable.lintegral_prod_right'`),
  hence `HasFiniteIntegral`, measurability from `measurable_discKernel`.
- *(ii) `MemLp`*: `stronglyMeasurable_discSolution` gives measurability;
  `‖𝕂μ(z)‖ₑ ≤ ∫⁻ ‖K(z, ·)‖ₑ dν` (`eNorm_integral_le_lintegral_eNorm`), so
  `∫⁻_𝔻 ‖𝕂μ‖ₑ^p < ∞` (3.3) and `eLpNorm < ∞` (`eLpNorm_eq_lintegral_rpow_eNorm_toReal`, `ofReal p ≠ 0, ∞`,
  `ENNReal.toReal_ofReal`, `ENNReal.rpow_lt_top_of_nonneg`).
- *(iii)*: `isWeakLaplacian_discSolution hfin`.

---

## 4. `Disc/Biharmonic.lean` — the biharmonic Green function

`G(z, η) = biharmonicGreen z η = (16π)⁻¹(‖z − η‖² log(‖z − η‖²/‖1 − conj η z‖²) + (1 − ‖z‖²)(1 − ‖η‖²))`.
For `z, η ∈ 𝔻` put `D = ‖1 − conj η z‖ = ‖1 − conj z η‖ > 0` and
`t = (1 − ‖z‖²)(1 − ‖η‖²)/D² ∈ (0, 1]`; by `OC.norm_one_sub_conj_mul_sq_sub`, `‖z − η‖² = (1 − t)D²`. So
`(†) G = (16π)⁻¹ D² f(t)`, `f(t) = (1 − t) log(1 − t) + t`, and `A := (1 − ‖z‖²)²(1 − ‖η‖²)²/D² = t² D²`.

### 4.1 `biharmonicGreen_comm`

`norm_sub_rev`; `‖1 − conj η z‖ = ‖1 − conj z η‖` (conjugate and commute, as in 2.3); `ring`.

### 4.2 `biharmonicGreen_comparable` (corrected `H ≃ …`)

From (†) and `t²/2 ≤ f(t) ≤ t²` on `[0, 1]` (`sq_div_two_le_and_le_sq`, M12 §3.2).
Hence `(32π)⁻¹ A ≤ G ≤ (16π)⁻¹ A`. (Numerically `G/A ∈ [0.49999·(16π)⁻¹, 0.99994·(16π)⁻¹]` on
2·10⁶ random pairs; SOURCE_DIFFERENCES E-04 reports the same range with mpmath.)

### 4.3 `biharmonicGreen_pos`, `biharmonicGreen_le`

- `A > 0` on `𝔻²`, so `G ≥ (32π)⁻¹ A > 0`.
- `A = (1 − ‖z‖²)² ((1 − ‖η‖²)/D)² ≤ 4(1 − ‖z‖²)² ≤ 16(1 − ‖z‖)²` (`D ≥ 1 − ‖η‖`,
  `1 − ‖η‖² ≤ 2(1 − ‖η‖)`), so `G ≤ (16π)⁻¹ · 16(1 − ‖z‖)²`.

### 4.4 `laplacian_biharmonicGreen` (`z ≠ η`, `1 − conj η z ≠ 0`: `Δ_z G(z, η) = K(z, η)`)

Near `z`, `G(w, η) = (16π)⁻¹(‖w − η‖² L(w) + (1 − ‖w‖²)(1 − ‖η‖²))` with
`L(w) = log‖w − η‖² − log‖1 − conj η w‖²` (`Real.log_div`; `laplacian_congr_nhds`).
1. `L` is harmonic near `z` (`AnalyticAt.harmonicAt_log_norm` for `w − η` and `1 − conj η w`,
   `Real.log_pow`), so `ΔL(z) = 0`.
2. Translate (`OC.lap_comp_sub`) and apply `laplacian_comp_normSq_mul` (M12) with `c = id` at
   `x = z − η` for `x ↦ ‖x‖² L(x + η)`: `Δ(‖w − η‖² L)(z) = ‖x‖² · 0 + 4 L(z) + 4 DL(z)[z − η]`.
   (Or directly M01's `BrOC.laplacian_mul` with `f = ‖· − η‖²`, `∇f(z) = 2(z − η)`, and
   `inner_gradient_left`.)
3. `fderiv_log_normSq_apply` (M12): `D(log‖g‖²)(z)[h] = 2 Re(g′(z) h / g(z))`. So
   `DL(z)[z − η] = 2 + 2 Re(conj η (z − η)/(1 − conj η z))`.
4. `Δ[(1 − ‖w‖²)(1 − ‖η‖²)] = −4(1 − ‖η‖²)` (`OC.lap_const_mul_normSq`).
5. Hence `Δ_z G = (4π)⁻¹ [L(z) + 2 + 2 Re(ŵ) − (1 − ‖η‖²)]`, `ŵ = conj η (z − η)/(1 − conj η z)`.
   With `u = conj η z`: `ŵ = (u − ‖η‖²)/(1 − u)`, so `2 + 2 Re ŵ − (1 − ‖η‖²) = (1 − ‖η‖²) Re((1 + u)/(1 − u))`
   (`Complex.ext`/`field_simp`; `conj η · η = ‖η‖²`). By `discKernel_eq_log_pseudoHyp` (with `2 log ρ(η, z) = L(z)`),
   this is `K(z, η)`. (sympy: residual `< 10⁻¹⁶` at random points.)

### 4.5 `regGreen` and its properties

`regGreen s z η = (16π)⁻¹(‖z − η‖² (−S_s(‖z − η‖²)) − ‖z − η‖² log ‖1 − conj η z‖² + (1 − ‖z‖²)(1 − ‖η‖²))`,
`S_s = OC.sFun (s²/4) (s²)`. Let `Ω_η = {z | 1 − conj η z ≠ 0}` (open, `⊇ closedBall 0 1` for `η ∈ 𝔻`).
- `contDiffOn_regGreen`: as for `regKernel` (M12 §4.1).
- `regGreen_eq_of_le` (`s ≤ ‖z − η‖`): `OC.sFun_of_ge` gives `−S_s(t) = log t` for `t ≥ s²`, and
  `log‖z − η‖² − log D² = log(‖z − η‖²/D²)` (`Real.log_div`, both `≠ 0`).
- `regGreen_self`: `‖η − η‖ = 0` kills the singular terms on both sides (`simp`).
- `exists_abs_regGreen_sub_le`: for `z ≠ η` in `𝔻`, `regGreen − G = −(16π)⁻¹ ‖x‖² W_s(x)`, `x = z − η`,
  `W_s = OC.wFun (s²/4) (s²)` (definitional unfolding as in M12 §4.1); it is `0` if `‖x‖ ≥ s`
  (`OC.wFun_eq_zero`), and for `‖x‖ < s ≤ 1`, `|W_s(x)| ≤ |log ‖x‖²| + C₀` (`OC.exists_abs_wFun_bump_le`)
  with `‖x‖² |log ‖x‖²| ≤ e⁻¹` (`mul_abs_log_le`, M12 §3.2). `C := (16π)⁻¹(e⁻¹ + C₀)`.
- `isFlat_regGreen` (`0 < s ≤ (1 − ‖η‖)/2`): `U = Ω_η`; for `‖z‖ ≥ (1 + ‖η‖)/2`,
  `‖z − η‖ ≥ (1 − ‖η‖)/2 ≥ s`, so `regGreen = G ∈ [0, π⁻¹(1 − ‖z‖)²]` (4.3); for
  `‖z‖ < (1 + ‖η‖)/2`, `|regGreen| ≤ M` (compact) `≤ 4M(1 − ‖η‖)⁻²(1 − ‖z‖)²`.
- `laplacian_regGreen_eq` (`s < ‖z − η‖`): `regGreen = G` on the open neighbourhood
  `{w | s < ‖w − η‖} ∩ Ω_η` of `z`; `laplacian_congr_nhds` and 4.4.
- `exists_abs_laplacian_regGreen_sub_le` (`0 < ‖x‖ < s ≤ 1`, `x = z − η`, `z, η ∈ 𝔻`), via three
  helpers. Write `regGreen = (16π)⁻¹(Θ_s(w − η) + S_η(w))` and, near `z`, `G = (16π)⁻¹(T(w − η) + S_η(w))`
  with `Θ_s = regSq s` (`regSq s x = ‖x‖² (−S_s(‖x‖²))`), `T(x) = ‖x‖² log‖x‖²`,
  `S_η(w) = −‖w − η‖² log‖1 − conj η w‖² + (1 − ‖w‖²)(1 − ‖η‖²)`.
  * `laplacian_regGreen_sub_eq` (any `z ≠ η` in `𝔻`, any `s > 0`):
    `Δ regGreen(z) − K(z, η) = (16π)⁻¹(ΔΘ_s(x) − ΔT(x))` (linearity of `Δ` with `OC.lap_comp_sub` for
    the translated pieces, and 4.4: `Δ(T(· − η) + S_η)(z) = 16π K(z, η)`).
  * `laplacian_normSq_mul_log`: `ΔT(x) = 4 log‖x‖² + 8` (`OC.lap_comp_normSq` with `F(t) = t log t`,
    `x ≠ 0`, `Real.deriv_log`).
  * `exists_abs_laplacian_regSq_sub_le`: `ΔΘ_s(x) = 4(σ + 3tσ′ + t²σ″)(t)`, `t = ‖x‖²`,
    `σ = −S_s` (same lemma with `F(t) = tσ(t)`). By `OC.sFun_scale`
  (`a = 1/4`, `b = 1`, `ε = s`; it produces `sFun (s ^ 2 * (1/4)) (s ^ 2 * 1)`, while `regSq` uses
  `sFun (s ^ 2 / 4) (s ^ 2)`: rewrite with `congr 1 <;> ring`, rv3 F11), `σ(t) = log s² − S₁(t/s²)`, `tσ′(t) = −τ S₁′(τ)`, `t²σ″(t) = −τ² S₁″(τ)`,
  `τ = t/s² ∈ [0, 1)`, `S₁ = OC.sFun (1/4) 1` smooth (`OC.contDiff_sFun`), so these are bounded by
  `M = max_{[0,1]} (|S₁| + |S₁′| + |S₁″|)` (`IsCompact.exists_bound_of_continuousOn`). Hence
  `|ΔΘ_s − ΔT| ≤ 4(2|log s| + 5M) + 8|log‖x‖| + 8 ≤ C(1 + |log s| + |log‖x‖|)`, `C = 8 + 20M`. (The
  constant does not depend on `η`; the point `z = η` is excluded because there Lean's `K(η, η)` is not
  the continuous extension.)
- `tendsto_integral_mul_laplacian_regGreen` (`u ∈ L²(𝔻)`): for `s ≤ s₁ = min 1 ((1 − ‖η‖)/2)`, the
  difference `d_s = Δ_z regGreen s · η − K(·, η)` vanishes on `𝔻` off `closedBall η s` (previous
  items; the circle `‖z − η‖ = s` and the point `η` are null) and is bounded by
  `C(1 + |log s| + |log ‖z − η‖|)` on `ball η s ⊆ 𝔻`. Cauchy–Schwarz (`integral_mul_le_Lp_mul_Lq_of_nonneg`
  with `p = q = 2`): `|∫_𝔻 u d_s| ≤ C ‖u‖₂ (∫_{ball η s} (1 + |log s| + |log‖z − η‖|)²)^{1/2}` and
  `∫_{ball η s} (…)² ≤ 3(πs²(1 + log²s) + ∫_{ball η s} log²‖z − η‖) → 0` (`s² log² s → 0`; the last term by
  `OC.lintegral_ball_comp_norm_sub` or absolute continuity of the integral of the integrable
  `log²‖· − η‖` on `ball η 1`). Integrability of both integrands: `Δ regGreen` is continuous on
  `closedBall 0 1` (bounded), `K(·, η) ∈ L²` (`memLp_two_discKernel_left`).

### 4.6 `integral_discKernel_mul_eq_integral_green` (the pairing)

`u ∈ L²(𝔻) ⊆ L¹(𝔻)` (`MemLp.integrable`), `Δu = μ`, `hμ`, `η ∈ 𝔻`, `s₁` as above. For `0 < s ≤ s₁`,
M12's extended Green identity with `Ψ = regGreen s · η` (flat, 4.5):
`∫_𝔻 regGreen s ζ η dμ(ζ) = ∫_𝔻 u Δ(regGreen s · η)`.
- Right side `→ ∫_𝔻 u K(·, η)` (4.5).
- Left side `→ ∫_𝔻 G(ζ, η) dμ(ζ)`: pointwise for every `ζ ∈ 𝔻` (eventually `s < ‖ζ − η‖`, or
  `ζ = η` with `regGreen_self`), dominated by `G(·, η) + C 1_{ball η s₁}`; `G(·, η) ≤ π⁻¹(1 − ‖ζ‖)²`
  (4.3, with 4.1) is `ν`-integrable because `∫ (1 − ‖ζ‖²)² dμ < ∞` (`lintegral_one_sub_normSq_sq_lt_top`),
  and `μ(ball η s₁) < ∞` (closure compact in `𝔻`). This also gives the integrability claim.
- `tendsto_nhds_unique`; `mul_comm`; `biharmonicGreen_comm` to write `G(η, ζ)`.

### 4.7 `BrOC.lemma4_3`

4.6 with `μ = dirac ζ`, `u = K(·, ζ)`: `hμ` (dirac is finite), `memLp_two_discKernel_left hζ`,
`isWeakLaplacian_discKernel hζ`. `(dirac ζ).restrict disc = dirac ζ` (`MeasureTheory.restrict_dirac`,
which needs `[MeasurableSingletonClass ℂ]` and `[Decidable (ζ ∈ disc)]` (`Classical.dec`) and gives
`if ζ ∈ disc then dirac ζ else 0`; `if_pos hζ`), `integral_dirac`: `∫_𝔻 K(z, η) K(z, ζ) dA = G(η, ζ)`. Then `mul_comm` under the integral,
unfold `biharmonicGreen η ζ`, `norm_sub_rev`, `mul_comm` (`(1 − ‖η‖²)(1 − ‖ζ‖²)`).

### 4.8 `integral_biharmonicGreen_mul_bilaplacian` (`Δ²_z G(·, η) = δ_η`)

`Φ` a test function, `χ = ΔΦ`: a test function on `𝔻` by M02's `BrOC.IsTestFunction.laplacian hΦ`
(`C^∞` also by M01's `BrOC.contDiff_laplacian`; compact support `OC.hasCompactSupport_laplacian`,
`tsupport χ ⊆ tsupport Φ ⊆ 𝔻` by `OC.tsupport_laplacian_subset`; rv3 F9), so `ContDiff ℝ 2 χ` and
`ContDiff ℝ 2 (Δχ)` (apply it twice) as needed by `OC.integral_mul_laplacian_of_contDiffOn`. For `0 < s ≤ s₁`:
`∫ regGreen s z η Δχ(z) = ∫ Δ_z regGreen s z η χ(z)` (`OC.integral_mul_laplacian_of_contDiffOn` on `Ω_η`).
Let `s → 0`: the left side tends to `∫ G(z, η) Δ²Φ(z)` (`|regGreen − G| ≤ C 1_{ball η s}` on `𝔻`,
`Δ²Φ` bounded, integrals over `𝔻` because `Δ²Φ = 0` off `𝔻`), the right side to `∫ K(z, η) ΔΦ(z)`
(4.5 with `u = ΔΦ`, bounded hence in `L²(𝔻)`), which is `Φ(η)` by `integral_discKernel_mul_laplacian`.

---

## 5. `Disc/Energy.lean` — energy and the `L²` criterion

### 5.1 `exists_eLpNorm_discKernel_le` (uniform in `ζ ∈ 𝔻`)

By `abs_discKernel_le_log` (M12 (★)), `|K(z, ζ)| ≤ 16/π (1 + log 2 + |log ‖z − ζ‖|)` on `𝔻 × 𝔻`; the `L²(𝔻)` norm of the
right side is bounded by its `L²(ball ζ 2)` norm, which does not depend on `ζ` (translation:
`lintegral_add_right_eq_self` / `OC.lintegral_ball_comp_norm_sub`) and is finite (`(log s)² ≤ 4/s`).

### 5.2 `energy_restrict_closedBall` (`r < 1`, `μ_r = μ.restrict (closedBall 0 r)`)

`μ_r` is finite (`hμ`; if `r < 0`, `μ_r = 0`) and carried by `closedBall 0 r ⊆ 𝔻`, so
`∫(1 − ‖ζ‖²)² dμ_r < ∞` and `𝕂μ_r` solves `Δ = μ_r` (`isWeakLaplacian_discSolution`).
1. `𝕂μ_r ∈ L²` (helper `memLp_discSolution_restrict_closedBall`): Cauchy–Schwarz in `ζ`
   (`|∫ K dμ_r|² ≤ μ_r(𝔻) ∫ |K|² dμ_r`, valid also for the Bochner value `0` of a non-integrable
   function), Tonelli, 5.1:
   `∫_𝔻 |𝕂μ_r|² ≤ μ_r(𝔻)² C²`. Measurability: `stronglyMeasurable_discSolution`.
2. `∫_𝔻 𝕂μ_r² = ∫_𝔻 𝕂μ_r(z) ∫ K(z, η) dμ_r(η) dA = ∫_η (∫_𝔻 K(z, η) 𝕂μ_r(z) dA) dμ_r`
   (`integral_integral_swap`; `∫∫ |K(z, η)||𝕂μ_r(z)| ≤ C μ_r(𝔻) ‖𝕂μ_r‖₂` by Cauchy–Schwarz and 5.1)
   `= ∫_η ∫_ζ G(η, ζ) dμ_r dμ_r` (4.6 with `u = 𝕂μ_r`, for `η ∈ closedBall 0 r ⊆ 𝔻`). Note
   `(μ_r).restrict disc = μ_r`. Rewrite with `biharmonicGreen_comm` / Fubini order as in the statement.

### 5.3 `memLp_discSolution_of_energy` (`∬ G < ∞`; no local-finiteness hypothesis, rv3 F8)

0. *Local finiteness* (first step of both `lintegral_one_sub_sq_lt_top_of_energy` and
   `memLp_discSolution_of_energy`): on `𝔻²`, `A(ζ, η) ≤ 32π G(ζ, η)` (`biharmonicGreen_comparable`, first
   half; `A` with `‖1 − conj ζ η‖`, exactly the integrand of `measure_lt_top_of_energy`), so
   `∬ ofReal A ≤ ofReal(32π) ∬ ofReal G < ∞` (`setLIntegral_mono'` twice with `measurableSet_ball`,
   `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `lintegral_const_mul'`), and
   `measure_lt_top_of_energy` (stated before these lemmas in `Energy.lean`) gives
   `hμ : ∀ K, IsCompact K → K ⊆ disc → μ K < ∞`.
1. *`hfin`* (helper `lintegral_one_sub_sq_lt_top_of_energy`): if `ν = 0` everything is `0`. Otherwise some `closedBall 0 r₀`, `r₀ < 1`, has
   `0 < μ(closedBall 0 r₀) < ∞` (`𝔻 = ⋃ₙ closedBall 0 (1 − 1/(n+2))`, `measure_iUnion_null_iff`). For
   `η ∈ closedBall 0 r₀`, `ζ ∈ 𝔻`: `G(ζ, η) ≥ (32π)⁻¹ A ≥ (128π)⁻¹ (1 − r₀²)² (1 − ‖ζ‖²)²` (`D ≤ 2`), so
   `∞ > ∬ ofReal G ≥ c μ(closedBall 0 r₀) ∫ ofReal((1 − ‖ζ‖²)²) dμ`, whence `hfin`.
2. `r_n = 1 − 1/(n + 2)`, `μ_n = μ.restrict (closedBall 0 r_n)`. For a.e. `z ∈ 𝔻`
   (helper `ae_tendsto_discSolution_restrict`)
   (`ae_integrable_discKernel hfin`), `𝕂μ_n(z) → 𝕂μ(z)` (dominated convergence in `ζ`:
   `K(z, ·) 1_{closedBall 0 r_n} → K(z, ·)` on `𝔻`, `integral_indicator`).
3. Fatou (`lintegral_liminf_le'`): `∫⁻_𝔻 ‖𝕂μ‖ₑ² ≤ liminf ∫⁻_𝔻 ‖𝕂μ_n‖ₑ² = liminf ofReal(∬_{B_n²} G) ≤ ∬ ofReal G < ∞`
   (5.2; `ofReal_integral_eq_lintegral_ofReal` twice, `G ≥ 0`, `lintegral_mono_set`). So
   `𝕂μ ∈ L²(𝔻)` and `∫ 𝕂μ² ≤ ∬ G` (`integral_eq_lintegral_of_nonneg_ae`, `ENNReal.toReal_mono`).
4. `IsWeakLaplacian` by `isWeakLaplacian_discSolution hfin`.

### 5.4 `energy_identity` (`hμ`, an `L²` solution `u` exists)

1. `discSolution_minimal` gives `𝕂μ ∈ L²`; `disc_decomposition` gives `hfin` and `u = ℙu + 𝕂μ` a.e.;
   `ℙu ∈ L²` (`harmonicProj_bounded`, `p = 2`) and `Δ(ℙu) = 0` (`isWeakLaplacian_harmonicProj`).
2. *Pairing* (helper `setIntegral_green_le`, for `r < 1`; if `r < 0` both sides are trivial):
   for `0 ≤ r < 1`, `B = closedBall 0 r`, and `η ∈ B`:
   `∫_𝔻 G(η, ζ) dμ(ζ) = ∫_𝔻 K(z, η) u(z) dA` (4.6) `= ∫_𝔻 K(z, η) 𝕂μ(z) dA`, because
   `∫_𝔻 K(z, η) ℙu(z) dA = ∫ G(η, ·) d0 = 0` (4.6 with `u := ℙu`, `μ := 0`) and `integral_add`.
   Integrate over `η ∈ B` w.r.t. `μ` (the Bochner comparison below needs
   `η ↦ ∫_𝔻 G(η, ζ) dμ(ζ)` to be `μ|B`-integrable: it is measurable and bounded by
   `π⁻¹ ∫_𝔻 (1 − ‖ζ‖)² dμ(ζ) ≤ π⁻¹ ∫_𝔻 (1 − ‖ζ‖²)² dμ < ∞` (`biharmonicGreen_comm`, `biharmonicGreen_le`,
   `hfin`), and `μ(B) < ∞`; rv3 F10) and swap (Fubini on `(volume.restrict disc).prod (μ.restrict B)`,
   integrable by 5.1 and Cauchy–Schwarz): `∫_{η∈B} ∫_𝔻 G(η, ζ) dμ dμ = ∫_𝔻 𝕂μ · 𝕂μ_B`
   (`𝕂μ_B(z) = ∫_B K(z, η) dμ(η)`) `≤ ‖𝕂μ‖₂ ‖𝕂μ_B‖₂ = ‖𝕂μ‖₂ (∬_{B²} G)^{1/2}` (Cauchy–Schwarz, 5.2).
   As `G ≥ 0`, `X_B := ∬_{B²} G ≤ ∫_{η∈B}∫_𝔻 G`, hence `X_B ≤ ‖𝕂μ‖₂ X_B^{1/2}`, i.e. `X_B ≤ ∫_𝔻 𝕂μ²`.
3. Monotone convergence over `B = closedBall 0 r_n`: `∬_{𝔻²} ofReal G = ⨆ₙ ∬_{B_n²} ofReal G ≤ ofReal(∫ 𝕂μ²) < ∞`
   (`lintegral_iSup` on the indicators `1_{B_n}(ζ) 1_{B_n}(η)`, monotone, union `𝔻`).
4. With 5.3 (step 3) `∫ 𝕂μ² ≤ ∬ G`; together equality (convert the real double integral with
   `integral_eq_lintegral_of_nonneg_ae` twice).

### 5.4a `energy_identity_lintegral` (`hfin : ∫_𝔻 (1 − |ζ|²)² dμ < ∞`; rv3 F13)

`hμ := measure_lt_top_of_lintegral hfin` (M12). Write `L = ∫⁻_𝔻 ‖𝕂μ‖ₑ²`, `R = ∬_{𝔻²} ofReal G dμ dμ`.
1. *If `L < ∞`*: `𝕂μ` is strongly measurable (`stronglyMeasurable_discSolution hμ`), so
   `MemLp (discSolution μ) 2 (volume.restrict disc)` (`eLpNorm_eq_lintegral_rpow_enorm_toReal`, `2 ≠ 0, ∞`,
   `ENNReal.rpow_natCast`; `L < ∞`), and `IsWeakLaplacian disc (discSolution μ) μ`
   (`isWeakLaplacian_discSolution hfin`). `energy_identity hμ ⟨_, this, _⟩` gives `R < ∞` and
   `∫_𝔻 𝕂μ² = ∫_𝔻 ∫_𝔻 G dμ dμ` (Bochner). Convert both sides: `L = ofReal (∫_𝔻 𝕂μ²)`
   (`‖x‖ₑ ^ 2 = ofReal (x ^ 2)`: `Real.enorm_eq_ofReal_abs`, `ENNReal.ofReal_pow`, `sq_abs`; then
   `ofReal_integral_eq_lintegral_ofReal` with the integrable nonnegative `𝕂μ²`, `MemLp.integrable_sq`), and
   `R = ofReal (∫_𝔻 ∫_𝔻 G dμ dμ)`: `G ≥ 0` on `𝔻²` (`biharmonicGreen_pos`); since `R < ∞`, for `μ`-a.e.
   `ζ ∈ 𝔻` the inner lintegral is finite (`ae_lt_top'`, measurability from the continuity of `G` on `𝔻²` /
   `Measurable.lintegral_prod_right'`), and there `∫_𝔻 G(ζ, ·) dμ = (∫⁻_𝔻 ofReal G(ζ, ·) dμ).toReal`
   (`integral_eq_lintegral_of_nonneg_ae`); then the same for the outer integral, and
   `ENNReal.ofReal_toReal` (finite). Hence `L = R`.
2. *If `R < ∞`*: `memLp_discSolution_of_energy hR` gives `𝕂μ ∈ L²(𝔻)`, hence `L < ∞`
   (`MemLp.eLpNorm_lt_top`, same conversion), and step 1 applies.
3. Otherwise `L = R = ∞`.
`hfin` is needed: for `μ = ∞ · δ₀`, `K(z, ·) ∉ L¹(μ)` for every `z`, so `𝕂μ = 0` (Bochner) and `L = 0`,
while `R = ∞ · ∞ · G(0, 0) = ∞` (`G(0, 0) = (16π)⁻¹`).

### 5.5 `l2_criterion`

By 4.2, `(32π)⁻¹ A ≤ G ≤ (16π)⁻¹ A` on `𝔻²` (the statement's `‖1 − conj ζ η‖` is the `D` of 4.2 with
`z := ζ`), so `∬ ofReal A < ∞ ⟺ ∬ ofReal G < ∞` (`lintegral_mono`, `lintegral_const_mul`).
(⇒) `energy_identity` (this direction uses `hμ`). (⇐) `memLp_discSolution_of_energy` (take `u = 𝕂μ`;
no `hμ` needed).

### 5.6 `l2_criterion_localMaximal` (`0 < λ < 1`; no local-finiteness hypothesis)

(⇐) `μ*_λ ∈ L²` ⇒ `μ` locally finite on `𝔻` (1.4 via `ae_lt_top'`, `(measurable_localMaximal disc λ μ).aemeasurable`) and,
by `BrOC.theorem4_2` (`p = 2`, `ENNReal.ofReal 2 = 2`), `𝕂μ ∈ L²(𝔻)` solves `Δu = μ`; then 5.5 (⇒).
(⇒) Assume `∬ ofReal A < ∞`.
1. *Local finiteness* (helper `measure_lt_top_of_energy`): for compact `K ⊆ closedBall 0 r`, `r < 1`, `A ≥ (1 − r²)⁴/4` on `K²`
   (`D ≤ 2`), so `(1 − r²)⁴/4 · μ(K)² ≤ ∫⁻_K ∫⁻_K ofReal A ≤ ∬ ofReal A < ∞` (no Tonelli needed:
   `lintegral_const`, `setLIntegral_const`).
2. For `z ∈ 𝔻`, `B_z = D(z, λδ(z)) ⊆ 𝔻`, `μ*_λ(z)² = μ(B_z)² = ∫⁻∫⁻ 1_{B_z}(ζ) 1_{B_z}(η) dν dν`
   (1.2). Tonelli (`ν` σ-finite by step 1):
   `∫⁻_𝔻 μ*_λ² dA = ∫⁻ ζ, ∫⁻ η, volume S(ζ, η) dν dν`, `S(ζ, η) = {z ∈ 𝔻 | ζ ∈ B_z ∧ η ∈ B_z}`.
3. *Claim* (helper `volume_setOf_mem_ball_le`): `volume S(ζ, η) ≤ C_λ A(ζ, η)` for `ζ, η ∈ 𝔻`, with
   `C_λ = 36π λ²(1 + λ)²/(1 − λ)⁶`. If `S = ∅` trivial. Else take `z₀ ∈ S`: then
   `(1 − λ)δ(z₀) ≤ δ(ζ), δ(η) ≤ (1 + λ)δ(z₀)`, `‖ζ − η‖ < 2λδ(z₀)`, and from
   `1 − conj ζ η = (1 − ‖ζ‖²) + conj ζ(ζ − η)`: `D ≤ 2δ(ζ) + ‖ζ − η‖ ≤ 6δ(z₀)`. So
   `A ≥ δ(ζ)²δ(η)²/D² ≥ (1 − λ)⁴δ(z₀)²/36`. And `S ⊆ {z | ζ ∈ B_z} ⊆ D(ζ, λ/(1 − λ)·δ(ζ))` (2.1),
   so `volume S ≤ π(λ/(1 − λ))²(1 + λ)²δ(z₀)² ≤ C_λ A`.
4. Hence `∫⁻_𝔻 (μ*_λ)^{(2:ℝ)} ≤ ofReal C_λ ∬ ofReal A < ∞` (`ENNReal.rpow_two`/`ENNReal.rpow_natCast`).

---

## 6. Lean statements

(Verbatim from the scaffold; proofs elided as `sorry`.)

```lean
-- BrunaOrtegaCerda/Disc/Theorem42.lean
namespace BrOC

namespace Disc

/-! ## §1 `μ*_λ` in the disc -/

/-- In the plane, `μ*_λ(z) = μ(D(z, λ(1 − |z|)))` (§4, p. 582). -/
theorem localMaximal_disc_eq {lam : ℝ} (hlam : 0 < lam) (μ : Measure ℂ) {z : ℂ}
    (hz : z ∈ disc) : localMaximal disc lam μ z = μ (ball z (lam * (1 - ‖z‖))) := sorry

/-- If `μ*_λ < ∞` a.e. on `𝔻`, then `μ` is finite on compact subsets of `𝔻`. -/
theorem measure_lt_top_of_ae_localMaximal_lt_top {lam : ℝ} (hlam : 0 < lam) {μ : Measure ℂ}
    (h : ∀ᵐ z ∂(volume.restrict disc), localMaximal disc lam μ z < ∞) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞ := sorry

/-- `μ*_λ ∈ L^p(𝔻)` (`p ≥ 1`) implies `∫_𝔻 (1 − |ζ|²)² dμ < ∞`. -/
theorem lintegral_one_sub_sq_lt_top_of_localMaximal {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {μ : Measure ℂ} (hμ : ∫⁻ z in disc, localMaximal disc lam μ z ^ p < ∞) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞ := sorry

/-! ## §2 Geometry and the pointwise splitting of `K` -/

/-- If `|w − ζ| < ε (1 − |ζ|)`, `0 ≤ ε < 1`, then `|w − ζ| < ε/(1 − ε) · (1 − |w|)`
(this is `E_w ⊂ D(w, λ(1 − |w|))`, p. 583). -/
theorem norm_sub_lt_of_norm_sub_lt {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {w ζ : ℂ}
    (h : ‖w - ζ‖ < ε * (1 - ‖ζ‖)) : ‖w - ζ‖ < ε / (1 - ε) * (1 - ‖w‖) := sorry

/-- If `|ζ − z| < ε (1 − |z|)`, `0 ≤ ε < 1`, then
`D(z, ε(1 − |z|)) ⊂ D(ζ, 2ε/(1 − ε) · (1 − |ζ|))`. -/
theorem ball_subset_ball_of_norm_sub_lt {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {z ζ : ℂ}
    (h : ‖ζ - z‖ < ε * (1 - ‖z‖)) :
    ball z (ε * (1 - ‖z‖)) ⊆ ball ζ (2 * ε / (1 - ε) * (1 - ‖ζ‖)) := sorry

/-- **Sub-mean value property** of `w ↦ |1 − w̄ z|⁻² = |(1 − z̄ w)⁻¹|²` on a disc inside `𝔻`
(from `OC.norm_sq_le_lintegral_ball`). -/
theorem inv_normSq_le_setLIntegral {z ζ : ℂ} (hz : z ∈ disc) {R : ℝ} (hR : 0 < R)
    (hball : ball ζ R ⊆ disc) :
    ENNReal.ofReal (Real.pi * R ^ 2 * ‖1 - conj ζ * z‖⁻¹ ^ 2) ≤
      ∫⁻ w in ball ζ R, ENNReal.ofReal (‖1 - conj w * z‖⁻¹ ^ 2) := sorry

/-- **The splitting of (5)** (p. 583): for `0 < ε ≤ 1/2` there is `C` with
`|K(z, ζ)| ≤ C (1_{D(z, ε(1−|z|))}(ζ) (1 + log (ε(1−|z|)/|ζ − z|)) + (1 − |ζ|²)²/|1 − ζ̄ z|²)`
on `𝔻 × 𝔻`. -/
theorem enorm_discKernel_le_split {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ disc, ∀ ζ ∈ disc,
      ‖discKernel z ζ‖ₑ ≤ ENNReal.ofReal C *
        ((ball z (ε * (1 - ‖z‖))).indicator
            (fun ζ ↦ ENNReal.ofReal (1 + Real.log (ε * (1 - ‖z‖) / ‖ζ - z‖))) ζ +
          ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2)) := sorry

/-- `∫_{D(a, R)} (1 + log (R/|z − a|))^p dA(z) ≤ 2π (1 + 2p)^p R²` (polar coordinates; for
`R ≤ 0` the disc is empty). -/
theorem setLIntegral_one_add_log_rpow_le {p : ℝ} (hp : 0 < p) (a : ℂ) (R : ℝ) :
    ∫⁻ z in ball a R, ENNReal.ofReal (1 + Real.log (R / ‖z - a‖)) ^ p ≤
      ENNReal.ofReal (2 * Real.pi * (1 + 2 * p) ^ p * R ^ 2) := sorry

/-- **Hölder in `ζ`** (§3.5 of the paper): `(∫_B g dμ)^p ≤ μ(B)^{p−1} ∫_B g^p dμ`, `p ≥ 1`. -/
theorem rpow_setLIntegral_le {p : ℝ} (hp : 1 ≤ p) (μ : Measure ℂ) (B : Set ℂ) {g : ℂ → ℝ≥0∞}
    (hg : AEMeasurable g (μ.restrict B)) :
    (∫⁻ x in B, g x ∂μ) ^ p ≤ μ B ^ (p - 1) * ∫⁻ x in B, g x ^ p ∂μ := sorry

/-! ## §3 The two terms -/

/-- **`u₂`, pointwise step**: for `z, ζ ∈ 𝔻` and `0 < ε < 1`,
`(1 − |ζ|²)²/|1 − ζ̄ z|² ≤ 4/(π ε²) ∫_{D(ζ, ε(1 − |ζ|))} |1 − w̄ z|⁻² dA(w)`. -/
theorem ofReal_div_le_setLIntegral {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {z ζ : ℂ}
    (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ≤
      ENNReal.ofReal (4 / (Real.pi * ε ^ 2)) *
        ∫⁻ w in ball ζ (ε * (1 - ‖ζ‖)), ENNReal.ofReal (‖1 - conj w * z‖⁻¹ ^ 2) := sorry

/-- **`μ(E_w) ≤ μ*_λ(w)`** (p. 583): for `w ∈ 𝔻`, `0 < ε < 1`, `ε/(1 − ε) ≤ λ`,
`μ{ζ ∈ 𝔻 : |w − ζ| < ε(1 − |ζ|)} ≤ μ*_λ(w)`. -/
theorem measure_Ew_le_localMaximal {ε lam : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlam : ε / (1 - ε) ≤ lam) (μ : Measure ℂ) {w : ℂ} (hw : w ∈ disc) :
    μ.restrict disc {ζ | ‖w - ζ‖ < ε * (1 - ‖ζ‖)} ≤ localMaximal disc lam μ w := sorry

/-- **`u₁`, inner integral** (step 3 of `lintegral_u1_le`): for `ζ ∈ 𝔻`, `0 < ε ≤ 1/16`,
`∫_{z ∈ 𝔻, |ζ − z| < ε(1 − |z|)} μ(D(z, ε(1 − |z|)))^{p−1} (1 + log(ε(1 − |z|)/|ζ − z|))^p dA(z)
  ≤ μ(D(ζ, ε₂(1 − |ζ|)))^{p−1} · 2π(1 + 2p)^p ε′² (1 − |ζ|)²`,
with `ε′ = ε/(1 − ε)`, `ε₂ = 2ε/(1 − ε)`. -/
theorem lintegral_inner_u1_le {p ε : ℝ} (hp : 1 ≤ p) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (μ : Measure ℂ) (ζ : ℂ) :
    ∫⁻ z in disc, {z | ‖ζ - z‖ < ε * (1 - ‖z‖)}.indicator
        (fun z ↦ μ (ball z (ε * (1 - ‖z‖))) ^ (p - 1) *
          ENNReal.ofReal (1 + Real.log (ε * (1 - ‖z‖) / ‖ζ - z‖)) ^ p) z ≤
      μ (ball ζ (2 * ε / (1 - ε) * (1 - ‖ζ‖))) ^ (p - 1) *
        ENNReal.ofReal (2 * Real.pi * (1 + 2 * p) ^ p * (ε / (1 - ε)) ^ 2 * (1 - ‖ζ‖) ^ 2) := sorry

/-- **`u₁`, second Tonelli step** (steps 4–5 of `lintegral_u1_le`, "repeat the same argument",
p. 580): for `0 < ε₂ < 1` with `2ε₂/(1 − ε₂) ≤ λ`,
`∫_𝔻 μ(D(ζ, ε₂(1 − |ζ|)))^{p−1} |D(ζ, ε₂(1 − |ζ|))| dμ(ζ) ≤ ∫_𝔻 (μ*_λ)^p dA`. -/
theorem lintegral_measure_ball_rpow_mul_volume_le {p ε₂ lam : ℝ} (hp : 1 ≤ p) (hε0 : 0 < ε₂)
    (hε1 : ε₂ < 1) (hlam : 2 * ε₂ / (1 - ε₂) ≤ lam) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∫⁻ ζ in disc, μ (ball ζ (ε₂ * (1 - ‖ζ‖))) ^ (p - 1) * volume (ball ζ (ε₂ * (1 - ‖ζ‖))) ∂μ ≤
      ∫⁻ w in disc, localMaximal disc lam μ w ^ p := sorry

/-- **The term `u₂`** (p. 583): sub-mean value, `E_w ⊂ D(w, λ(1 − |w|))`, Lemma 4.1. -/
theorem lintegral_u2_le {p lam : ℝ} (hp : 1 < p) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ, (∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) →
      ∫⁻ z in disc,
          (∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂μ) ^ p ≤
        ENNReal.ofReal C * ∫⁻ z in disc, localMaximal disc lam μ z ^ p := sorry

/-- **The term `u₁`** (p. 583, "estimated as `Ψ` was in Section 3.5"): Hölder, Fubini and
`setLIntegral_one_add_log_rpow_le`, with `ε = λ/8`. -/
theorem lintegral_u1_le {p lam : ℝ} (hp : 1 ≤ p) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ, (∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) →
      ∫⁻ z in disc,
          (∫⁻ ζ in ball z (lam / 8 * (1 - ‖z‖)),
              ENNReal.ofReal (1 + Real.log (lam / 8 * (1 - ‖z‖) / ‖ζ - z‖)) ∂μ) ^ p ≤
        ENNReal.ofReal C * ∫⁻ z in disc, localMaximal disc lam μ z ^ p := sorry

/-- **Theorem 4.2, absolute form**: `∫_𝔻 |K(z, ζ)| dμ(ζ) ∈ L^p(𝔻)`. -/
theorem theorem4_2_abs {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam) {μ : Measure ℂ}
    (hμ : ∫⁻ z in disc, localMaximal disc lam μ z ^ p < ∞) :
    ∫⁻ z in disc, (∫⁻ ζ in disc, ‖discKernel z ζ‖ₑ ∂μ) ^ p < ∞ := sorry

end Disc

/-- **Theorem 4.2** (p. 583). Let `1 < p < ∞`, `λ > 0`, and `μ` a positive Borel measure with
`μ*_λ ∈ L^p(𝔻)`.  Then the integral defining `𝕂[μ](z)` converges absolutely for a.e. `z ∈ 𝔻`,
`𝕂[μ] ∈ L^p(𝔻)`, and `Δ 𝕂[μ] = μ` on `𝔻`. -/
theorem theorem4_2 {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam) {μ : Measure ℂ}
    (hμ : ∫⁻ z in disc, localMaximal disc lam μ z ^ p < ∞) :
    (∀ᵐ z ∂(volume.restrict disc), Integrable (discKernel z) (μ.restrict disc)) ∧
      MemLp (discSolution μ) (ENNReal.ofReal p) (volume.restrict disc) ∧
        IsWeakLaplacian disc (discSolution μ) μ := sorry

end BrOC
```

```lean
-- BrunaOrtegaCerda/Disc/Biharmonic.lean
namespace BrOC

namespace Disc

/-! ## §4 The biharmonic Green function -/

/-- The Green function of `Δ²` on `𝔻` ([Gara, p. 272]):
`G(z, η) = (16π)⁻¹ {|z − η|² log |(z − η)/(1 − η̄ z)|² + (1 − |z|²)(1 − |η|²)}`. -/
def biharmonicGreen (z η : ℂ) : ℝ :=
  (16 * Real.pi)⁻¹ *
    (‖z - η‖ ^ 2 * Real.log (‖z - η‖ ^ 2 / ‖1 - conj η * z‖ ^ 2) + (1 - ‖z‖ ^ 2) * (1 - ‖η‖ ^ 2))

theorem biharmonicGreen_comm (z η : ℂ) : biharmonicGreen z η = biharmonicGreen η z := sorry

/-- **The comparison `H ≃ …`** (p. 584, corrected): on `𝔻 × 𝔻`,
`(32π)⁻¹ A ≤ G(z, η) ≤ (16π)⁻¹ A` with `A = (1 − |z|²)²(1 − |η|²)²/|1 − z̄ η|²`. -/
theorem biharmonicGreen_comparable {z η : ℂ} (hz : z ∈ disc) (hη : η ∈ disc) :
    (32 * Real.pi)⁻¹ * ((1 - ‖z‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj z * η‖ ^ 2) ≤
        biharmonicGreen z η ∧
      biharmonicGreen z η ≤
        (16 * Real.pi)⁻¹ * ((1 - ‖z‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj z * η‖ ^ 2) := sorry

/-- `G > 0` on `𝔻 × 𝔻`. -/
theorem biharmonicGreen_pos {z η : ℂ} (hz : z ∈ disc) (hη : η ∈ disc) :
    0 < biharmonicGreen z η := sorry

/-- `G(·, η)` vanishes to second order on `∂𝔻`, uniformly in `η`: `G(z, η) ≤ π⁻¹ (1 − |z|)²`. -/
theorem biharmonicGreen_le {z η : ℂ} (hz : z ∈ disc) (hη : η ∈ disc) :
    biharmonicGreen z η ≤ Real.pi⁻¹ * (1 - ‖z‖) ^ 2 := sorry

/-- **`K = Δ_z G`** (proof of Lemma 4.3): `Δ_z G(z, η) = K(z, η)` for `z ≠ η`, `η̄ z ≠ 1`. -/
theorem laplacian_biharmonicGreen {z η : ℂ} (hzη : z ≠ η) (h : 1 - conj η * z ≠ 0) :
    Δ (fun w ↦ biharmonicGreen w η) z = discKernel z η := sorry

/-! ## §5 The regularized Green function -/

/-- `G(·, η)` with `|x|² log |x|²` replaced by `|x|² (−S_s(|x|²))` (`S_s = OC.sFun (s²/4) s²`),
which is smooth and agrees with it for `|x| ≥ s`. -/
def regGreen (s : ℝ) (z η : ℂ) : ℝ :=
  (16 * Real.pi)⁻¹ *
    (‖z - η‖ ^ 2 * (-OC.sFun (s ^ 2 / 4) (s ^ 2) (‖z - η‖ ^ 2)) -
        ‖z - η‖ ^ 2 * Real.log (‖1 - conj η * z‖ ^ 2) + (1 - ‖z‖ ^ 2) * (1 - ‖η‖ ^ 2))

theorem contDiffOn_regGreen {s : ℝ} (hs : 0 < s) (η : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ regGreen s z η) {z | 1 - conj η * z ≠ 0} := sorry

theorem regGreen_eq_of_le {s : ℝ} (hs : 0 < s) {z η : ℂ} (hsz : s ≤ ‖z - η‖)
    (h : 1 - conj η * z ≠ 0) : regGreen s z η = biharmonicGreen z η := sorry

theorem regGreen_self (s : ℝ) (η : ℂ) : regGreen s η η = biharmonicGreen η η := sorry

/-- `|regGreen s z η − G(z, η)| ≤ C` on `𝔻 × 𝔻`, uniformly in `0 < s ≤ 1`. -/
theorem exists_abs_regGreen_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ z ∈ disc, ∀ η ∈ disc,
      |regGreen s z η - biharmonicGreen z η| ≤ C := sorry

/-- `regGreen s · η` is flat for `0 < s ≤ (1 − |η|)/2`. -/
theorem isFlat_regGreen {s : ℝ} (hs : 0 < s) {η : ℂ} (hη : η ∈ disc)
    (hsη : s ≤ (1 - ‖η‖) / 2) : IsFlat fun z ↦ regGreen s z η := sorry

/-- `Δ_z regGreen s z η = K(z, η)` for `|z − η| > s`. -/
theorem laplacian_regGreen_eq {s : ℝ} (hs : 0 < s) {z η : ℂ} (hsz : s < ‖z - η‖)
    (h : 1 - conj η * z ≠ 0) : Δ (fun w ↦ regGreen s w η) z = discKernel z η := sorry

/-- `Θ_s(x) = |x|² (−S_s(|x|²))`, the smoothing of `|x|² log |x|²` used in `regGreen`. -/
def regSq (s : ℝ) (x : ℂ) : ℝ :=
  ‖x‖ ^ 2 * -OC.sFun (s ^ 2 / 4) (s ^ 2) (‖x‖ ^ 2)

/-- `Δ(|x|² log |x|²) = 4 log |x|² + 8` for `x ≠ 0`. -/
theorem laplacian_normSq_mul_log {x : ℂ} (hx : x ≠ 0) :
    Δ (fun y : ℂ ↦ ‖y‖ ^ 2 * Real.log (‖y‖ ^ 2)) x = 4 * Real.log (‖x‖ ^ 2) + 8 := sorry

/-- `|ΔΘ_s(x) − (4 log |x|² + 8)| ≤ C (1 + |log s| + |log |x||)` for `0 < |x| < s ≤ 1`
(scaling `OC.sFun_scale`). -/
theorem exists_abs_laplacian_regSq_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ x : ℂ, x ≠ 0 → ‖x‖ < s →
      |Δ (regSq s) x - (4 * Real.log (‖x‖ ^ 2) + 8)| ≤
        C * (1 + |Real.log s| + |Real.log ‖x‖|) := sorry

/-- For `z ≠ η` in `𝔻`:
`Δ_z regGreen s z η − K(z, η) = (16π)⁻¹ (ΔΘ_s(z − η) − (4 log |z − η|² + 8))`. -/
theorem laplacian_regGreen_sub_eq {s : ℝ} (hs : 0 < s) {z η : ℂ} (hz : z ∈ disc)
    (hη : η ∈ disc) (hzη : z ≠ η) :
    Δ (fun w ↦ regGreen s w η) z - discKernel z η =
      (16 * Real.pi)⁻¹ * (Δ (regSq s) (z - η) - (4 * Real.log (‖z - η‖ ^ 2) + 8)) := sorry

/-- Near the pole: `|Δ_z regGreen s z η − K(z, η)| ≤ C (1 + |log s| + |log |z − η||)` for
`0 < |z − η| < s ≤ 1`, `z, η ∈ 𝔻` (`C` does not depend on `η`). -/
theorem exists_abs_laplacian_regGreen_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ η ∈ disc, ∀ z ∈ disc, z ≠ η → ‖z - η‖ < s →
      |Δ (fun w ↦ regGreen s w η) z - discKernel z η| ≤
        C * (1 + |Real.log s| + |Real.log ‖z - η‖|) := sorry

/-- For `u ∈ L²(𝔻)`: `∫_𝔻 u Δ_z regGreen s · η → ∫_𝔻 u K(·, η)` as `s → 0⁺`. -/
theorem tendsto_integral_mul_laplacian_regGreen {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict disc)) {η : ℂ} (hη : η ∈ disc) :
    Tendsto (fun s ↦ ∫ z in disc, u z * Δ (fun w ↦ regGreen s w η) z) (𝓝[>] 0)
      (𝓝 (∫ z in disc, u z * discKernel z η)) := sorry

/-! ## §6 Lemma 4.3 -/

/-- **The pairing `𝕂*u = 𝔾μ`.** If `u ∈ L²(𝔻)` and `Δu = μ` weakly (`μ` locally finite on `𝔻`),
then for every `η ∈ 𝔻`: `G(η, ·) ∈ L¹(μ|𝔻)` and `∫_𝔻 K(z, η) u(z) dA(z) = ∫_𝔻 G(η, ζ) dμ(ζ)`. -/
theorem integral_discKernel_mul_eq_integral_green {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict disc)) (hΔ : IsWeakLaplacian disc u μ) {η : ℂ}
    (hη : η ∈ disc) :
    Integrable (fun ζ ↦ biharmonicGreen η ζ) (μ.restrict disc) ∧
      ∫ z in disc, discKernel z η * u z = ∫ ζ in disc, biharmonicGreen η ζ ∂μ := sorry

end Disc

/-- **Lemma 4.3** (p. 584). For `ζ, η ∈ 𝔻`,
`H(ζ, η) = ∫_𝔻 K(z, ζ) K(z, η) dA(z)
  = (16π)⁻¹ {|ζ − η|² log |(ζ − η)/(1 − ζ̄ η)|² + (1 − |ζ|²)(1 − |η|²)}`,
the Green function of the bilaplacian (with `K` normalized by `1/4π`). -/
theorem lemma4_3 {ζ η : ℂ} (hζ : ζ ∈ disc) (hη : η ∈ disc) :
    ∫ z in disc, discKernel z ζ * discKernel z η =
      (16 * Real.pi)⁻¹ *
        (‖ζ - η‖ ^ 2 * Real.log (‖ζ - η‖ ^ 2 / ‖1 - conj ζ * η‖ ^ 2) +
          (1 - ‖ζ‖ ^ 2) * (1 - ‖η‖ ^ 2)) := sorry

namespace Disc

/-- **`Δ²_z G(·, η) = δ_η`** on `𝔻` ("`H` is the Green function for the bilaplacian"). -/
theorem integral_biharmonicGreen_mul_bilaplacian {η : ℂ} (hη : η ∈ disc) {Φ : ℂ → ℝ}
    (hΦ : IsTestFunction disc Φ) :
    ∫ z, biharmonicGreen z η * Δ (Δ Φ) z = Φ η := sorry

end Disc

end BrOC
```

```lean
-- BrunaOrtegaCerda/Disc/Energy.lean
namespace BrOC

namespace Disc

/-- `‖K(·, ζ)‖_{L²(𝔻)}` is bounded uniformly in `ζ ∈ 𝔻`. -/
theorem exists_eLpNorm_discKernel_le :
    ∃ C : ℝ, ∀ ζ ∈ disc,
      eLpNorm (fun z ↦ discKernel z ζ) 2 (volume.restrict disc) ≤ ENNReal.ofReal C := sorry

/-- For a finite `μ` carried by `closedBall 0 r ⊆ 𝔻`:
`𝕂[μ] ∈ L²(𝔻)` with `‖𝕂[μ]‖₂ ≤ C μ(𝔻)` (Cauchy–Schwarz in `ζ`, Tonelli,
`exists_eLpNorm_discKernel_le`). -/
theorem memLp_discSolution_restrict_closedBall {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {r : ℝ} (hr : r < 1) :
    MemLp (discSolution (μ.restrict (closedBall 0 r))) 2 (volume.restrict disc) := sorry

/-- **Energy of a compactly supported piece**: for `μ_r = μ|_{|ζ| ≤ r}`, `r < 1`,
`𝕂[μ_r] ∈ L²(𝔻)` and `∫ 𝕂[μ_r]² = ∬ G dμ_r dμ_r`. -/
theorem energy_restrict_closedBall {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {r : ℝ} (hr : r < 1) :
    MemLp (discSolution (μ.restrict (closedBall 0 r))) 2 (volume.restrict disc) ∧
      ∫ z in disc, discSolution (μ.restrict (closedBall 0 r)) z ^ 2 =
        ∫ ζ in closedBall (0 : ℂ) r, ∫ η in closedBall (0 : ℂ) r, biharmonicGreen ζ η ∂μ ∂μ := sorry

/-- `∬ (1 − |ζ|²)²(1 − |η|²)²/|1 − ζ̄ η|² dμ dμ < ∞` forces `μ` to be finite on compact subsets of
`𝔻` (the integrand is `≥ (1 − r²)⁴/4` on `closedBall 0 r × closedBall 0 r`). -/
theorem measure_lt_top_of_energy {μ : Measure ℂ}
    (hA : ∫⁻ ζ in disc, ∫⁻ η in disc,
        ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) ∂μ ∂μ < ∞) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞ := sorry

/-- `∬ G dμ dμ < ∞` implies `∫_𝔻 (1 − |ζ|²)² dμ < ∞` (`μ` is locally finite on `𝔻` by
`measure_lt_top_of_energy`, as `A ≤ 32π G`; if `μ|𝔻 ≠ 0`, use `G(ζ, η) ≳ (1 − |ζ|²)²` for `η` in a
disc `|η| ≤ r₀` of positive mass). -/
theorem lintegral_one_sub_sq_lt_top_of_energy {μ : Measure ℂ}
    (hG : ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ < ∞) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞ := sorry

/-- `𝕂[μ|_{|ζ| ≤ 1 − 1/(n+2)}] → 𝕂[μ]` a.e. on `𝔻` (dominated convergence in `ζ`). -/
theorem ae_tendsto_discSolution_restrict {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    ∀ᵐ z ∂(volume.restrict disc),
      Tendsto (fun n : ℕ ↦ discSolution (μ.restrict (closedBall 0 (1 - 1 / ((n : ℝ) + 2)))) z)
        atTop (𝓝 (discSolution μ z)) := sorry

/-- If `∬ G dμ dμ < ∞`, then `𝕂[μ] ∈ L²(𝔻)` solves `Δu = μ` (truncation and Fatou; `μ` is
locally finite on `𝔻` by `measure_lt_top_of_energy`). -/
theorem memLp_discSolution_of_energy {μ : Measure ℂ}
    (hG : ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ < ∞) :
    MemLp (discSolution μ) 2 (volume.restrict disc) ∧ IsWeakLaplacian disc (discSolution μ) μ ∧
      ∫ z in disc, discSolution μ z ^ 2 ≤
        ∫ ζ in disc, ∫ η in disc, biharmonicGreen ζ η ∂μ ∂μ := sorry

/-- **The pairing inequality**: if `Δu = μ` has an `L²(𝔻)` solution, then for `r < 1`,
`∬_{|ζ|, |η| ≤ r} G dμ dμ ≤ ∫_𝔻 𝕂[μ]²`. -/
theorem setIntegral_green_le {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict disc)) (hΔ : IsWeakLaplacian disc u μ) {r : ℝ}
    (hr : r < 1) :
    ∫ ζ in closedBall (0 : ℂ) r, ∫ η in closedBall (0 : ℂ) r, biharmonicGreen ζ η ∂μ ∂μ ≤
      ∫ z in disc, discSolution μ z ^ 2 := sorry

/-- **The energy identity** (p. 584): if `Δu = μ` has a solution in `L²(𝔻)`, then
`∬ G dμ dμ < ∞` and `∫_𝔻 𝕂[μ]² dA = ∬ H dμ dμ = ∬ G dμ dμ`. -/
theorem energy_identity {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hu : ∃ u : ℂ → ℝ, MemLp u 2 (volume.restrict disc) ∧ IsWeakLaplacian disc u μ) :
    MemLp (discSolution μ) 2 (volume.restrict disc) ∧
      ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ < ∞ ∧
        ∫ z in disc, discSolution μ z ^ 2 =
          ∫ ζ in disc, ∫ η in disc, biharmonicGreen ζ η ∂μ ∂μ := sorry

/-- **The energy identity in `[0, ∞]`** (p. 584, `∫ 𝕂[μ]² dA = ∬ H dμ dμ` with no `L²` hypothesis):
if `∫_𝔻 (1 − |ζ|²)² dμ < ∞` (so that `𝕂[μ]` is defined a.e.), then
`∫_𝔻 |𝕂[μ]|² dA = ∬ G dμ dμ` in `[0, ∞]`. -/
theorem energy_identity_lintegral {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    ∫⁻ z in disc, ‖discSolution μ z‖ₑ ^ 2 =
      ∫⁻ ζ in disc, ∫⁻ η in disc, ENNReal.ofReal (biharmonicGreen ζ η) ∂μ ∂μ := sorry

/-- **The `L²` criterion** (p. 584): `Δu = μ` has a solution `u ∈ L²(𝔻)` iff
`∬ (1 − |ζ|²)²(1 − |η|²)²/|1 − ζ̄ η|² dμ(ζ) dμ(η) < ∞`. -/
theorem l2_criterion {μ : Measure ℂ} (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    (∃ u : ℂ → ℝ, MemLp u 2 (volume.restrict disc) ∧ IsWeakLaplacian disc u μ) ↔
      ∫⁻ ζ in disc, ∫⁻ η in disc,
          ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) ∂μ ∂μ <
        ∞ := sorry

/-- **Geometric bound** (proof of `l2_criterion_localMaximal`): for `0 < λ < 1` and `ζ, η ∈ 𝔻`,
`|{z ∈ 𝔻 : ζ, η ∈ D(z, λ(1 − |z|))}| ≤ C_λ (1 − |ζ|²)²(1 − |η|²)²/|1 − ζ̄ η|²`,
`C_λ = 36π λ²(1 + λ)²/(1 − λ)⁶`. -/
theorem volume_setOf_mem_ball_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {ζ η : ℂ}
    (hζ : ζ ∈ disc) (hη : η ∈ disc) :
    volume {z | z ∈ disc ∧ ζ ∈ ball z (lam * (1 - ‖z‖)) ∧ η ∈ ball z (lam * (1 - ‖z‖))} ≤
      ENNReal.ofReal (36 * Real.pi * lam ^ 2 * (1 + lam) ^ 2 / (1 - lam) ^ 6 *
        ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2)) := sorry

/-- **"Its equivalence with the condition `μ*_λ ∈ L²(𝔻)` can be checked directly"** (p. 584):
for `0 < λ < 1`, `∬ (1 − |ζ|²)²(1 − |η|²)²/|1 − ζ̄ η|² dμ dμ < ∞` iff `μ*_λ ∈ L²(𝔻)`. -/
theorem l2_criterion_localMaximal {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {μ : Measure ℂ} :
    (∫⁻ ζ in disc, ∫⁻ η in disc,
        ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj ζ * η‖ ^ 2) ∂μ ∂μ < ∞) ↔
      ∫⁻ z in disc, localMaximal disc lam μ z ^ (2 : ℝ) < ∞ := sorry

end Disc

end BrOC
```

---

## 7. NOTEBOOK candidates

All checked against the PDF renders of pp. 583–584 (PDF pp. 14–15) and the TeX.

- **N13-1 (E, consequence of E-01). Lemma 4.3 normalization**, p. 584, ll. 779–810. With the printed
  `K` (`1/2π`), `H = ∫ K K dA = 4G` and "`K = Δ_z G`" fails (`K_printed = 2Δ_z G`). With
  `K = (1/4π){…}`, `H = G` exactly. Checks: sympy `Δ_z G − K_{1/4π} = 0` (random points, residual
  `< 10⁻¹⁶`); polar quadrature (1500 × 1500 Gauss–Legendre × uniform) of `∫ K(·, ζ)K(·, η)`:
  ratio `H/G = 0.9999994, 1.0000005, 0.99999999` at `(ζ, η) = (0.3+0.2i, −0.4+0.1i), (0.5, 0.5i),
  (0.1i, 0.6)`.
- **N13-2 (T, = E-11).** p. 583, l. 714: `∫_{D(2, ε(1−|z|))}` → `∫_{D(z, ε(1−|z|))}`.
- **N13-3 (T, = E-12).** p. 583, l. 733: `E_w = {ζ = w ∈ D(ζ, ε(1 − |ζ|))}` →
  `E_w = {ζ ∈ 𝔻 : w ∈ D(ζ, ε(1 − |ζ|))}`. With it, `E_w ⊂ D(w, ε/(1−ε)·(1 − |w|))` (2.1), so
  `ε/(1 − ε) ≤ λ` suffices.
- **N13-4 (G). Theorem 4.2 proof, choice of `ε`, and "`u₁` is estimated as `Ψ` was in Section 3.5"**
  (p. 583, ll. 719–720). The §3.5 argument has to be run twice with the radius `ε(1 − |z|)` and the
  inclusions `D(z, ε δ(z)) ⊂ D(ζ, 2ε/(1−ε) δ(ζ))`, `D(ζ, ε₂δ(ζ)) ⊂ D(w, 2ε₂/(1−ε₂) δ(w))`; any `ε` with
  `2ε₂/(1 − ε₂) ≤ λ`, `ε₂ = 2ε/(1 − ε)` works, e.g. `ε = λ/8` (`λ ≤ 1/2`). Also needed (not stated):
  `∫_{D(a,R)} (1 + log(R/|z − a|))^p dA ≤ 2π(1 + 2p)^p R²` and the constant `4/(πε²)` in the
  sub-mean-value step (`(1 − |ζ|²)² ≤ 4(1 − |ζ|)²`).
- **N13-5 (S/D). Theorem 4.2: range of `λ`, measurability, conclusion.** The statement holds for every
  `λ > 0` (`μ*_λ` increases with `λ`, reduce to `λ ≤ 1/2`); no assumption that `μ` is locally finite
  or carried by `𝔻` is needed (local finiteness on `𝔻` follows from `μ*_λ < ∞` a.e.). The proof gives
  the stronger `∫ |K(z, ζ)| dμ(ζ) ∈ L^p`, hence absolute convergence a.e., and `Δ𝕂[μ] = μ` (by M12).
- **N13-6 (G). "`∫ 𝕂[μ]² dA = ∬ H dμ dμ`"** (p. 584, ll. 769–771): the formal interchange of
  `∫ dA` with `∬ dμ dμ` is not justified by absolute convergence (`∫ |K(z, ζ)||K(z, η)| dA(z)` carries an
  extra `log` factor when `ζ, η` are far apart hyperbolically). Proved (5.2–5.4) by truncation
  `μ_r = μ|_{|ζ| ≤ r}`, Fatou, and the pairing `∫ K(·, η) u = ∫ G(η, ·) dμ`; valid whenever `Δu = μ` has
  an `L²` solution (equivalently `∬ G dμ dμ < ∞`).
- **N13-7 (T, = E-13).** p. 584, l. 769–770: `H(ζ, y)` → `H(ζ, η)`; `∫_D` → `∫_𝔻`.
- **N13-8 (E, = E-04). `H ≃ (1 − |ζ|²)(1 − |η|²)²/|1 − ζ̄η|²`** (p. 584, ll. 820–821) misses a square
  (and is not symmetric). Correct: `(32π)⁻¹ A ≤ H ≤ (16π)⁻¹ A`, `A = (1 − |ζ|²)²(1 − |η|²)²/|1 − ζ̄η|²`,
  which is what the next display uses. Counterexample to the printed form: `ζ = η = r → 1`,
  `H = (1 − r²)²/(16π)` vs `(1 − r²)`. Proof: `H = (16π)⁻¹|1 − ζ̄η|² f(t)`, `t = 1 − ρ²`,
  `t²/2 ≤ f(t) = (1 − t) log(1 − t) + t ≤ t²` (here `f ≤ t²` is just `log(1 − t) ≤ −t`).
- **N13-9 (S/G, minor). Lemma 4.3 proof** (p. 584, ll. 789–793): "by Green's theorem" needs a
  regularization at the pole (`|z − η|² log|z − η|²` is not `C²` there) — supplied by `regGreen` (S).
  (The printed "`G(ζ, ·)` vanishes to first order on `∂𝔻`" is standard wording for "`G` and its first
  derivatives vanish", the Dirichlet data of the biharmonic problem, i.e. `0 ≤ G(z, η) ≤ π⁻¹(1 − |z|)²`;
  not a typo — rv3.)
- **N13-10 (S). "Its equivalence with the condition `μ*_λ ∈ L²(𝔻)` can be checked directly"**
  (p. 584, l. 829–830): one direction by Theorem 4.2 with `p = 2`; the other by
  `|{z : ζ, η ∈ D(z, λ(1 − |z|))}| ≤ C_λ (1 − |ζ|²)²(1 − |η|²)²/|1 − ζ̄η|²` (5.6). Requires `λ < 1`.
- **N13-11.** Withdrawn: same item as N12-12 (p. 583, l. 762, "from which if follows", = E-23), filed
  once in M12.

---

## 8. Requests

- **README dependency graph** (coordinator): `M13 ◄─ M00 M06 M12` (M00 `Basic.lean` for `bdist_disc`,
  `measurable_localMaximal`; M00 `Basic.lean` for `localMaximal_mono`; not M09: Theorem 4.2 is proved
  directly in the disc). README §2.5 (rv3 F12): the `p = 2` statements (`discSolution_minimal`,
  `energy_identity`, `l2_criterion`, …) use the literal `MemLp _ 2`; add "statements at `p = 2` may use the
  literal `2`" to README §2.5 (`ENNReal.ofReal 2 = 2` by `ENNReal.ofReal_ofNat`).
- **M14** (Theorem 4.4, §4.4): `theorem4_2`, `l2_criterion_localMaximal`,
  `measure_lt_top_of_ae_localMaximal_lt_top`, `localMaximal_disc_eq`, `lintegral_u2_le` (the
  sub-mean-value/Lemma 4.1 argument) are available.
