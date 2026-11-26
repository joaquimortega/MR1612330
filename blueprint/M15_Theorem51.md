# M15 — §5 up to Theorem 5.1: classes, `Δ log |f| = 2πΣδ`, Theorem 5.1 and the remarks after it

**Paper.** §5 introduction (classes `𝒜_p`, `ℬ_p`, `𝒲_p`, the inclusions, `𝒜_1 = 𝒲_1`, `log⁺` vs `|log|`,
`Δ log |f| = μ`), §5.1 (`n_{kj}`, `N_k`, Theorem 5.1, its proof) and the paragraph after the proof
((6) ⇒ (7), the equality case, "(7) is the condition on the radii"), journal pp. 586–588 (PDF pp. 17–19),
TeX ll. 888–1008. Theorem 5.2 and its proof (p. 588 bottom) are M16.

**Lean files** (all plain). Namespaces: the dot-notation lemmas `IsZeroSeqOf.*`, `MemA.memB`, `MemB.memW`,
`MemW.*`, `memW_iff_abs_log`, `memA_one_iff_memW_one`, the definitions `zeroMeasure`, `zeroCount` and the
converse `exists_isZeroSeqOf_log_norm_ae_eq` live in `BrOC` (so `hf.finite_norm_le`, `hf.memB` work); the
other internal lemmas in `BrOC.Zeros`.
- `BrunaOrtegaCerda/Zeros/Jensen.lean` — zero sequences, Jensen's formula on `𝔻`, polar coordinates;
- `BrunaOrtegaCerda/Zeros/Classes.lean` — `𝒜_p ⊂ ℬ_p ⊂ 𝒲_p`, `|log|` in `𝒲_p`, `𝒜_1 = 𝒲_1`;
- `BrunaOrtegaCerda/Zeros/LogModulus.lean` — `zeroMeasure`, `zeroCount`, `Δ log |f| = 2πΣδ`, the converse;
- `BrunaOrtegaCerda/Zeros/Hardy.lean` — discrete Hardy inequalities, dyadic discretization;
- `BrunaOrtegaCerda/Zeros/Theorem51.lean` — `theorem5_1_A`, `theorem5_1_W`, the remarks.
(README planned `Classes`, `LogModulus`, `Theorem51`; `Jensen` and `Hardy` are split off.) Import chain:
`Defs + OC.Polar ← Jensen ← Classes`; `Jensen + WeakLaplacian + OC.LogModulusWeak ← LogModulus`;
`Disc.Dyadic ← Hardy`; `Classes + LogModulus + Hardy + Disc.Decomposition + Basic ← Theorem51`.
**The implementation of `theorem5_1_A` (via `dyadicCondition_of_memA`, `exists_memA_of_dyadicCondition`)
additionally imports `BrunaOrtegaCerda.Theorem31` (M09)** for `BrOC.theorem3_1`, cited by its pinned
statement.

**Depends on.**
- M00 (`Defs.lean`, `Basic.lean`): `disc`, `MemA`, `MemB`, `MemW`, `IsZeroSeqOf`, `dyadicCount`,
  `annulusCount`, `DyadicCondition`, `RadialCondition`, `dyadicRegion`, `dyadicAnnulus`, `discKernel`,
  `discSolution`, `localMaximal`, `IsWeakLaplacian`, `IsTestFunction`; `BrOC.isC2Domain_disc`.
- M02 (`WeakLaplacian.lean`): `IsTestFunction.contDiff`, `.hasCompactSupport`, `.tsupport_subset`,
  `IsTestFunction.integrable`, `IsWeakLaplacian.locallyIntegrableOn`, `IsWeakLaplacian.congr_ae`.
- M09 (pinned, README §5): `BrOC.theorem3_1` (local-finiteness form).
- M12 (`Disc/*`): `BrOC.Disc.isWeakLaplacian_discSolution`, `harmonicOnNhd_poissonPart`, `poissonPart`,
  `measurable_discKernel`.
- M14 (`Disc/Dyadic.lean`): `BrOC.dyadic_iff`, `BrOC.Disc.measurableSet_dyadicRegion`,
  `measurableSet_dyadicAnnulus`, `dyadicAnnulus_eq_biUnion`, `disjoint_dyadicRegion`,
  `disjoint_dyadicAnnulus`, `dyadicAnnulus_subset_disc`, `one_sub_norm_mem_of_mem_dyadicAnnulus`,
  `exists_mem_dyadicAnnulus`, `zero_notMem_dyadicAnnulus`, `dyadicRegion_subset_dyadicAnnulus`.
- Vendored `OC`: `OC.lintegral_ball_eq_lintegral_circle`, `OC.norm_circleMap_sub_center`,
  `OC.lintegral_Ioo_ofReal_id` (`Foundations/Polar.lean`);
  `OC.IsWeakLogModulus`, `OC.laplacian_testFunction` (`LogModulus.lean`); `OC.weylLaplacian`, `OC.logKernel`,
  `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus` (`LogModulusWeak.lean`); `OC.locallyIntegrable_log_norm_sub`, `OC.integral_log_norm_sub_mul_laplacian`,
  `OC.integral_mul_laplacian_eq_zero_of_harmonicOnNhd` (`Potential/Fundamental.lean`);
  `OC.norm_one_sub_conj_mul_sq_sub`, `OC.norm_one_sub_conj_mul_pos` (`Foundations/DiscGeometry.lean`).
- Mathlib: Jensen's formula `MeromorphicOn.circleAverage_log_norm` (`Analysis/Complex/JensenFormula.lean`),
  `MeromorphicOn.extract_zeros_poles`, `MeromorphicOn.extract_zeros_poles_log`, `InnerProductSpace.HarmonicOnNhd.circleAverage_eq`,
  others named in the proofs. The pattern of `exists_jensen` follows `MMO.sum_log_div_le_circleAverage`
  (`../MR2006561/MarcoMassanedaOrtega/SamplingSufficiency.lean`, copied there from `../MR1682065`); here
  the function is only holomorphic on `𝔻`, so the closed disc `|z| ≤ R < 1` is used.

**Provides.**
- Main: `BrOC.theorem5_1_A`, `BrOC.theorem5_1_W`.
- Used by M16/M17 (coordinator, 2026-11-26), with these exact names: `BrOC.MemA.memB`,
  `BrOC.MemB.memW (hp : 1 ≤ p)`, `BrOC.MemW.memA_one`, `BrOC.IsZeroSeqOf.finite_norm_le`,
  `BrOC.IsZeroSeqOf.isWeakLaplacian_log_norm` (with `BrOC.zeroMeasure`), `BrOC.exists_isZeroSeqOf_log_norm_ae_eq`
  (the a.e. converse; Theorem 5.3, M17, needs exactly this form). All in namespace `BrOC`, so the dot
  notation `hf.finite_norm_le`, `hf.memB`, `hf.memW hp`, `hf.isWeakLaplacian_log_norm` works (checked).
- Also: `BrOC.zeroCount`, `BrOC.Zeros.zeroMeasure_apply`, `lintegral_zeroMeasure`,
  `zeroMeasure_lt_top`, `integral_zeroMeasure_eq_sum`, `integral_zeroMeasure_eq_finsum`,
  `exists_harmonicOnNhd_ae_eq`, `eqOn_harmonic_add_sum_log`, `exists_continuousOn_ae_eq`,
  `zeroMeasure_dyadicRegion`, `zeroMeasure_dyadicAnnulus`, `annulusCount_eq_sum`,
  `dyadicCondition_iff_zeroMeasure`, `exists_jensen`, `exists_circleAverage_log_norm_ge`,
  `BrOC.memA_one_iff_memW_one`, `BrOC.MemW.memW_one` (a remark only: the "`𝒲_p ⊂ 𝒲_1`" of p. 587, not used
  by any proof of M15–M17; rv7 G5), `radialCondition_of_dyadicCondition`,
  `radialCondition_one_of_radialCondition`, `radialCondition_norm_iff`, `radialCondition_radii_of_memB`,
  `dyadicCondition_one_iff_radialCondition_one`, `countable_of_finite_norm_le`, `ae_circle_of_ae_disc`,
  `ofReal_intervalIntegral_eq_lintegral_circle`, `ofReal_integral_le_lintegral_ofReal`,
  `rpow_sum_le_mul_sum`, `rpow_tsum_le_mul_tsum`, `hardy_left`, `hardy_right`.

---

## 0. Overview and route changes

**Statements.** `theorem5_1_A` and `theorem5_1_W` are exactly the pinned statements (README §5); no
hypothesis was dropped: `ha` and `hfin` are used in the sufficiency directions (`hfin` only through the
finiteness of `{i | a i = 0}` and the local finiteness of `μ`; (6) and (7) do not see the origin, so without
`hfin` the sequence `a i = 0` for all `i ∈ ℕ` would satisfy (6) and (7) without being a zero sequence). In the
necessity directions `hfin` follows from `IsZeroSeqOf` (`IsZeroSeqOf.finite_norm_le`).

**Notation.** `μ = zeroMeasure a = 2π ∑_i δ_{a_i}` (`Measure.sum`), `n(z) = zeroCount a z = #{i : a_i = z}`,
`n_{kj} = dyadicCount a k j`, `N_k = annulusCount a k`, `x_k = 2^{−k}N_k`; (6) is
`∑ 4^{−k}∑_j n_{kj}^p < ∞`, (7) is `∑ 2^{−k(p+1)} N_k^p = ∑ 2^{−k}x_k^p < ∞`. `I_f(r) = ∫₀^{2π} log⁺|f(re^{it})| dt`.
`circleMap 0 r t = r e^{it}`.

**Routes (NOTEBOOK S/G items).**
1. *Theorem 5.1 (`𝒜_p`)* — the paper's "restatement of Theorem 3.1 in Subsection 4.4": `Δ log |f| = μ`
   (`IsZeroSeqOf.isWeakLaplacian_log_norm`), Theorem 3.1 for `Ω = 𝔻`, `μ = 2πΣδ`, `dyadic_iff` (M14),
   `μ(T_{kj}) = 2πn_{kj}`, and the converse `exists_isZeroSeqOf_log_norm_ae_eq` for `⇐`.
2. *Necessity of (7)* — Jensen's formula gives only `N(r) log(R/r) ≤ ⨍_{|z|=R} log|f| + const`
   (the printed `N(r)(1−r) ≃ ∫ log(r/|ζ|) dμ` is false as a two-sided estimate, E-17). We apply it with
   `r = 1 − 2^{−k−1}` (so `N(r) ≥ N_k`) and **every** `R` in `I_k = [1 − 2^{−k−2}, 1 − 2^{−k−3})`, where
   `log(R/r) ≥ 2^{−k−3}`, then integrate in `R ∈ I_k`; this avoids the monotonicity of `R ↦ I_f(R)` and the
   distribution function `N(r)`.
3. *Sufficiency of (7), `p > 1`* — as in the paper: `u = 𝕂[μ]`, `u⁺ ≤ (2π)⁻¹∫(1 − |ζ|²)²/|1 − ζ̄z|² dμ`,
   the circle average computed exactly by the Poisson integral, then (instead of `N(t)` and continuous Hardy)
   the dyadic discretization `r ∈ [1 − 2^{−m}, 1 − 2^{−m−1})` and two **discrete Hardy inequalities**
   (proved, `Zeros/Hardy.lean`). The holomorphic `f` with `log|f| = u` a.e. comes from the converse of
   `Δ log|f| = μ`; the circle integrals of `log⁺|f|` and `u⁺` agree for a.e. `r` (polar Fubini).
4. *Sufficiency of (7), `p = 1`* — the paper's argument fails at `p = 1` (Hardy's inequality for the
   averaging operator is false at `p = 1`, N15-4); but (7) = (6) at `p = 1` and `𝒜_1 ⊂ 𝒲_1`, so it follows
   from the `𝒜_1` case (as the paper's own remark `𝒲_1 = 𝒜_1` suggests).
5. *The converse of `Δ log|f| = μ`* (only stated in the paper) — in the a.e. form Theorem 5.3 needs:
   Weyl's lemma on each disc `|z| < r < 1` for `v − ∑_{|a_i| ≤ r} log|z − a_i|`, a representative of `v`
   continuous off the points `a_i` glued from these local forms (continuous functions equal a.e. on an open
   set are equal), and the vendored `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus`.

---

## 1. `Zeros/Jensen.lean`

### 1.1 `IsZeroSeqOf.analyticOnNhd`, `IsZeroSeqOf.analyticOrderAt_ne_top`, `IsZeroSeqOf.finite_setOf_eq`
- `h.1 : DifferentiableOn ℂ f disc`; `fun z hz ↦ h.1.analyticAt (isOpen_ball.mem_nhds hz)`
  (`DifferentiableOn.analyticAt`).
- `h.2.1 : ∃ z₀ ∈ 𝔻, f z₀ ≠ 0` gives `analyticOrderAt f z₀ = 0 ≠ ⊤` (`AnalyticAt.analyticOrderAt_eq_zero`);
  `AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected h.analyticOnNhd (convex_ball 0 1).isPreconnected
  hz₀ hz this`.
- `h.2.2.2 z hz : analyticOrderAt f z = {i | a i = z}.encard`, so `encard ≠ ⊤`, i.e. finite
  (`Set.encard_ne_top_iff`).

### 1.2 `IsZeroSeqOf.finite_norm_le` (`∀ r < 1, {i | ‖a i‖ ≤ r}.Finite`)
If `r < 0` the set is empty. Let `0 ≤ r < 1`, `B = closedBall 0 r ⊆ 𝔻` (`closedBall_subset_ball`).
- The zeros `Z = {z ∈ B | f z = 0}` are finite: `f` is analytic on `B` (1.1), so the divisor
  `MeromorphicOn.divisor f B` has finite support (`Function.locallyFinsuppWithin.finiteSupport` with
  `isCompact_closedBall`), and every `z ∈ Z` lies in it: `divisor f B z = (analyticOrderAt f z).untop₀`-type
  value (`MeromorphicOn.AnalyticOnNhd.divisor_apply`), with `analyticOrderAt f z ≠ 0` (`f z = 0`, analytic:
  `analyticOrderAt_eq_zero`) and `≠ ⊤` (1.1). This is `MMO.finite_inter_closedBall_of_eq_zero` /
  `MMO.one_le_divisor_of_eq_zero` with `univ` replaced by `B`.
- For `i` with `‖a i‖ ≤ r`: `a i ∈ 𝔻`, `analyticOrderAt f (a i) = encard {j | a j = a i} ≥ 1` (contains `i`),
  so `f (a i) = 0` and `a i ∈ Z`. Hence `{i | ‖a i‖ ≤ r} ⊆ ⋃_{z ∈ Z} {i | a i = z}`, a finite union of finite
  sets (1.1; `Set.Finite.biUnion`, `Set.Finite.subset`).

### 1.3 `exists_circleAverage_log_norm_ge`
Let `m = (analyticOrderAt f 0).toNat` (finite by 1.1-type argument with `hz`) and
`C = Real.log ‖meromorphicTrailingCoeffAt f 0‖`. Fix `R ∈ (0, 1)`, `B = closedBall 0 |R| = closedBall 0 R ⊆ 𝔻`,
`f` analytic, hence meromorphic, on `B`. Jensen (`MeromorphicOn.circleAverage_log_norm hR.ne'`):
`⨍_{|z|=R} log|f| = ∑ᶠ u, d(u) log(R‖0 − u‖⁻¹) + d(0) log R + C` with `d = divisor f B`.
- `d(0) = m` (`MeromorphicOn.AnalyticOnNhd.divisor_apply`, `0 ∈ B`; the order is finite and equals `m`).
- Every term of the finsum is `≥ 0`: `d(u) ≥ 0` (`MeromorphicOn.AnalyticOnNhd.divisor_nonneg`); for `u ∈ B ∖ {0}`,
  `R‖u‖⁻¹ ≥ 1` (`Real.log_nonneg`); for `u = 0` the log is `log (R · 0⁻¹) = log 0 = 0`; for `u ∉ B`, `d(u) = 0`.
  So `∑ᶠ ≥ 0` (`finsum_nonneg`).
Hence `m log R + C ≤ ⨍ log|f|` (`m` and `C` do not depend on `R`).

### 1.4 `exists_jensen`
Same `m`, `C` (with `hz := h.2.1`, analyticity from 1.1). For `R ∈ (0,1)` and `s` with `0 < ‖a i‖ ≤ R` on `s`:
`∑_{i∈s} log(R/‖a i‖) = ∑_{u ∈ s.image a} #{i ∈ s | a i = u} · log(R/‖u‖)` (`Finset.sum_comp` or
`Finset.sum_fiberwise_of_maps_to`), and for `u ∈ s.image a`: `#{i ∈ s | a i = u} ≤ #{i | a i = u} =
analyticOrderAt f u = d(u)` (`Set.ncard`/`encard` of a finite set, `Finset.card_le_card` after
`Set.Finite.toFinset`; `u ∈ B ∖ {0}`), `log(R/‖u‖) ≥ 0`. So
`∑_{i∈s} log(R/‖a i‖) ≤ ∑_{u ∈ s.image a} d(u) log(R‖0 − u‖⁻¹) ≤ ∑ᶠ u, d(u) log(R‖0 − u‖⁻¹)`
(`finsum_eq_sum_of_support_subset` on `s.image a ∪ (finite support of d)`,
`Finset.sum_le_sum_of_subset_of_nonneg`, nonnegativity as in 1.3; cf. `MMO.sum_log_div_le_circleAverage`).
Add `m log R + C` and use Jensen as in 1.3.

### 1.5 `lintegral_disc_le_lintegral_circle`
`OC.lintegral_ball_eq_lintegral_circle 0 1 hg` and `ENNReal.ofReal s ≤ 1` for `s ∈ (0, 1)`
(`setLIntegral_mono`, `one_mul`).

### 1.6 `ae_circle_of_ae_disc`
Let `N = toMeasurable (volume.restrict disc) {z | ¬P z}`: measurable, `(volume.restrict disc) N = 0`
(`measure_toMeasurable`, `ae_iff`), `{¬P} ⊆ N` (`subset_toMeasurable`). Then
`0 = ∫⁻_𝔻 1_N = ∫⁻_{s∈(0,1)} ofReal s ∫⁻_{t∈(0,2π]} 1_N(circleMap 0 s t)` (`lintegral_indicator_one`,
`Measure.restrict_apply`, `OC.lintegral_ball_eq_lintegral_circle 0 1`). By `lintegral_eq_zero_iff'`
(the integrand `s ↦ ofReal s · ∫⁻_{t∈(0,2π]} 1_N(circleMap 0 s t)` is measurable:
`Measurable.lintegral_prod_right'` applied to `(s, t) ↦ 1_N(circleMap 0 s t)`, measurable because `N` is
measurable and `(s, t) ↦ circleMap 0 s t` is continuous (`fun_prop`), times
`measurable_id.ennreal_ofReal`; rv7 G4), for a.e. `s ∈ (0,1)`, `ofReal s · ∫⁻_t … = 0`, and `ofReal s ≠ 0`, so
`∫⁻_t 1_N(circleMap 0 s t) = 0`, i.e. for a.e. `t`, `circleMap 0 s t ∉ N`, hence `P (circleMap 0 s t)`.

### 1.7′ `ofReal_intervalIntegral_eq_lintegral_circle` (circle bridge)
`f (↑r * exp (↑t * I)) = f (circleMap 0 r t)` (`circleMap`, `zero_add`). `intervalIntegral.integral_of_le
Real.two_pi_pos.le` turns the interval integral into `∫ t in Ioc 0 (2π)`, `hg` gives `IntegrableOn` there
(`CircleIntegrable` is `IntervalIntegrable … 0 (2π)`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`), and
`circleMap 0 r t ∈ sphere 0 |r|` (`circleMap_mem_sphere'`) gives the nonnegativity; conclude with
`ofReal_integral_eq_lintegral_ofReal`.

### 1.7 `ofReal_integral_le_lintegral_ofReal`
If `g` is not integrable, `∫ g = 0` (`integral_undef`) and `ofReal 0 = 0`. Otherwise
`∫ g ≤ ∫ max g 0` (`integral_mono`, `hg.pos_part`/`Integrable.sup`), `ofReal (∫ max g 0) =
∫⁻ ofReal (max g 0)` (`ofReal_integral_eq_lintegral_ofReal`, `le_max_right`) and
`ofReal (max (g x) 0) = ofReal (g x)` (`ENNReal.ofReal_max`, `ENNReal.ofReal_zero`, `max_zero`… or by cases).

## 2. `Zeros/Classes.lean`

Throughout: for `f` holomorphic on `𝔻` and `|r| < 1`, `log⁺|f|` and `|log|f||` are circle integrable on
`|z| = |r|` (`MeromorphicOn.circleIntegrable_posLog_norm`, `MeromorphicOn.circleIntegrable_log_norm` and
`CircleIntegrable.abs`; `f` is meromorphic on the sphere, which lies in `𝔻`) and nonnegative, so the
circle bridge 1.7′ converts `ofReal (∫₀^{2π} …)` into `∫⁻_{(0,2π]} ofReal(…)`. Measurability on `𝔻`: use
`disc.piecewise f 0` (`ContinuousOn.measurable_piecewise`) or `ContinuousOn.aemeasurable`.

### 2.1 `MemA.memB`
`h.2.2 : MemLp (log‖f‖)`. `0 ≤ log⁺ x ≤ |log x|` (`Real.posLog_nonneg`, `posLog = max 0 log ≤ |log|`), so
`MemLp.mono h.2.2 (aestronglyMeasurable of posLog ∘ ‖f‖: `Real.continuous_posLog.comp_aestronglyMeasurable`)
(ae bound ‖log⁺‖ ≤ ‖log‖)`.

### 2.2 `MemB.memW` (`1 ≤ p`)
`g = log⁺|f|`. Split `(0,1) = (0, 1/2] ∪ (1/2, 1)` (`lintegral_union_le`).
- `r ≤ 1/2`: `g ≤ M` on `D̄(0, 1/2)` (`IsCompact.exists_bound_of_continuousOn`), so `I_f(r) ≤ 2πM` and
  `∫⁻_{(0,1/2]} ofReal(I_f)^p ≤ (1/2)·ofReal(2πM)^p < ∞`.
- `r ∈ (1/2, 1)`: Hölder on `(0, 2π]` with `1` (`ENNReal.lintegral_mul_le_Lp_mul_Lq`; `p = 1` trivial):
  `ofReal(I_f(r))^p = (∫⁻_t ofReal g)^p ≤ (2π)^{p−1} ∫⁻_t ofReal(g)^p`, and `1 ≤ 2r`, so
  `∫⁻_{(1/2,1)} ofReal(I_f)^p ≤ 2(2π)^{p−1}∫⁻_{s∈(0,1)} ofReal s ∫⁻_t ofReal(g(circleMap 0 s t))^p
  = 2(2π)^{p−1}∫⁻_𝔻 ofReal(g)^p` (`OC.lintegral_ball_eq_lintegral_circle` with the measurable
  `disc.indicator (ofReal g ^ p)`), finite because `MemLp g (ofReal p)` gives `∫⁻_𝔻 ‖g‖ₑ^p < ∞`
  (`MemLp.eLpNorm_lt_top`, `eLpNorm_eq_lintegral_rpow_enorm_toReal`, `p ≠ 0, ∞`; `‖g‖ₑ = ofReal g` for `g ≥ 0`).

### 2.3 `MemW.memW_one` (`1 ≤ p`)
No Hölder (which would need the a.e.-measurability of `r ↦ ofReal(I_f(r))`; rv7 G3). Pointwise,
`x ≤ x^p + 1` for `x ∈ [0, ∞]`, `p ≥ 1` (cases `x ≤ 1`: `x ≤ 1`; `x ≥ 1`: `x = x^1 ≤ x^p`,
`ENNReal.rpow_le_rpow_of_exponent_le`). Hence, with `F(r) = ofReal(I_f(r))`,
`∫⁻_{(0,1)} F ≤ ∫⁻_{(0,1)} (F^p + 1) = ∫⁻_{(0,1)} F^p + volume (Ioo 0 1) = ∫⁻_{(0,1)} F^p + 1 < ∞`
(`lintegral_mono`, `lintegral_add_right'` with the measurable constant `1`, `setLIntegral_const`,
`Real.volume_Ioo`); no measurability of `F` is needed. `ENNReal.rpow_one` for the `MemW 1` form.

### 2.4 `memW_iff_abs_log` (`0 ≤ p`)
`J_f(r) = ∫₀^{2π} |log|f(re^{it})|| dt`. (⇐) `log⁺ ≤ |log|`, so `I_f ≤ J_f`
(`intervalIntegral.integral_mono_on`) and the `p`-th powers are monotone (`ENNReal.rpow_le_rpow`).
(⇒) If `p = 0` both integrands are `1` and `volume (Ioo 0 1) = 1`. Let `p > 0`; `m`, `C` from 1.3. For
`r ∈ (0,1)`: `|log x| = 2 log⁺ x − log x` (`abs_log_eq_posLog_add_posLog_inv` and
`posLog_sub_posLog_inv`), so `J_f(r) = 2I_f(r) − 2π⨍_{|z|=r} log|f| ≤ 2I_f(r) + 2π(m log(1/r) + |C|)`
(`intervalIntegral.integral_sub`, `Real.circleAverage_def`). Then
`ofReal(J_f)^p ≤ 2^p(2^p ofReal(I_f)^p + ofReal(2π(m log(1/r) + |C|))^p)` (`(a+b)^p ≤ 2^p(a^p + b^p)`:
`ENNReal.rpow_add_le_mul_rpow_add_rpow'` or via `max`). The last term is integrable on `(0,1)`:
with `ε = 1/(2p)`, `log(1/r) ≤ r^{−ε}/ε` (`Real.log_le_rpow_div` at `x = 1/r`), so
`(m log(1/r) + |C|)^p ≤ 2^p((m/ε)^p r^{−1/2} + |C|^p)` and `∫₀¹ r^{−1/2} dr < ∞`
(`intervalIntegral.integrableOn_Ioo_rpow_iff`, `ofReal_integral_eq_lintegral_ofReal`).

### 2.5 `MemW.memA_one`, `memA_one_iff_memW_one`
By 2.4 with `p = 1`: `∫⁻_{(0,1)} ofReal(J_f) < ∞`. `log‖f‖` is a.e.-strongly measurable on `𝔻`
(`Real.measurable_log.comp_aemeasurable`, `hf.continuousOn.aemeasurable isOpen_ball.measurableSet`,
`.norm`). `∫⁻_𝔻 ‖log‖f‖‖ₑ ≤ ∫⁻_{(0,1)} ∫⁻_t ‖log‖f(circleMap 0 r t)‖‖ₑ = ∫⁻_{(0,1)} ofReal(J_f(r))`
(1.5 with a measurable version of the integrand: `disc.piecewise f 0`; `ofReal_integral_eq_lintegral_ofReal`).
So `MemLp (log‖f‖) 1` (`memLp_one_iff_integrable`, `HasFiniteIntegral`). The equivalence: `MemA.memB`,
`MemB.memW le_rfl`, `MemW.memA_one`.

## 3. `Zeros/LogModulus.lean`

`zeroMeasure a` and `zeroCount a` live in namespace `BrOC`; M17 uses them directly (it has no copies). Throughout,
`hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite`; a compact `K ⊆ 𝔻` lies in `closedBall 0 r` for some `r < 1`
(`IsCompact.exists_isMaxOn` for `‖·‖`, or `K = ∅`), so `I_K := {i | a i ∈ K}` is finite. `c = ofReal(2π)`.

### 3.1 `zeroMeasure_apply`, `lintegral_zeroMeasure`, `zeroMeasure_lt_top`, `zeroMeasure_compl_disc`
- `Measure.sum_apply _ hs`, `Measure.smul_apply`, `Measure.dirac_apply' _ hs`, `ENNReal.tsum_mul_left`, and
  `∑' i, s.indicator 1 (a i) = {i | a i ∈ s}.encard` (`tsum_subtype` backwards and `ENNReal.tsum_set_one`).
- `lintegral_zeroMeasure` (no measurability of `g`, rv7 G1): `lintegral_sum_measure`,
  `lintegral_smul_measure`, `lintegral_dirac` (for `[MeasurableSingletonClass ℂ]`, no hypothesis on `g`),
  `ENNReal.tsum_mul_left`.
- `zeroMeasure a K ≤ zeroMeasure a (closedBall 0 r) = c · #{i | ‖a i‖ ≤ r} < ∞` (`measure_mono`,
  `zeroMeasure_apply` with `measurableSet_closedBall`, `mem_closedBall_zero_iff`, `Set.Finite.encard_lt_top`,
  `ENNReal.mul_lt_top`).
- `{i | a i ∈ discᶜ} = ∅` (`Set.encard_empty`).

### 3.2 `integral_zeroMeasure_eq_sum` (test function `Φ`, `F ⊇ {i | a i ∈ tsupport Φ}`; no `hfin`)
`Φ` is `zeroMeasure a`-integrable without any finiteness of `a` (rv7 G1): `Φ(a_i) = 0` for `i ∉ F`
(`a_i ∉ tsupport Φ ⊇ support Φ`, `image_eq_zero_of_notMem_tsupport`), so by 3.1
`∫⁻ ‖Φ‖ₑ d(zeroMeasure a) = c ∑'_i ‖Φ(a_i)‖ₑ = c ∑_{i∈F} ‖Φ(a_i)‖ₑ < ∞` (`lintegral_zeroMeasure`,
`tsum_eq_sum`, `ENNReal.sum_lt_top`, `enorm_lt_top`), and `Φ` is continuous (`hΦ.contDiff.continuous`, M02
`IsTestFunction.contDiff`), hence `AEStronglyMeasurable`; `Integrable` = both.
`integral_sum_measure`: `∫Φ dμ = ∑'_i ∫Φ d(c • δ_{a_i}) = ∑'_i 2π Φ(a_i)` (`integral_smul_measure`,
`integral_dirac`, `ENNReal.toReal_ofReal`). The summand vanishes unless `a_i ∈ support Φ ⊆ tsupport Φ`
(`subset_tsupport`), hence unless `i ∈ F`: `tsum_eq_sum`, `Finset.mul_sum`.

### 3.3 `integral_zeroMeasure_eq_finsum` (`hfin`, test function `Φ`)
`K = tsupport Φ` compact `⊆ 𝔻`, `F = (finite I_K).toFinset`. By 3.2,
`∫Φ dμ = 2π∑_{i∈F} Φ(a_i) = 2π∑_{ζ ∈ F.image a} #{i ∈ F | a_i = ζ}·Φ(ζ)` (`Finset.sum_comp`). For
`ζ ∈ F.image a ⊆ K`, `{i | a i = ζ} ⊆ I_K`, so `#{i ∈ F | a_i = ζ} = zeroCount a ζ` (`Set.ncard_coe_finset`,
`Set.ncard_eq_toFinset_card`). `support (ζ ↦ zeroCount a ζ · Φ ζ) ⊆ F.image a` (if `Φ ζ ≠ 0` then `ζ ∈ K`;
if `zeroCount a ζ ≠ 0` then `{i | a i = ζ}` is nonempty, `Set.nonempty_of_ncard_ne_zero`), so the finsum is
the finite sum (`finsum_eq_sum_of_support_subset`).

### 3.4 `volume_range_inter_disc` (`hfin`)
`range a ∩ 𝔻 ⊆ ⋃_m a '' {i | ‖a i‖ ≤ 1 − 2⁻¹^(m+1)}` (each `‖a i‖ < 1`; `exists_pow_lt_of_lt_one`),
a countable union of finite sets (`Set.countable_iUnion`, `Set.Finite.countable`, `Set.Finite.image`), hence
null (`Set.Countable.measure_zero`, `measure_mono_null`).

### 3.5 `exists_log_norm_ae_eq_ball` (local factorization; `IsZeroSeqOf f a`, `R < 1`)
If `R ≤ 0`, `ball 0 R = ∅`: take `F = ∅`, `g = 1`. Let `0 < R < 1`, `U = ball 0 R ⊆ 𝔻`. `f` is analytic
(hence meromorphic) on `U` (`IsZeroSeqOf.analyticOnNhd`), `meromorphicOrderAt f u ≠ ⊤` on `U` (finite analytic
order, `IsZeroSeqOf.analyticOrderAt_ne_top`, `AnalyticAt.meromorphicOrderAt_eq`), and the divisor
`D = MeromorphicOn.divisor f U` has finite support: it is contained in the zeros of `f` in `closedBall 0 R`,
finite as in 1.2. `MeromorphicOn.extract_zeros_poles` gives `g` analytic and zero-free on `U` with
`f =ᶠ[codiscreteWithin U] (∏ᶠ u, (· − u)^{D u}) • g`, and `MeromorphicOn.extract_zeros_poles_log` gives
`log‖f‖ =ᶠ[codiscreteWithin U] ∑ᶠ u, D u · log‖· − u‖ + log‖g‖`. Since
`ae (volume.restrict U) ≤ codiscreteWithin U` (`ae_restrict_le_codiscreteWithin isOpen_ball.measurableSet`),
the identity holds a.e. on `U`. Take `F = ` the finite support of `D` (`Set.Finite.toFinset`;
`finsum_eq_sum_of_support_subset`). For `u ∈ F ⊆ U`, `D u = analyticOrderAt f u` (as an integer;
`MeromorphicOn.AnalyticOnNhd.divisor_apply`) `= zeroCount a u`
(`IsZeroSeqOf`, finite fibre `IsZeroSeqOf.finite_setOf_eq`, `Set.Finite.cast_ncard_eq`).

### 3.6 `IsZeroSeqOf.isWeakLaplacian_log_norm`
- `LocallyIntegrableOn (log‖f‖) 𝔻`: for `z₀ ∈ 𝔻` take `R` with `‖z₀‖ < R < 1`; on `U = ball 0 R` the right
  side of 3.5 is locally integrable (`OC.locallyIntegrable_log_norm_sub u`, finite sums and constant multiples;
  `log‖g‖` continuous on `U` since `g ≠ 0`), so `log‖f‖` is integrable on a neighbourhood of `z₀`
  (`IntegrableOn.congr_fun_ae` on `ball z₀ ε ⊆ U`; `LocallyIntegrableOn` via
  `locallyIntegrableOn_iff`/`IntegrableAtFilter` at `𝓝[𝔻] z₀`).
- For a test function `χ`: `tsupport χ ⊆ closedBall 0 r ⊆ U = ball 0 R` with `r < R < 1`. Then
  `∫ log‖f‖ Δχ = ∑_{u∈F} zeroCount a u · ∫ log‖z − u‖ Δχ + ∫ log‖g‖ Δχ` (`Δχ = 0` off `tsupport χ ⊆ U`:
  `OC.laplacian_eq_zero_of_notMem_tsupport`; the a.e. identity of 3.5 on `U`, `integral_congr_ae` after
  `setIntegral_eq_integral_of_forall_compl_eq_zero`; `integral_add`, `integral_finsetSum` with the
  integrability of `log‖· − u‖ Δχ` as in M12 §1.5). The logs give `2π∑_{u∈F} zeroCount a u · χ(u)`
  (`OC.integral_log_norm_sub_mul_laplacian`); the last integral is `0`
  (`OC.integral_mul_laplacian_eq_zero_of_harmonicOnNhd isOpen_ball` with `log‖g‖` harmonic on `U`:
  `AnalyticAt.harmonicAt_log_norm`). The right side is `∫χ dμ = 2π∑ᶠ zeroCount a z · χ(z)` (3.3 with
  `hf.finite_norm_le`), whose support lies in `F ∩ tsupport χ` (zeros of `f` in `U` are in `F`); equal.

### 3.7 `exists_harmonicOnNhd_ae_eq` (`hfin`, `Δv = μ`, `r < 1`, `F = {i | ‖a i‖ ≤ r}`)
Let `L z = ∑_{i∈F} log ‖z − a i‖` and `w = v − L`.
- `LocallyIntegrableOn w (ball 0 r)`: `hv.1.mono_set (ball_subset_ball (le_of_lt hr))` (`ball 0 r ⊆ disc`,
  M02 `IsWeakLaplacian.locallyIntegrableOn`) minus
  `(MeasureTheory.locallyIntegrable_finsetSum F fun i _ ↦ (OC.logKernel (a i)).1).locallyIntegrableOn`
  (each `log ‖· − a i‖` is locally integrable on `ℂ`).
- For `χ` smooth with compact support, `tsupport χ ⊆ ball 0 r`: `χ` is a test function on `𝔻`, so
  `∫ v Δχ = ∫χ dμ = 2π ∑_{i∈F} χ(a i)` (`hv.2`, 3.2 with `F`: if `a i ∈ tsupport χ ⊆ ball 0 r` then
  `‖a i‖ < r`, so `i ∈ F` by `hF`), and `∫ log‖· − a i‖ Δχ = 2π χ(a i)` (`(OC.logKernel (a i)).2`).
  Integrability of each product exactly as in `OC.IsWeakLogModulus.ballwise`
  (`LocallyIntegrable.integrable_smul_right_of_hasCompactSupport`; `OC.laplacian_testFunction`). Hence
  `∫ w Δχ = 0` (`integral_sub`, `integral_finsetSum`, `Finset.mul_sum`).
- `OC.weylLaplacian (ball 0 r) isOpen_ball w hwloc hwΔ` gives `h` harmonic on `ball 0 r` with `w = h` a.e.;
  rearrange (`filter_upwards`, `linarith`).

### 3.8 `eqOn_harmonic_add_sum_log`
`U := ball 0 r \ ↑((F ∪ G).image a)` is open (finite set closed: `Finset.finite_toSet`,
`Set.Finite.isClosed`, `IsOpen.sdiff`) and `ball 0 r \ range a ⊆ U`. On `U` both functions are continuous:
`h₁, h₂` are harmonic, hence continuous (`InnerProductSpace.HarmonicOnNhd` gives `ContDiffAt ℝ 2` at each
point, `.continuousAt`), and `log ‖z − a i‖` is continuous at `z ≠ a i` (`ContinuousAt.log`,
`norm_ne_zero_iff`, `sub_ne_zero`) for `i ∈ F ∪ G`. Both are a.e. equal to `v` on `U`
(`ae_restrict_of_ae_restrict_of_subset diff_subset`), so a.e. equal to each other on `U`;
`Measure.eqOn_open_of_ae_eq` (`volume` is an open-positive measure) gives equality on `U`.

### 3.9 `exists_continuousOn_ae_eq` (gluing)
Radii `r_m := 1 − (2:ℝ)⁻¹ ^ (m + 1) ∈ [1/2, 1)`, increasing to `1`; `F_m := (hfin r_m _).toFinset`
(`i ∈ F_m ↔ ‖a i‖ ≤ r_m`); `L_m z := ∑_{i∈F_m} log ‖z − a i‖`; `h_m` from 3.7 (`choose`).
For `z ∈ 𝔻` let `m(z) := Nat.find (∃ m, ‖z‖ < r_m)` (exists: `exists_pow_lt_of_lt_one`). Define
`w z := if z ∈ disc then h_{m(z)} z + L_{m(z)} z else v z`.
1. *Consistency.* For `z ∈ 𝔻 \ range a` and every `m` with `‖z‖ < r_m`: `w z = h_m z + L_m z`.
   Indeed `m(z) ≤ m` (`Nat.find_min'`) and `z ∈ ball 0 r_{m(z)} \ range a`; apply 3.8 on `ball 0 r_{m(z)}` to
   `(h_{m(z)}, F_{m(z)})` and `(h_m, F_m)` (the latter restricted from `ball 0 r_m ⊇ ball 0 r_{m(z)}`:
   `HarmonicOnNhd.mono`, `ae_restrict_of_ae_restrict_of_subset`).
2. *Continuity.* Fix `z ∈ 𝔻 \ range a`, `m = m(z)`, `V := ball 0 r_m \ ↑(F_m.image a)` (open, contains `z`).
   Every `y ∈ V` is in `𝔻 \ range a` (if `y = a i` then `‖a i‖ < r_m`, `i ∈ F_m`, `y ∈ F_m.image a`), so
   `w = h_m + L_m` on `V` (step 1), and `h_m + L_m` is continuous on `V` (as in 3.8). Hence `w` is
   continuous at `z` (`ContinuousOn.continuousAt` + `Filter.EventuallyEq.continuousAt`), so
   `ContinuousOn w (disc \ range a)` (`ContinuousAt.continuousWithinAt`).
3. *A.e. equality.* `range a ∩ disc` is `volume`-null (3.4). For each `m`, on `ball 0 r_m`: off `range a`,
   `w = h_m + L_m` (step 1), and `h_m + L_m = v` a.e. (3.7); so `w = v` a.e. on `ball 0 r_m`.
   `disc = ⋃_m ball 0 r_m` (`Set.ext`, `Set.mem_iUnion`, `exists_pow_lt_of_lt_one`), and
   `ae_restrict_iUnion_iff` (countable).
(~90 lines; the definition of `m(z)` and step 1 may be split off as private helpers.)

### 3.10 `exists_isZeroSeqOf_log_norm_ae_eq` (`ha`, `hfin`, `Δv = μ`)
Let `w` from 3.9, `n := zeroCount a`. Note `Function.support n ∩ disc = range a ∩ disc`: for `ζ ∈ 𝔻`,
`{i | a i = ζ} ⊆ {i | ‖a i‖ ≤ ‖ζ‖}` is finite, so `ncard ≠ 0 ↔ nonempty` (`Set.ncard_pos`).
1. `OC.IsWeakLogModulus disc n w`:
   - `finite_support`: for compact `K ⊆ 𝔻`, `K ∩ support n ⊆ a '' I_K`, finite (`Set.Finite.image`).
   - `locallyIntegrableOn`: `(hv.congr_ae hw).1` (M02 `IsWeakLaplacian.congr_ae`, `hw.symm`).
   - `continuousOn`: `disc \ support n = disc \ range a` (above), 3.9.
   - `laplacian_eq`: `χ` smooth with compact support in `𝔻` is `IsTestFunction disc χ`;
     `∫ w Δχ = ∫χ dμ` (`(hv.congr_ae hw).2`) `= 2π ∑ᶠ ζ, n ζ · χ ζ` (3.3).
2. `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus (c := 0)` (with `hΩ z hz := ⟨(1 + ‖z‖)/2, …⟩`) gives
   `g` analytic on `𝔻`, `‖g z‖ = exp (w z)` for `z ∈ 𝔻` with `n z = 0`, `analyticOrderAt g z = n z` on `𝔻`.
3. `IsZeroSeqOf g a`: `DifferentiableOn` (`AnalyticOnNhd.differentiableOn`); a nonzero value: the set
   `closedBall 0 (1/2) ∩ support n` is finite (step 1) while `closedBall 0 (1/2)` is infinite
   (`infinite_of_mem_nhds 0 (closedBall_mem_nhds 0 one_half_pos)`, root namespace, needs `[(𝓝[≠] x).NeBot]`,
   true in `ℂ`), so some `z` with `‖z‖ ≤ 1/2`, `n z = 0` has `‖g z‖ = exp (w z) > 0`; `ha`; orders:
   `(n z : ℕ∞) = {i | a i = z}.encard` (`Set.Finite.cast_ncard_eq`, finiteness for `z ∈ 𝔻`).
4. `log ‖g z‖ = w z` for `z ∈ 𝔻 \ range a` (`Real.log_exp`); `range a ∩ disc` is null (3.4), and
   `w = v` a.e.: `filter_upwards`.

## 4. `Zeros/Hardy.lean`

### 4.0 `rpow_sum_le_mul_sum`, `rpow_tsum_le_mul_tsum` (weighted power mean)
For `p ≥ 1`, a finite set `s`, `b_k ∈ (0, ∞)` with `∑_{s} b_k ≤ B`, and `y_k ∈ [0, ∞]`:
`(∑_s y_k)^p ≤ B^{p−1} ∑_s b_k^{1−p} y_k^p`. If `s = ∅` both sides vanish (`ENNReal.zero_rpow_of_pos` for
`p > 0`). Otherwise `B' = ∑_s b_k ∈ (0, ∞)`, weights `w_k = b_k/B'` (`∑ w_k = 1`, `ENNReal.sum_div`,
`ENNReal.div_self`) and `z_k = y_k B'/b_k`: `ENNReal.rpow_arith_mean_le_arith_mean_rpow s w z hw hp` gives
`(∑ w_k z_k)^p ≤ ∑ w_k z_k^p`, i.e. `(∑ y)^p ≤ B'^{p−1}∑ b^{1−p}y^p` (`ENNReal.mul_rpow_of_nonneg`,
`ENNReal.div_rpow_of_nonneg`, `ENNReal.rpow_sub`, simplification `b/B' · (y B'/b)^p = B'^{p−1} b^{1−p} y^p`),
and `B'^{p−1} ≤ B^{p−1}` (`ENNReal.rpow_le_rpow`, `p − 1 ≥ 0`). Series: apply the finite form to
`Finset.range N` with `B` (`ENNReal.sum_le_tsum`), bound the right side by the full series, and take `⨆ N`
on the left: `(∑' y)^p = ⨆ N (∑_{<N} y)^p` (`ENNReal.tsum_eq_iSup_nat`; `x ↦ x^p` is monotone and
continuous: `ENNReal.rpow_le_rpow`, `ENNReal.continuous_rpow_const`, `Monotone.map_iSup_of_continuousAt`).

### 4.1 `hardy_left` (`p ≥ 1`)
`ε = 1/(2p)`, `b_k = 2^{−(m−k)ε}` for `k < m`; `B = ∑_{d≥1} 2^{−dε} = 1/(2^ε − 1)`;
`C = B^{p−1}·A`, `A = ∑_{d ≥ 1} 2^{−d(1 − ε(p−1))} < ∞` (`ε(p−1) < 1/2`; geometric series
`ENNReal.tsum_geometric`, ratio `< 1`). By 4.0, `(∑_{k<m} x_k)^p ≤ B^{p−1}∑_{k<m} 2^{(m−k)ε(p−1)} x_k^p`, so
`∑_m 2^{−m}(∑_{k<m}x_k)^p ≤ B^{p−1} ∑_k x_k^p ∑_{m>k} 2^{−m}2^{(m−k)ε(p−1)} = B^{p−1}A ∑_k 2^{−k}x_k^p`
(swap: `ENNReal.tsum_comm` after writing `∑_{k<m}` as `∑'_k` with the indicator `k < m`; reindex `m = k + d`).

### 4.2 `hardy_right` (`p > 1`)
`b_{k'} = 2^{−k'/2}`, `B = 1/(1 − 2^{−1/2})`, `y_{k'} = 2^{−k'}x_{m+k'}`. By 4.0 (infinite form),
`(∑_{k'} y_{k'})^p ≤ B^{p−1}∑_{k'} 2^{−k'γ} x_{m+k'}^p` with `γ = p − (p−1)/2 = (p+1)/2 > 1`
(`b^{1−p}y^p = 2^{k'(p−1)/2}2^{−k'p}x^p`). Then with `n = m + k'`:
`∑_m 2^{−m}∑_{k'}2^{−k'γ}x_{m+k'}^p = ∑_n x_n^p ∑_{k' ≤ n} 2^{−(n−k')}2^{−k'γ} = ∑_n 2^{−n}x_n^p ∑_{k'≤n} 2^{−k'(γ−1)}
≤ (1 − 2^{−(γ−1)})^{−1}∑_n 2^{−n}x_n^p` (`ENNReal.tsum_comm`, reindexing over `ℕ × ℕ` ↔ antidiagonals,
e.g. `Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd` with `Equiv.tsum_eq` and `ENNReal.tsum_sigma'`).
`C = B^{p−1}(1 − 2^{−(p−1)/2})^{−1}`. (At `p = 1`, `γ = 1` and the inequality fails, N15-4.)

### 4.3a `tsum_eq_add_tsum_dyadicAnnulus`, `tsum_indicator_dyadicAnnulus_le`, `le_tsum_indicator_dyadicAnnulus`
Each `ζ` is either `0`, or in exactly one `A_k` (`exists_mem_dyadicAnnulus`, `disjoint_dyadicAnnulus`), or
outside `𝔻` (where `h = 0`). Pointwise `h(ζ) = 1_{ζ = 0} h(0) + ∑'_k 1_{A_k}(ζ) h(ζ)` (`tsum_eq_single`,
`zero_notMem_dyadicAnnulus`), so `∑'_i h(a_i) = #{i | a_i = 0}·h(0) + ∑'_k ∑'_i 1_{A_k}(a_i) h(a_i)`
(`ENNReal.tsum_add`, `ENNReal.tsum_comm`, `∑'_i 1_{a_i = 0} = encard` by `ENNReal.tsum_set_one`,
`ENNReal.tsum_mul_right`). For the bounds: `1_{A_k}(a_i) h(a_i) ≤ c · 1_{A_k}(a_i)` (resp. `≥`) termwise and
`∑'_i 1_{A_k}(a_i) = annulusCount a k` (`ENNReal.tsum_mul_left`, `ENNReal.tsum_set_one`).

### 4.3 `tsum_kernel_le_dyadic` (`r ∈ [1 − 2^{−m}, 1 − 2^{−m−1})`)
Note `0 ≤ r < 1`. `h(ζ) = 1_𝔻(ζ) ofReal((1 − |ζ|²)²/(1 − r²|ζ|²))`, `h(0) = 1`; regroup by 4.3a. For `ζ ∈ A_k`, `t = |ζ|`, `δ = 1 − t ∈ [2^{−k−1}, 2^{−k})`:
`1 − t² ≤ 2δ`, `1 − r²t² ≥ 1 − rt ≥ max(δ, 1 − r)` (`r ≤ 1`, `t < 1`), and `1 − r > 2^{−m−1}`; hence
`h(ζ) ≤ 4δ²/max(δ, 1−r) ≤ 4 min(2^{−k}, 2^{m+1−2k})`. Use `4·2^{−k}` for `k < m` and `4·2^{m+1−2k} =
8·2^{−(k−m)}·2^{−k}` for `k ≥ m` (write `k = m + k'`): `∑'_i 1_{A_k}(a_i)h(a_i) ≤ c_k N_k`
(`tsum_indicator_dyadicAnnulus_le`). Split `∑'_k = ∑_{k<m} + ∑'_{k'} (m + k')`
(`Summable.sum_add_tsum_nat_add' CompleteLattice.summable : ∑ i ∈ range k, f i + ∑' i, f (i + k) = ∑' i, f i`,
valid in `ℝ≥0∞`; note the order `f (i + k)` versus `x (m + k)` here: `add_comm`).

## 5. `Zeros/Theorem51.lean` §1–§2 — counting and `𝒜_p`

### 5.1 `countable_of_finite_norm_le`
`univ = ⋃_n {i | ‖a i‖ ≤ 1 − 1/(n + 2)}` (`ha`: `‖a i‖ < 1`; `exists_nat_one_div_lt`), each finite;
`Set.countable_iUnion`, `Set.countable_univ_iff`.

### 5.2 `zeroMeasure_dyadicRegion`, `zeroMeasure_dyadicAnnulus`, `annulusCount_eq_sum`
The first two: `zeroMeasure_apply` with `measurableSet_dyadicRegion`/`measurableSet_dyadicAnnulus`
(`dyadicCount`, `annulusCount` unfold to the `encard`). The third: `μ(A_k) = μ(⋃_{j∈Icc} T_{kj}) =
∑_j μ(T_{kj})` (`dyadicAnnulus_eq_biUnion`, `measure_biUnion_finset` with `disjoint_dyadicRegion` and
measurability), then cancel `ofReal(2π) ∉ {0, ∞}` (`ENNReal.mul_right_inj`, `Finset.mul_sum`).

### 5.3 `dyadicCondition_iff_zeroMeasure` (`0 ≤ p`)
`(ofReal(2π) n)^p = ofReal(2π)^p n^p` (`ENNReal.mul_rpow_of_nonneg`), `c = ofReal(2π)^p ∈ (0, ∞)`
(`ENNReal.rpow_pos`, `ENNReal.rpow_ne_top_of_nonneg`); the dyadic series for `μ` is `c` times the series in
(6) (`Finset.mul_sum`, `ENNReal.tsum_mul_left`, `mul_left_comm`); `c * S < ∞ ↔ S < ∞`
(`ENNReal.mul_lt_top_iff` / `ENNReal.mul_ne_top`, `ENNReal.lt_top_of_mul_ne_top_right`).

### 5.4 `dyadicCondition_of_memA` (`1 ≤ p`)
`u = log‖f‖`, `hu = ha.isWeakLaplacian_log_norm`, `hμ = zeroMeasure_lt_top ha.finite_norm_le`,
`T := theorem3_1 (E := ℂ) (by rw [Complex.finrank_real_complex]) isC2Domain_disc hμ hp`.
`(T.out 0 4).1 ⟨u, hf.2.2, hu⟩ (1/2) ⟨by norm_num, by norm_num⟩ : ∫⁻_𝔻 (μ*_{1/2})^p < ∞`;
`(dyadic_iff ⟨…⟩ hp hμ).1` gives the dyadic series for `μ`; 5.3.

### 5.5 `exists_memA_of_dyadicCondition` (`1 ≤ p`, `ha`, `hfin`)
`hμ = zeroMeasure_lt_top hfin`; 5.3 and `(dyadic_iff (λ := 1/2) … hp hμ).2` give `∫(μ*_{1/2})^p < ∞`;
`(T.out 2 0).1 ⟨1/2, …, this⟩` gives `u ∈ L^p(𝔻)` with `Δu = μ`; `exists_isZeroSeqOf_log_norm_ae_eq
ha hfin hu.2` gives `f` with `IsZeroSeqOf f a` and `log‖f‖ = u` a.e.; `MemA p f = ⟨hf.1, hf.2.1,
hu.1.ae_eq hae.symm⟩` (`MemLp.ae_eq`, `Filter.EventuallyEq` from the `∀ᵐ` statement).

### 5.6 `BrOC.theorem5_1_A`
`⟨fun ⟨f, hf, h⟩ ↦ dyadicCondition_of_memA hp hf h, exists_memA_of_dyadicCondition hp ha hfin⟩`.

## 6. `Zeros/Theorem51.lean` §3–§4 — `𝒲_p`

### 6.1a `exists_annulusCount_le` (Jensen on one annulus)
`m`, `C` from `exists_jensen ha`; `D = m log 2 + |C| ≥ 0`. For `R ∈ (0,1)`,
`⨍_{|z|=R} log|f| ≤ ⨍_{|z|=R} log⁺|f| = I_f(R)/(2π)` (`Real.circleAverage_mono` with
`MeromorphicOn.circleIntegrable_log_norm`, `MeromorphicOn.circleIntegrable_posLog_norm`, `log x ≤ log⁺ x` by `le_max_right`
(`Real.posLog_def`); `Real.circleAverage_def`, `circleMap`, `zero_add` to match `f (↑R * exp (↑t * I))`).
Fix `k`; `s_k = {i | a i ∈ A_k}` (finite: `⊆ {i | ‖a i‖ ≤ 1 − 2^{−k−1}}`, `ha.finite_norm_le`), so
`N_k = #s_k`. For `R ∈ I_k = Ico (1 − 2^{−k−2}) (1 − 2^{−k−3})` and `i ∈ s_k`: `0 < ‖a i‖ ≤ 1 − 2^{−k−1} < R`,
and with `x = 2^{−k−2} ≤ 1/4`: `log(R/‖a i‖) ≥ log((1 − x)/(1 − 2x)) ≥ log(1 + x) ≥ x/(1 + x) ≥ x/2 = 2^{−k−3}`
(`Real.log_le_log`, `Real.one_sub_inv_le_log_of_pos`). Since `R ≥ 1/2`, `−m log R ≤ m log 2`. Hence
`2^{−k−3}N_k ≤ I_f(R)/(2π) + D`, i.e. `2^{−k}N_k ≤ 8(I_f(R)/(2π) + D)` for all `R ∈ I_k`; in ENNReal
(`ENNReal.ofReal_le_ofReal`, `annulusCount = (N_k : ℝ≥0∞)` via `Set.Finite.encard_eq_coe_toFinset_card`,
`ENNReal.ofReal_mul`, `ENNReal.ofReal_pow`) this is the statement.

### 6.1 `radialCondition_of_memW` (`0 ≤ p`; necessity of (7))
`D` from 6.1a. Raising to `p ≥ 0`:
`(2⁻¹^k N_k)^p ≤ 8^p 2^p (ofReal((2π)⁻¹)^p ofReal(I_f(R))^p + ofReal(D)^p)` (`ENNReal.rpow_le_rpow`,
`(a+b)^p ≤ 2^p(a^p+b^p)`). Integrate over `I_k` (`volume I_k = ofReal(2^{−k−3})`; `lintegral_mono` and
`setLIntegral_const` — no measurability needed for `lintegral_mono`), sum over `k` (the `I_k` are
pairwise disjoint subsets of `Ioo 0 1`: `lintegral_iUnion` and `lintegral_mono_set`):
`∑_k 2^{−k−3}(2^{−k}N_k)^p ≤ 16^p(ofReal((2π)⁻¹)^p ∫⁻_{(0,1)} ofReal(I_f)^p + ofReal(D)^p) < ∞` (`hf.2.2`).
Finally `(2⁻¹^k)^{p+1}N_k^p = 2⁻¹^k (2⁻¹^k N_k)^p` (`ENNReal.rpow_add` with base `≠ 0, ≠ ∞`,
`ENNReal.rpow_one`, `ENNReal.mul_rpow_of_nonneg`).

### 6.2 `discKernel_le_poisson` (`z, ζ ∈ 𝔻`)
`D = ‖1 − ζ̄z‖ > 0` (`OC.norm_one_sub_conj_mul_pos`). If `ζ ≠ z`: `t = (1 − |ζ|²)(1 − |z|²)/D² ∈ [0, 1)` and
`‖ζ − z‖²/D² = 1 − t > 0` (`OC.norm_one_sub_conj_mul_sq_sub`), so the first two terms of `4πK` are
`log(1 − t) + t ≤ 0` (`Real.log_le_sub_one_of_pos`), and the third is `|z|²((1−|ζ|²)/D)² ≤ (1−|ζ|²)²/D²`;
hence `K ≤ (4π)⁻¹(1 − |ζ|²)²/D² ≤ (2π)⁻¹(1 − |ζ|²)²/D²`. If `ζ = z`: `D = 1 − |z|²`
(`OC.norm_one_sub_conj_mul_self`), `K(z, z) = (4π)⁻¹(log 0 + 1 + |z|²) = (4π)⁻¹(1 + |z|²) ≤ (2π)⁻¹ =
(2π)⁻¹(1 − |z|²)²/D²` (`Real.log_zero`, `div_self`).

### 6.3 `lintegral_circle_inv_normSq` (`ζ ∈ 𝔻`, `|r| ≤ 1`)
`G(z) = Re((1 + ζ̄z)/(1 − ζ̄z))` is harmonic on `{z | 1 − ζ̄z ≠ 0}` (as in M12 §1.2:
`harmonicOnNhd_poissonPart ζ` divided by `1 − |ζ|² > 0`, or directly `AnalyticAt.harmonicAt_re`), which
contains `closedBall 0 |r|` (`‖ζ̄z‖ ≤ ‖ζ‖|r| < 1`, `OC.one_sub_conj_mul_ne_zero`). `InnerProductSpace.HarmonicOnNhd.circleAverage_eq`:
`⨍_{|z|=|r|} G = G(0) = 1`. On the circle `|z| = |r|`, `G(z) = (1 − r²|ζ|²)/‖1 − ζ̄z‖²` (the identity
`Re((1 + w)/(1 − w)) = (1 − |w|²)/|1 − w|²`, M12 §1.1). Hence
`⨍ ‖1 − ζ̄z‖⁻² = (1 − r²|ζ|²)⁻¹` (`Real.circleAverage_congr_sphere`, `Real.circleAverage_smul`/const mul),
`∫₀^{2π} ‖1 − ζ̄ circleMap 0 r t‖⁻² dt = 2π/(1 − r²|ζ|²)` (`Real.circleAverage_def`), and the lintegral of the
continuous nonnegative integrand over `Ioc 0 (2π)` is `ofReal` of it (`ofReal_integral_eq_lintegral_ofReal`,
`intervalIntegral.integral_of_le`).

### 6.4 `ofReal_discSolution_le` (`z ∈ 𝔻`)
`ofReal(𝕂[μ](z)) ≤ ∫⁻_𝔻 ofReal(K(z, ζ)) dμ` (1.7 for `μ.restrict disc`) `≤ ∫⁻_𝔻 ofReal((2π)⁻¹(…)) dμ`
(6.2 on `𝔻`; `setLIntegral_mono'`) `= ofReal((2π)⁻¹)∫⁻_𝔻 ofReal(…) dμ` (`ENNReal.ofReal_mul`,
`lintegral_const_mul'`).

### 6.5 `lintegral_circle_discSolution_le` (`SFinite μ`, `|r| < 1`)
`circleMap 0 r t ∈ 𝔻`. By 6.4 and Tonelli (`lintegral_lintegral_swap`; the integrand
`(t, ζ) ↦ ofReal((1 − ‖ζ‖²)²/‖1 − ζ̄ circleMap 0 r t‖²)` is measurable (`Measurable.ennreal_ofReal`,
`continuous_circleMap`, `fun_prop`/`measurability`); `μ.restrict disc` is s-finite):
`∫⁻_t ofReal(𝕂[μ]) ≤ ofReal((2π)⁻¹)∫⁻_{ζ ∈ 𝔻} ofReal((1 − |ζ|²)²) ∫⁻_t ofReal(‖1 − ζ̄ circleMap 0 r t‖⁻²) dμ`
(`ENNReal.ofReal_mul`, `div_eq_mul_inv`, `lintegral_const_mul`) `= ∫⁻_𝔻 ofReal((1 − |ζ|²)²/(1 − r²|ζ|²)) dμ`
(6.3 with `|r| ≤ 1`; `ENNReal.ofReal_mul`, `(2π)⁻¹ · 2π = 1`).

### 6.6 `lintegral_one_sub_sq_zeroMeasure_lt_top_iff` (`{i | a i = 0}` finite)
`∫⁻_𝔻 ofReal((1 − |ζ|²)²) dμ = ofReal(2π)∑'_i 1_𝔻(a_i) ofReal((1 − |a_i|²)²)` (`lintegral_indicator`,
`lintegral_zeroMeasure` applied to `disc.indicator …`, no measurability needed). Regroup by 4.3a:
`= ofReal(2π)(#{a_i = 0} + ∑'_k ∑'_i 1_{A_k}(a_i) ofReal((1 − |a_i|²)²))`. On `A_k`,
`2^{−2k−2} ≤ δ² ≤ (1 − t²)² ≤ 4δ² < 4·2^{−2k}`; `tsum_indicator_dyadicAnnulus_le` and
`le_tsum_indicator_dyadicAnnulus`. So the integral is finite iff `∑ 4^{−k}N_k < ∞`, which is
`RadialCondition 1 a` (`(2⁻¹^k)^{(1:ℝ)+1} = 2⁻¹^(2k)`, `ENNReal.rpow_one`, `ENNReal.rpow_natCast`).

### 6.7 `radialCondition_one_of_radialCondition` (`1 ≤ p`)
`x ≤ 1 + x^p` for `x ∈ [0, ∞]`, `p ≥ 1` (cases `x ≤ 1`, `x ≥ 1`: `ENNReal.rpow_le_rpow_of_exponent_ge`/`le`),
so `4^{−k}N_k = 2^{−k}(2^{−k}N_k) ≤ 2^{−k} + 2^{−k}(2^{−k}N_k)^p = 2^{−k} + 2^{−k(p+1)}N_k^p`; sum
(`ENNReal.tsum_add`, `ENNReal.tsum_geometric`).

### 6.8a `lintegral_circle_discSolution_le_dyadic` (`ha`, `hfin`, `r ∈ Ico_m`)
`ι` is countable (5.1), so `μ` is s-finite (`Measure.sum` of finite measures over a countable type;
`haveI := countable_of_finite_norm_le ha hfin`). `|r| < 1` (`0 ≤ 1 − 2^{−m} ≤ r < 1`). By 6.5,
`∫⁻_t ofReal(𝕂[μ](re^{it})) ≤ ∫⁻_𝔻 ofReal((1 − |ζ|²)²/(1 − r²|ζ|²)) dμ = ofReal(2π)∑'_i 1_𝔻(a_i) ofReal(…)`
(`lintegral_indicator`, `lintegral_zeroMeasure` applied to `disc.indicator …`, no measurability needed), and 4.3 bounds the
series by `J_m = n₀ + 4S1_m + 8S2_m` (`gcongr`).

### 6.8 `lintegral_circle_discSolution_rpow_lt_top` (`1 < p`, `ha`, `hfin`, (7))
`n₀ = encard {i | a i = 0} < ∞` (`hfin 0`). For `r ∈ (0,1)` choose `m` with
`r ∈ Ico(1 − 2^{−m}, 1 − 2^{−m−1})`. By 6.8a, `∫⁻_t ofReal(𝕂[μ](re^{it})) ≤ ofReal(2π) J_m`,
`S1_m = ∑_{k<m} x_k`, `S2_m = ∑'_{k'} 2^{−k'}x_{m+k'}`. `Ioo 0 1 ⊆ ⋃_m Ico_m` (`exists_mem_dyadicAnnulus`-type
choice of `m`: the `Ico_m` partition `[0, 1)`), so by `lintegral_mono_set`, `lintegral_iUnion_le` and
`volume Ico_m = 2^{−m−1}`:
`∫⁻_{(0,1)} (…)^p ≤ ∑_m 2^{−m−1} ofReal(2π)^p J_m^p ≤ 2^{−1}ofReal(2π)^p 3^{p−1}∑_m 2^{−m}(n₀^p + 4^pS1_m^p + 8^pS2_m^p)`
(`ENNReal.rpow_sum_le_const_mul_sum_rpow` on three terms). `∑_m 2^{−m}n₀^p = 2n₀^p < ∞`; 4.1, 4.2 bound the
other two by `C ∑_k 2^{−k}x_k^p = C ∑_k (2⁻¹^k)^{p+1}N_k^p < ∞` (as in 6.1).

### 6.9 `exists_memW_of_radialCondition` (`1 < p`, `ha`, `hfin`, (7))
6.7 and 6.6 (`hfin 0`) give `∫⁻_𝔻 ofReal((1 − |ζ|²)²) dμ < ∞`; `u = 𝕂[μ]` satisfies `Δu = μ`
(`Disc.isWeakLaplacian_discSolution`, M12). 3.10 gives `f` with `IsZeroSeqOf f a`, `log‖f‖ = u` a.e. on `𝔻`.
`MemW p f`: `hf.1`, `hf.2.1`, and by 1.6 (with `P z := log‖f z‖ = u z`), for a.e. `r ∈ (0,1)`:
`ofReal(I_f(r)) = ∫⁻_{(0,2π]} ofReal(log⁺‖f(circleMap 0 r t)‖)` (1.7′) = ∫⁻_t ofReal(log‖f(…)‖)`
(`ENNReal.ofReal (log⁺ x) = ENNReal.ofReal (log x)`: `posLog = max 0 log`, cases on the sign)
`= ∫⁻_t ofReal(u(circleMap 0 r t))` (`lintegral_congr_ae`). So the `MemW` integrand is a.e. bounded by
`(∫⁻_t ofReal(𝕂[μ](re^{it})))^p` (`lintegral_mono_ae`), finite by 6.8.

### 6.10 `dyadicCondition_one_iff_radialCondition_one`
Termwise equal series: `∑_j n_{kj}^{(1:ℝ)} = N_k` (`ENNReal.rpow_one`, `annulusCount_eq_sum`) and
`2⁻¹^(2k) = (2⁻¹^k)^{(1:ℝ)+1}` (`one_add_one_eq_two`, `ENNReal.rpow_two`/`rpow_natCast`, `pow_mul`).

### 6.11 `BrOC.theorem5_1_W`
(⇒) `radialCondition_of_memW (by linarith)`. (⇐) If `p = 1`: 6.10, `theorem5_1_A` at `p = 1` gives `f ∈ 𝒜_1`,
and `MemA.memB`, `MemB.memW le_rfl`. If `p > 1`: 6.9.

## 7. `Zeros/Theorem51.lean` §5 — the remarks on p. 588

### 7.1 `annulusCount_rpow_le` (`1 ≤ p`)
`N_k = ∑_{j∈Icc 1 2^k} n_{kj}` (5.2); `ENNReal.rpow_sum_le_const_mul_sum_rpow hp` with
`#Icc 1 2^k = 2^k` (`Nat.card_Icc`); multiply by `(2⁻¹^k)^{p−1}`: `(2^k)^{p−1}(2⁻¹^k)^{p−1} = 1`
(`ENNReal.mul_rpow_of_nonneg` with `p − 1 ≥ 0`, `ENNReal.mul_inv_cancel`, `ENNReal.one_rpow`).

### 7.2 `radialCondition_of_dyadicCondition` (`1 ≤ p`)
`(2⁻¹^k)^{p+1} = (2⁻¹^k)^2 (2⁻¹^k)^{p−1}` (`ENNReal.rpow_add`, base `≠ 0, ≠ ∞`; `p + 1 = 2 + (p − 1)`), so
the `k`-th term of (7) is `4^{−k}·N_k^p(2⁻¹^k)^{p−1} ≤ 4^{−k}∑_j n_{kj}^p` (7.1); `ENNReal.tsum_le_tsum`.

### 7.3 `dyadicCount_eq_of_rpow_eq` (`1 < p`, `N_k < ∞`, equality)
All `n_{kj} ≤ N_k < ∞` (5.2), so put `y_j = (n_{kj}).toReal ≥ 0`, `Y = ∑ y_j = N_k.toReal`. The equality,
after `toReal` (all terms finite), reads `Y^p 2^{−k(p−1)} = ∑ y_j^p`, i.e. with weights `w_j = 2^{−k}`
(`∑_{j∈Icc} w_j = 1`): `(∑ w_j y_j)^p = ∑ w_j y_j^p` (multiply by `2^{−k}`). `strictConvexOn_rpow hp`
on `Ici 0` and `StrictConvexOn.map_sum_eq_iff_of_pos` give `y_j = ∑ w_i y_i = Y/2^k` for all `j`; back to
ENNReal: `n_{kj} · 2^k = N_k` (`ENNReal.ofReal_toReal`, finiteness).

### 7.4 `dyadicCondition_iff_radialCondition_of_uniform` (`0 ≤ p`)
`n_{kj} = N_k/2^k` (`ENNReal.eq_div_iff`, `2^k ∉ {0, ∞}`), so `∑_j n_{kj}^p = 2^k N_k^p (2⁻¹^k)^p`
(`Finset.sum_const`, `Nat.card_Icc`, `ENNReal.div_eq_inv_mul`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.inv_pow`)
and `4^{−k}·2^k·(2⁻¹^k)^p = (2⁻¹^k)^{p+1}` (`ENNReal.rpow_add`, `rpow_natCast`). The series are termwise equal.

### 7.5 `radialCondition_norm_iff`, `radialCondition_radii_of_memB` (`1 ≤ p`)
`annulusCount (fun i ↦ ((‖a i‖ : ℝ) : ℂ)) k = annulusCount a k` because `dyadicAnnulus` only depends on
`‖·‖` and `‖((‖a i‖ : ℝ) : ℂ)‖ = ‖a i‖` (`Complex.norm_real`, `Real.norm_eq_abs`, `abs_norm`). Then
`radialCondition_radii_of_memB`: `(radialCondition_norm_iff p a).2 (radialCondition_of_memW (by linarith)
(hf.memW hp) ha)`. (For `𝒜_p` compose with `MemA.memB`.)

---

## 8. Lean statements

(Verbatim from the scaffold, proofs omitted.)

### `BrunaOrtegaCerda/Zeros/Jensen.lean`

```lean
open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology

noncomputable section

namespace BrOC

variable {ι : Type*} {f : ℂ → ℂ} {a : ι → ℂ}

/-! ## §1 Zero sequences -/

theorem IsZeroSeqOf.analyticOnNhd (h : IsZeroSeqOf f a) : AnalyticOnNhd ℂ f disc

/-- The order of vanishing of `f` is finite at every point of `𝔻` (`f ≢ 0`, `𝔻` connected). -/
theorem IsZeroSeqOf.analyticOrderAt_ne_top (h : IsZeroSeqOf f a) {z : ℂ} (hz : z ∈ disc) :
    analyticOrderAt f z ≠ ⊤

theorem IsZeroSeqOf.finite_setOf_eq (h : IsZeroSeqOf f a) {z : ℂ} (hz : z ∈ disc) :
    {i | a i = z}.Finite

/-- A zero sequence has finitely many terms in every disc `|z| ≤ r < 1`. -/
theorem IsZeroSeqOf.finite_norm_le (h : IsZeroSeqOf f a) : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite

namespace Zeros

/-! ## §2 Jensen's formula -/

/-- **Jensen, lower bound.** For `f` holomorphic on `𝔻`, `f ≢ 0`, there are `m ∈ ℕ` (the order
of `f` at `0`) and `C ∈ ℝ` (`log` of the trailing coefficient) with
`m log R + C ≤ ⨍_{|z| = R} log |f|` for `0 < R < 1`. -/
theorem exists_circleAverage_log_norm_ge (hf : DifferentiableOn ℂ f disc)
    (hz : ∃ z ∈ disc, f z ≠ 0) :
    ∃ m : ℕ, ∃ C : ℝ, ∀ R ∈ Ioo (0 : ℝ) 1,
      m * Real.log R + C ≤ Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R

/-- **Jensen, counting form.** If `a` is the zero sequence of `f`, there are `m ∈ ℕ` and `C ∈ ℝ`
with `∑_{i ∈ s} log (R/|a_i|) + m log R + C ≤ ⨍_{|z| = R} log |f|` for `0 < R < 1` and every
finite set `s` of indices with `0 < |a_i| ≤ R`. -/
theorem exists_jensen (h : IsZeroSeqOf f a) :
    ∃ m : ℕ, ∃ C : ℝ, ∀ R ∈ Ioo (0 : ℝ) 1, ∀ s : Finset ι,
      (∀ i ∈ s, 0 < ‖a i‖ ∧ ‖a i‖ ≤ R) →
        ∑ i ∈ s, Real.log (R / ‖a i‖) + m * Real.log R + C ≤
          Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R

/-! ## §3 Circles -/

/-- `∫_𝔻 g ≤ ∫₀¹ ∫_{(0, 2π]} g(r e^{it}) dt dr` (polar coordinates, `r ≤ 1`). -/
theorem lintegral_disc_le_lintegral_circle {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in disc, g z ≤
      ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ t in Ioc 0 (2 * Real.pi), g (circleMap 0 r t)

/-- An a.e. property on `𝔻` holds, for a.e. `r ∈ (0, 1)`, at `r e^{it}` for a.e. `t ∈ (0, 2π]`. -/
theorem ae_circle_of_ae_disc {P : ℂ → Prop} (h : ∀ᵐ z ∂(volume.restrict disc), P z) :
    ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∀ᵐ t ∂(volume.restrict (Ioc 0 (2 * Real.pi))), P (circleMap 0 r t)

/-- **Circle bridge**: for `g ≥ 0` on the circle `|z| = |r|`, circle integrable,
`ofReal (∫₀^{2π} g(r e^{it}) dt) = ∫⁻_{(0, 2π]} ofReal (g(r e^{it})) dt` (the form of `MemW`). -/
theorem ofReal_intervalIntegral_eq_lintegral_circle {g : ℂ → ℝ} {r : ℝ}
    (hg : CircleIntegrable g 0 r) (hg0 : ∀ z ∈ sphere (0 : ℂ) |r|, 0 ≤ g z) :
    ENNReal.ofReal (∫ t in (0 : ℝ)..2 * Real.pi, g (r * exp (t * I))) =
      ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (g (circleMap 0 r t))

/-- `ofReal (∫ f) ≤ ∫⁻ ofReal f` for any real `f` (the Bochner integral is `0` if `f` is not
integrable). -/
theorem ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : α → ℝ) : ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ

end Zeros

end BrOC
```

### `BrunaOrtegaCerda/Zeros/Classes.lean`

```lean
open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology

noncomputable section

namespace BrOC

variable {p : ℝ} {f : ℂ → ℂ}

/-- `𝒜_p ⊂ ℬ_p`. -/
theorem MemA.memB (h : MemA p f) : MemB p f

/-- `ℬ_p ⊂ 𝒲_p` for `p ≥ 1`. -/
theorem MemB.memW (hp : 1 ≤ p) (h : MemB p f) : MemW p f

/-- `𝒲_p ⊂ 𝒲_1` for `p ≥ 1` (Hölder on `(0, 1)`). -/
theorem MemW.memW_one (hp : 1 ≤ p) (h : MemW p f) : MemW 1 f

/-- **`log⁺ |f|` can be replaced by `|log |f||` in the definition of `𝒲_p`** (p. 586). -/
theorem memW_iff_abs_log (hp : 0 ≤ p) :
    MemW p f ↔ DifferentiableOn ℂ f disc ∧ (∃ z ∈ disc, f z ≠ 0) ∧
      ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (∫ t in (0 : ℝ)..2 * Real.pi, |Real.log ‖f (r * exp (t * I))‖|) ^ p < ∞

/-- `𝒲_1 ⊂ 𝒜_1`. -/
theorem MemW.memA_one (h : MemW 1 f) : MemA 1 f

/-- **`𝒜_1 = 𝒲_1`** (p. 586). -/
theorem memA_one_iff_memW_one : MemA 1 f ↔ MemW 1 f

end BrOC
```

### `BrunaOrtegaCerda/Zeros/LogModulus.lean`

```lean
open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian

noncomputable section

namespace BrOC

variable {ι : Type*}

/-- The measure `μ = 2π ∑_i δ_{a_i}` of §5. -/
def zeroMeasure (a : ι → ℂ) : Measure ℂ :=
  Measure.sum fun i ↦ ENNReal.ofReal (2 * Real.pi) • Measure.dirac (a i)

/-- The multiplicity `#{i : a_i = z}` of `z` in the sequence `a` (`0` if infinite). -/
def zeroCount (a : ι → ℂ) (z : ℂ) : ℕ :=
  {i | a i = z}.ncard

namespace Zeros

/-! ## §1 The measure `2π ∑ δ_{a_i}` -/

theorem zeroMeasure_apply (a : ι → ℂ) {s : Set ℂ} (hs : MeasurableSet s) :
    zeroMeasure a s = ENNReal.ofReal (2 * Real.pi) * ({i | a i ∈ s}.encard : ℝ≥0∞)

theorem lintegral_zeroMeasure (a : ι → ℂ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, g z ∂(zeroMeasure a) = ENNReal.ofReal (2 * Real.pi) * ∑' i, g (a i)

/-- `2π ∑ δ_{a_i}` is finite on compact subsets of `𝔻` when `a` has finitely many terms in each
disc `|z| ≤ r < 1`. -/
theorem zeroMeasure_lt_top {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → zeroMeasure a K < ∞

theorem zeroMeasure_compl_disc {a : ι → ℂ} (ha : ∀ i, a i ∈ disc) : zeroMeasure a discᶜ = 0

/-- `∫ Φ d(2π ∑ δ_{a_i}) = 2π ∑_{i ∈ F} Φ(a_i)` for a test function `Φ` on `𝔻` and any finite `F`
containing the indices with `a_i ∈ tsupport Φ` (`Φ` is integrable because only the finitely many
terms `i ∈ F` see it). -/
theorem integral_zeroMeasure_eq_sum {a : ι → ℂ} {Φ : ℂ → ℝ} (hΦ : IsTestFunction disc Φ)
    {F : Finset ι} (hF : ∀ i, a i ∈ tsupport Φ → i ∈ F) :
    ∫ z, Φ z ∂(zeroMeasure a) = 2 * Real.pi * ∑ i ∈ F, Φ (a i)

/-- `∫ Φ d(2π ∑ δ_{a_i}) = 2π ∑ᶠ_z #{i : a_i = z} Φ(z)` (the form of `OC.IsWeakLogModulus`). -/
theorem integral_zeroMeasure_eq_finsum {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite)
    {Φ : ℂ → ℝ} (hΦ : IsTestFunction disc Φ) :
    ∫ z, Φ z ∂(zeroMeasure a) = 2 * Real.pi * ∑ᶠ z, (zeroCount a z : ℝ) * Φ z

/-- The points of a sequence with finitely many terms in each disc `|z| ≤ r < 1` form a Lebesgue
null set in `𝔻`. -/
theorem volume_range_inter_disc {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) :
    volume (range a ∩ disc) = 0

/-! ## §2 `Δ log |f| = 2π ∑ δ_{a_i}` -/

/-- **Local factorization.** If `a` is the zero sequence of `f` and `R < 1`, then on `D(0, R)`,
`log |f| = ∑_{u ∈ F} #{i : a_i = u} log |z − u| + log |g|` a.e., with `F` finite and `g`
holomorphic and zero-free on `D(0, R)`. -/
theorem exists_log_norm_ae_eq_ball {f : ℂ → ℂ} {a : ι → ℂ} (hf : IsZeroSeqOf f a) {R : ℝ}
    (hR : R < 1) :
    ∃ F : Finset ℂ, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 R) ∧ (∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) ∧
      ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) R)),
        Real.log ‖f z‖ = ∑ u ∈ F, (zeroCount a u : ℝ) * Real.log ‖z - u‖ + Real.log ‖g z‖

end Zeros

/-- **`Δ log |f| = 2π ∑ δ_{a_i}`** weakly on `𝔻` when `a` is the zero sequence of `f`. -/
theorem IsZeroSeqOf.isWeakLaplacian_log_norm {f : ℂ → ℂ} {a : ι → ℂ} (hf : IsZeroSeqOf f a) :
    IsWeakLaplacian disc (fun z ↦ Real.log ‖f z‖) (zeroMeasure a)

namespace Zeros

/-! ## §3 The converse -/

/-- **Weyl on `|z| < r`.** On `D(0, r)`, `r < 1`, `v − ∑_{|a_i| ≤ r} log |z − a_i|` is a.e. a
harmonic function. -/
theorem exists_harmonicOnNhd_ae_eq {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite)
    {v : ℂ → ℝ} (hv : IsWeakLaplacian disc v (zeroMeasure a)) {r : ℝ} (hr : r < 1) {F : Finset ι}
    (hF : ∀ i, i ∈ F ↔ ‖a i‖ ≤ r) :
    ∃ h : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd h (ball 0 r) ∧
      ∀ᵐ z ∂(volume.restrict (ball 0 r)), v z = h z + ∑ i ∈ F, Real.log ‖z - a i‖

/-- Two local representatives `h + ∑ log |· − a_i|` of the same `v` agree off the points `a_i`. -/
theorem eqOn_harmonic_add_sum_log {a : ι → ℂ} {v h₁ h₂ : ℂ → ℝ} {r : ℝ} {F G : Finset ι}
    (hh₁ : InnerProductSpace.HarmonicOnNhd h₁ (ball 0 r))
    (hh₂ : InnerProductSpace.HarmonicOnNhd h₂ (ball 0 r))
    (hv₁ : ∀ᵐ z ∂(volume.restrict (ball 0 r)), v z = h₁ z + ∑ i ∈ F, Real.log ‖z - a i‖)
    (hv₂ : ∀ᵐ z ∂(volume.restrict (ball 0 r)), v z = h₂ z + ∑ i ∈ G, Real.log ‖z - a i‖) :
    EqOn (fun z ↦ h₁ z + ∑ i ∈ F, Real.log ‖z - a i‖)
      (fun z ↦ h₂ z + ∑ i ∈ G, Real.log ‖z - a i‖) (ball 0 r \ range a)

/-- **A representative of `v` continuous off the points `a_i`** (gluing the local representatives
of `exists_harmonicOnNhd_ae_eq`). -/
theorem exists_continuousOn_ae_eq {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite)
    {v : ℂ → ℝ} (hv : IsWeakLaplacian disc v (zeroMeasure a)) :
    ∃ w : ℂ → ℝ, w =ᵐ[volume.restrict disc] v ∧ ContinuousOn w (disc \ range a)

end Zeros

/-- **The converse** (p. 586): if `Δv = 2π ∑ δ_{a_i}` weakly on `𝔻` (in particular
`v ∈ L¹_loc(𝔻)`), where `a_i ∈ 𝔻` has no accumulation point in `𝔻`, then `v = log |g|` a.e. on `𝔻`
for a holomorphic `g` whose zero sequence is `a`. -/
theorem exists_isZeroSeqOf_log_norm_ae_eq {a : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) {v : ℂ → ℝ}
    (hv : IsWeakLaplacian disc v (zeroMeasure a)) :
    ∃ g : ℂ → ℂ, IsZeroSeqOf g a ∧ ∀ᵐ z ∂(volume.restrict disc), Real.log ‖g z‖ = v z

end BrOC
```

### `BrunaOrtegaCerda/Zeros/Hardy.lean`

```lean
open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology

noncomputable section

namespace BrOC

namespace Zeros

/-! ## §1 A weighted power-mean inequality -/

/-- **Weighted power mean** (Hölder): for `p ≥ 1`, weights `b_i ∈ (0, ∞)` with `∑ b_i ≤ B`,
`(∑ y_i)^p ≤ B^{p−1} ∑ b_i^{1−p} y_i^p`. -/
theorem rpow_sum_le_mul_sum {κ : Type*} {p : ℝ} (hp : 1 ≤ p) (s : Finset κ) (b y : κ → ℝ≥0∞)
    (hb0 : ∀ i ∈ s, b i ≠ 0) (hbtop : ∀ i ∈ s, b i ≠ ⊤) {B : ℝ≥0∞} (hB : ∑ i ∈ s, b i ≤ B) :
    (∑ i ∈ s, y i) ^ p ≤ B ^ (p - 1) * ∑ i ∈ s, b i ^ (1 - p) * y i ^ p

/-- The same for series over `ℕ`. -/
theorem rpow_tsum_le_mul_tsum {p : ℝ} (hp : 1 ≤ p) (b y : ℕ → ℝ≥0∞) (hb0 : ∀ i, b i ≠ 0)
    (hbtop : ∀ i, b i ≠ ⊤) {B : ℝ≥0∞} (hB : ∑' i, b i ≤ B) :
    (∑' i, y i) ^ p ≤ B ^ (p - 1) * ∑' i, b i ^ (1 - p) * y i ^ p

/-! ## §2 Discrete Hardy inequalities -/

/-- **Discrete Hardy inequality, first form** (`p ≥ 1`). -/
theorem hardy_left {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ → ℝ≥0∞,
      ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m * (∑ k ∈ Finset.range m, x k) ^ p ≤
        ENNReal.ofReal C * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x k ^ p

/-- **Discrete Hardy inequality, second form** (`p > 1`; the dyadic averaging operator). -/
theorem hardy_right {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ → ℝ≥0∞,
      ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m * (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x (m + k)) ^ p ≤
        ENNReal.ofReal C * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * x k ^ p

/-! ## §3 Regrouping by dyadic annuli -/

/-- **Regrouping** a sum over a sequence by the dyadic annuli (for `h` vanishing off `𝔻`):
`∑_i h(a_i) = #{i : a_i = 0} h(0) + ∑_k ∑_i 1_{A_k}(a_i) h(a_i)`. -/
theorem tsum_eq_add_tsum_dyadicAnnulus {ι : Type*} (a : ι → ℂ) {h : ℂ → ℝ≥0∞}
    (hout : ∀ ζ ∉ disc, h ζ = 0) :
    ∑' i, h (a i) = ({i | a i = 0}.encard : ℝ≥0∞) * h 0 +
      ∑' k : ℕ, ∑' i, (dyadicAnnulus k).indicator h (a i)

theorem tsum_indicator_dyadicAnnulus_le {ι : Type*} (a : ι → ℂ) (k : ℕ) {h : ℂ → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : ∀ ζ ∈ dyadicAnnulus k, h ζ ≤ c) :
    ∑' i, (dyadicAnnulus k).indicator h (a i) ≤ c * annulusCount a k

theorem le_tsum_indicator_dyadicAnnulus {ι : Type*} (a : ι → ℂ) (k : ℕ) {h : ℂ → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : ∀ ζ ∈ dyadicAnnulus k, c ≤ h ζ) :
    c * annulusCount a k ≤ ∑' i, (dyadicAnnulus k).indicator h (a i)

/-- **Dyadic discretization.** For `r ∈ [1 − 2^{−m}, 1 − 2^{−m−1})`,
`∑_{a_i ∈ 𝔻} (1 − |a_i|²)²/(1 − r²|a_i|²) ≤ #{i : a_i = 0} + 4 ∑_{k<m} 2^{−k} N_k
  + 8 ∑_{k'} 2^{−k'} (2^{−(m+k')} N_{m+k'})`. -/
theorem tsum_kernel_le_dyadic {ι : Type*} (a : ι → ℂ) {m : ℕ} {r : ℝ}
    (hr : r ∈ Ico (1 - (2 : ℝ)⁻¹ ^ m) (1 - (2 : ℝ)⁻¹ ^ (m + 1))) :
    ∑' i, disc.indicator (fun ζ ↦ ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / (1 - r ^ 2 * ‖ζ‖ ^ 2)))
        (a i) ≤
      ({i | a i = 0}.encard : ℝ≥0∞) +
        4 * ∑ k ∈ Finset.range m, (2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k +
        8 * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * ((2 : ℝ≥0∞)⁻¹ ^ (m + k) * annulusCount a (m + k))

end Zeros

end BrOC
```

### `BrunaOrtegaCerda/Zeros/Theorem51.lean`

```lean
open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology ComplexConjugate

noncomputable section

namespace BrOC

namespace Zeros

variable {ι : Type*}

/-! ## §1 Counting functions and `μ = 2π ∑ δ_{a_i}` -/

/-- A sequence in `𝔻` with finitely many terms in each disc `|z| ≤ r < 1` has a countable index
type. -/
theorem countable_of_finite_norm_le {a : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) : Countable ι

/-- `μ(T_{kj}) = 2π n_{kj}`. -/
theorem zeroMeasure_dyadicRegion (a : ι → ℂ) (k j : ℕ) :
    zeroMeasure a (dyadicRegion k j) = ENNReal.ofReal (2 * Real.pi) * dyadicCount a k j

/-- `μ(A_k) = 2π N_k`. -/
theorem zeroMeasure_dyadicAnnulus (a : ι → ℂ) (k : ℕ) :
    zeroMeasure a (dyadicAnnulus k) = ENNReal.ofReal (2 * Real.pi) * annulusCount a k

/-- `N_k = ∑_{j=1}^{2^k} n_{kj}` (with `n_{kj}`, not the printed `n_{jk}`, E-07). -/
theorem annulusCount_eq_sum (a : ι → ℂ) (k : ℕ) :
    annulusCount a k = ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j

/-- (6) in terms of `μ = 2π ∑ δ_{a_i}`. -/
theorem dyadicCondition_iff_zeroMeasure {p : ℝ} (hp : 0 ≤ p) (a : ι → ℂ) :
    DyadicCondition p a ↔
      ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        ∑ j ∈ Finset.Icc 1 (2 ^ k), zeroMeasure a (dyadicRegion k j) ^ p < ∞

/-! ## §2 The class `𝒜_p` -/

/-- Theorem 5.1, first part, `⇒`. -/
theorem dyadicCondition_of_memA {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} {a : ι → ℂ} (hf : MemA p f)
    (ha : IsZeroSeqOf f a) : DyadicCondition p a

/-- Theorem 5.1, first part, `⇐`. -/
theorem exists_memA_of_dyadicCondition {p : ℝ} (hp : 1 ≤ p) {a : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) (h6 : DyadicCondition p a) :
    ∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a

/-! ## §3 The class `𝒲_p`: necessity of (7) -/

/-- **Jensen on one annulus** (p. 587, corrected form of the printed "`N(r)(1 − r) ≃ …`"): there
is `D ≥ 0` with `2^{−k} N_k ≤ 8 ((2π)⁻¹ ∫₀^{2π} log⁺ |f(Re^{it})| dt + D)` for every `k` and every
`R ∈ [1 − 2^{−k−2}, 1 − 2^{−k−3})`. -/
theorem exists_annulusCount_le {f : ℂ → ℂ} {a : ι → ℂ} (ha : IsZeroSeqOf f a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, ∀ R ∈ Ico (1 - (2 : ℝ)⁻¹ ^ (k + 2)) (1 - (2 : ℝ)⁻¹ ^ (k + 3)),
      (2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k ≤
        ENNReal.ofReal (8 * ((2 * Real.pi)⁻¹ *
          (∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (R * exp (t * I))‖) + D))

/-- **Necessity of (7)** (p. 587), via Jensen's formula. -/
theorem radialCondition_of_memW {p : ℝ} (hp : 0 ≤ p) {f : ℂ → ℂ} {a : ι → ℂ} (hf : MemW p f)
    (ha : IsZeroSeqOf f a) : RadialCondition p a

/-! ## §4 The class `𝒲_p`: sufficiency of (7) -/

/-- **`u⁺ ≲ ∫ (1 − |ζ|²)²/|1 − ζ̄z|² dμ`, pointwise** (p. 587, "because `log s + 1 − s ≤ 0`"):
`K(z, ζ) ≤ (2π)⁻¹ (1 − |ζ|²)²/|1 − ζ̄ z|²` on `𝔻 × 𝔻` (also at `ζ = z`). -/
theorem discKernel_le_poisson {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    discKernel z ζ ≤ (2 * Real.pi)⁻¹ * ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2)

/-- **The Poisson integral**: `∫₀^{2π} |1 − ζ̄ r e^{it}|^{−2} dt = 2π/(1 − r²|ζ|²)` (mean value
property of the harmonic function `z ↦ Re((1 + ζ̄z)/(1 − ζ̄z))`). -/
theorem lintegral_circle_inv_normSq {ζ : ℂ} (hζ : ζ ∈ disc) {r : ℝ} (hr : |r| ≤ 1) :
    ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖1 - conj ζ * circleMap 0 r t‖⁻¹ ^ 2) =
      ENNReal.ofReal (2 * Real.pi / (1 - r ^ 2 * ‖ζ‖ ^ 2))

/-- `𝕂[μ](z)⁺ ≤ (2π)⁻¹ ∫_𝔻 (1 − |ζ|²)²/|1 − ζ̄ z|² dμ(ζ)`. -/
theorem ofReal_discSolution_le (μ : Measure ℂ) {z : ℂ} (hz : z ∈ disc) :
    ENNReal.ofReal (discSolution μ z) ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
      ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂μ

/-- **The circle averages of `u⁺`** (p. 587):
`∫₀^{2π} 𝕂[μ](re^{it})⁺ dt ≤ ∫_𝔻 (1 − |ζ|²)²/(1 − r²|ζ|²) dμ(ζ)`. -/
theorem lintegral_circle_discSolution_le (μ : Measure ℂ) [SFinite μ] {r : ℝ} (hr : |r| < 1) :
    ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (discSolution μ (circleMap 0 r t)) ≤
      ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / (1 - r ^ 2 * ‖ζ‖ ^ 2)) ∂μ

/-- `∫_𝔻 (1 − |ζ|²)² dμ < ∞ ⟺ ∑ 2^{−2k} N_k < ∞` (p. 587), for `μ = 2π ∑ δ_{a_i}` with finitely
many `a_i = 0`. -/
theorem lintegral_one_sub_sq_zeroMeasure_lt_top_iff (a : ι → ℂ) (hfin0 : {i | a i = 0}.Finite) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂(zeroMeasure a) < ∞ ↔
      RadialCondition 1 a

/-- (7) for `p ≥ 1` implies (7) for `p = 1` (Hölder; "as corresponds to `𝒲_p ⊂ 𝒲_1`"). -/
theorem radialCondition_one_of_radialCondition {p : ℝ} (hp : 1 ≤ p) {a : ι → ℂ}
    (h7 : RadialCondition p a) : RadialCondition 1 a

/-- **Per-radius bound** (step of the sufficiency): for `r ∈ [1 − 2^{−m}, 1 − 2^{−m−1})`,
`∫₀^{2π} 𝕂[μ](re^{it})⁺ dt ≤ 2π (#{i : a_i = 0} + 4 ∑_{k<m} 2^{−k}N_k
  + 8 ∑_{k'} 2^{−k'} (2^{−(m+k')} N_{m+k'}))`. -/
theorem lintegral_circle_discSolution_le_dyadic {a : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) {m : ℕ} {r : ℝ}
    (hr : r ∈ Ico (1 - (2 : ℝ)⁻¹ ^ m) (1 - (2 : ℝ)⁻¹ ^ (m + 1))) :
    ∫⁻ t in Ioc 0 (2 * Real.pi),
        ENNReal.ofReal (discSolution (zeroMeasure a) (circleMap 0 r t)) ≤
      ENNReal.ofReal (2 * Real.pi) * (({i | a i = 0}.encard : ℝ≥0∞) +
        4 * ∑ k ∈ Finset.range m, (2 : ℝ≥0∞)⁻¹ ^ k * annulusCount a k +
        8 * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * ((2 : ℝ≥0∞)⁻¹ ^ (m + k) * annulusCount a (m + k)))

/-- **The key estimate of the sufficiency** (p. 587), `p > 1`:
`∫₀¹ (∫₀^{2π} 𝕂[μ](re^{it})⁺ dt)^p dr < ∞` under (7). -/
theorem lintegral_circle_discSolution_rpow_lt_top {p : ℝ} (hp : 1 < p) {a : ι → ℂ}
    (ha : ∀ i, a i ∈ disc) (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) (h7 : RadialCondition p a) :
    ∫⁻ r in Ioo (0 : ℝ) 1,
      (∫⁻ t in Ioc 0 (2 * Real.pi),
        ENNReal.ofReal (discSolution (zeroMeasure a) (circleMap 0 r t))) ^ p < ∞

/-- **Sufficiency of (7)** for `p > 1`. -/
theorem exists_memW_of_radialCondition {p : ℝ} (hp : 1 < p) {a : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) (h7 : RadialCondition p a) :
    ∃ f : ℂ → ℂ, MemW p f ∧ IsZeroSeqOf f a

/-- For `p = 1`, (6) and (7) coincide. -/
theorem dyadicCondition_one_iff_radialCondition_one (a : ι → ℂ) :
    DyadicCondition 1 a ↔ RadialCondition 1 a

end Zeros

/-- **Theorem 5.1, first part** (p. 586). `a` is the zero sequence of a function of `𝒜_p(𝔻)` iff
(6): `∑_k 2^{−2k} ∑_{j=1}^{2^k} n_{kj}^p < ∞`. -/
theorem theorem5_1_A {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) :
    (∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a) ↔ DyadicCondition p a

/-- **Theorem 5.1, second part** (p. 586). `a` is the zero sequence of a function of `𝒲_p(𝔻)` iff
(7): `∑_k 2^{−(p+1)k} N_k^p < ∞`. -/
theorem theorem5_1_W {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) :
    (∃ f : ℂ → ℂ, MemW p f ∧ IsZeroSeqOf f a) ↔ RadialCondition p a

namespace Zeros

variable {ι : Type*}

/-! ## §5 Remarks after Theorem 5.1 (p. 588) -/

/-- **Jensen's inequality for convex functions** (p. 588):
`N_k^p (2^{−k})^{p−1} ≤ ∑_{j=1}^{2^k} n_{kj}^p`. -/
theorem annulusCount_rpow_le {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (k : ℕ) :
    annulusCount a k ^ p * ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p - 1) ≤
      ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j ^ p

/-- **(6) is stronger than (7)** (p. 588). -/
theorem radialCondition_of_dyadicCondition {p : ℝ} (hp : 1 ≤ p) {a : ι → ℂ}
    (h6 : DyadicCondition p a) : RadialCondition p a

/-- **The equality case** (p. 588), `p > 1`: equality in `annulusCount_rpow_le` forces all
`n_{kj}`, `1 ≤ j ≤ 2^k`, to be equal (to `N_k/2^k`). -/
theorem dyadicCount_eq_of_rpow_eq {p : ℝ} (hp : 1 < p) (a : ι → ℂ) (k : ℕ)
    (hN : annulusCount a k < ∞)
    (heq : annulusCount a k ^ p * ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p - 1) =
      ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j ^ p) :
    ∀ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j * 2 ^ k = annulusCount a k

/-- **(6) ⟺ (7) for angularly uniform sequences** (p. 588): if `n_{kj} = N_k/2^k` for all `k, j`,
the two conditions coincide. -/
theorem dyadicCondition_iff_radialCondition_of_uniform {p : ℝ} (hp : 0 ≤ p) (a : ι → ℂ)
    (h : ∀ k, ∀ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j * 2 ^ k = annulusCount a k) :
    DyadicCondition p a ↔ RadialCondition p a

/-- (7) only depends on the radii `r_i = |a_i|`. -/
theorem radialCondition_norm_iff (p : ℝ) (a : ι → ℂ) :
    RadialCondition p (fun i ↦ ((‖a i‖ : ℝ) : ℂ)) ↔ RadialCondition p a

/-- **(7) is necessary on the radii** (p. 588): the radii `r_i = |a_i|` of the zeros of a function
of `ℬ_p(𝔻)` (in particular of `𝒜_p(𝔻)`) satisfy (7).  (Sufficiency: Theorem 5.2, M16.) -/
theorem radialCondition_radii_of_memB {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} {a : ι → ℂ}
    (hf : MemB p f) (ha : IsZeroSeqOf f a) : RadialCondition p (fun i ↦ ((‖a i‖ : ℝ) : ℂ))

end Zeros

end BrOC
```


---

## 9. NOTEBOOK candidates

All checked against the PDF renders of pp. 586–588 (PDF pp. 17–19) and the TeX (ll. 888–1008).

- **N15-1 (T, = E-07).** p. 586, ll. 920–921: "`n_{jk}` the number of points of `Z` in `T_{kj}`",
  `N_k = ∑_j n_{jk}`: read `n_{kj}` (as in (6), §4.4, Theorem 5.2).
- **N15-2 (E, = E-17). Jensen step**, p. 587, ll. 943–950: "`N(r)(1 − r) ≃ ∫₀^r log(r/|ζ|) dμ(ζ) = ∫₀^{2π} log|f(re^{iθ})| dθ`".
  The two-sided `≃` fails in **both** directions: `≲` fails for one zero on `|ζ| = r` (right side `0`, left
  side `2π(1 − r)`), and `≳` fails for one zero near the origin (`a = 10⁻³`, `r → 1`: right side
  `≈ 2π·6.9`, left side `2π(1 − r) → 0`; rv7 G9). The equality
  needs the normalisation `f(0) = 1` (a constant otherwise). What holds and suffices:
  `N(r) log(R/r) ≤ ∫_{|ζ|<R} log(R/|ζ|) dμ = ∫₀^{2π} log|f(Re^{iθ})| dθ + const` for `r < R < 1`. Our proof uses
  `R` in a dyadic interval above `r` and integrates in `R` (6.1), which also replaces the unexplained
  "and hence `∫₀¹ N(r)^p(1−r)^p dr < ∞`, which is easily seen to be equivalent to (7)" (the passage from a
  circle-wise bound to the `dr`-integral needs either the monotonicity of `r ↦ ∫ log⁺|f(re^{iθ})|dθ` or the
  averaging over `R`).
- **N15-3 (G). "Assume without loss of generality that `f(0) = 1`"** (p. 587, l. 939): if `f(0) = 0` one
  divides by `z^m`, which changes the zero sequence at the origin and `log⁺|f|` by `m log(1/|z|)`;
  harmless because (6), (7) ignore the origin and `∫₀¹(log 1/r)^p dr < ∞`. Formalized via Jensen's formula
  with the trailing coefficient (`m log R + C`, 1.3–1.4), without normalising.
- **N15-4 (G). Sufficiency of (7) for `p = 1`.** p. 587, ll. 981–985 (last line): "the result follows using Hardy's and
  Hölder's inequalities" from `∫u⁺ ≲ ∫₀^r N + N(r)(1 − r) + (1 − r)^{−1}∫_r^1 N(t)(1 − t) dt`. For `p = 1`,
  `∫₀¹ (1 − r)^{−1}∫_r^1 N(t)(1 − t) dt dr = ∫₀¹ N(t)(1 − t) log(1/(1 − t)) dt`, which is not controlled by
  (7) at `p = 1` (`⟺ ∫ N(t)(1 − t) dt < ∞`): Hardy's inequality for the averaging operator fails at `p = 1`
  (discrete form: `x_k = 2^k/(k+1)²` has `∑ 2^{−k}x_k < ∞` but `∑_m 2^{−m}∑_{k'}2^{−k'}x_{m+k'} = ∑_n 1/(n+1) = ∞`).
  The pointwise bound `u⁺ ≲ u₂` itself loses a logarithm at `p = 1`
  (`∫_𝔻 (1 − |ζ|²)²|1 − ζ̄z|^{−2} dA(z) ≍ (1 − |ζ|)² log(1/(1 − |ζ|))`). The case `p = 1` follows instead from
  `(7)_{p=1} = (6)_{p=1}` and `𝒜_1 ⊂ 𝒲_1` (the paper's own `𝒲_1 = 𝒜_1`), as done in 6.11.
- **N15-14 (S). Route of the sufficiency of (7)** (p. 587, ll. 976–985): instead of the distribution
  function `N(t)`, the formula `∫₀^{2π}u⁺ ≲ ∫₀^r N + N(r)(1 − r) + (1 − r)^{−1}∫_r^1 N(t)(1 − t)dt` and the
  continuous Hardy inequality, we discretize at the dyadic radii `r ∈ [1 − 2^{−m}, 1 − 2^{−m−1})`
  (`tsum_kernel_le_dyadic`, `lintegral_circle_discSolution_le_dyadic`) and prove two discrete Hardy
  inequalities (`hardy_left`, `p ≥ 1`; `hardy_right`, `p > 1`) for `x_k = 2^{−k}N_k`; (7) reads
  `∑ 2^{−k}x_k^p < ∞`. This avoids `N(t)`, integration by parts in `t` and measurability issues.
- **N15-5 (S, with a D part). Constants in the sufficiency** (p. 587, ll. 966–975): with the corrected `K`
  (`1/4π`, E-01), `𝕂[μ]⁺(z) ≤ (2π)⁻¹ ∫_𝔻 (1 − |ζ|²)²/|1 − ζ̄z|² dμ`, and the circle average is exact:
  `∫₀^{2π} |1 − ζ̄re^{it}|^{−2} dt = 2π/(1 − r²|ζ|²) ≤ 2π/(1 − r|ζ|)` (S). (D, rv7 G9: the diagonal
  `ζ = z`, where Lean's `K(z, z) = (1 + |z|²)/(4π)` comes from `log 0 = 0` and "`log s + 1 − s ≤ 0`" does not
  apply, is a formalization artefact; on paper `K(z, z) = −∞`, which only helps; the Lean value still
  satisfies the bound.)
- **N15-6 (D; rv7 G9). `log|f| = 𝕂[μ]` only almost everywhere** (p. 587, ll. 952–956): not a gap of the
  paper (there `𝕂[μ]` is a genuine subharmonic function equal to `log|f|` everywhere), but of the
  formalization, which identifies functions a.e.: the `f` obtained from `u = 𝕂[μ]` satisfies `log|f| = u`
  a.e. on `𝔻`; the circle integrals of `log⁺|f|` and `u⁺` agree for a.e. `r` (polar Fubini, 1.6), which is
  enough for the `dr`-integral in `𝒲_p`.
- **N15-7 (S; rv7 G9). "(7) implies `∑ 2^{−2k}N_k < ∞`"** (p. 587, ll. 957–965): true for `p ≥ 1` (6.7:
  `x ≤ 1 + x^p`); the equivalence with `∫(1 − |ζ|)²dμ < ∞` needs finitely many zeros at the origin (6.6), as
  does the whole sufficiency (the origin lies in no `T_{kj}` / annulus). This is a precision, not a gap: it
  is implied by the paper's standing hypothesis "no accumulation points in `𝔻`" (with multiplicities, a point
  repeated infinitely often is an accumulation point of the sequence).
- **N15-8 (T/G). "The only way to have equality above is that all `n_{kj}` are equal"** (p. 588, l. 999):
  true for `p > 1` (strict convexity, 7.3); for `p = 1` equality always holds. Formalized for `p > 1`.
- **N15-9 (S). "Only in this case conditions (6), (7) are the same"** (p. 588, l. 1000): formalized as the sufficient direction
  (7.4: angularly uniform ⇒ (6) ⟺ (7)); the converse ("only") is a heuristic, not a theorem (a sequence can be
  non-uniform on finitely many annuli, or non-uniform with both series converging).
- **N15-10 (S). "(7) is the necessary and sufficient condition on a sequence of radii"** (p. 588, ll. 1001–1003): necessity
  for `ℬ_p` (hence `𝒜_p`) is `radialCondition_radii_of_memB`; sufficiency is Theorem 5.2 (M16), which gives
  `𝒜_p ⊂ ℬ_p`.
- **N15-11 (G). "`log⁺|f|` can be replaced by `|log|f||` in `𝒲_p`" and "`𝒜_1 = 𝒲_1`"** (p. 586, ll. 905–910): the
  "negative part controlled by the positive part" is Jensen's lower bound
  `⨍_{|z|=r} log|f| ≥ m log r + C` (not just the sub-mean value at `0`, which fails when `f(0) = 0`), and the
  `|log|` version needs `∫₀¹ log(1/r)^p dr < ∞` (2.4). Precise statements: `memW_iff_abs_log`,
  `memA_one_iff_memW_one`.
- **N15-12 (S). "Vanishes exactly at `Z` ⟺ `Δ log|f| = μ`"** (p. 586, ll. 912–916): formalized in both directions
  (`IsZeroSeqOf.isWeakLaplacian_log_norm`, `exists_isZeroSeqOf_log_norm_ae_eq`); the converse needs `u ∈ L¹_loc` and
  gives `log|f| = u` a.e.
- **N15-13 (S). Theorem 5.1, `𝒜_p` part** (p. 587, l. 936), "the restatement of Theorem 3.1 in Subsection 4.4": also uses
  `μ(T_{kj}) = 2π n_{kj}` (constant `(2π)^p` in (6)) and the two directions of `Δ log|f| = μ`.

---

## 10. Requests

- **Coordinator / M16 / M17 (interface, 2026-11-26)**: provided with the requested names, all in namespace
  `BrOC`: `theorem5_1_A`, `theorem5_1_W` (pinned, unchanged); `MemA.memB`; `MemB.memW (hp : 1 ≤ p)`;
  `MemW.memA_one`; `IsZeroSeqOf.finite_norm_le`; `IsZeroSeqOf.isWeakLaplacian_log_norm` with
  `zeroMeasure a := Measure.sum fun i ↦ ENNReal.ofReal (2 * Real.pi) • Measure.dirac (a i)`; `zeroCount`; the
  converse `exists_isZeroSeqOf_log_norm_ae_eq` (hypotheses `ha`, `hfin`, `hv`; conclusion
  `∃ g, IsZeroSeqOf g a ∧ ∀ᵐ z ∂(volume.restrict disc), log ‖g z‖ = v z`) and its helpers
  `Zeros.zeroMeasure_lt_top`, `Zeros.integral_zeroMeasure_eq_sum`, `Zeros.integral_zeroMeasure_eq_finsum`,
  `Zeros.exists_harmonicOnNhd_ae_eq`, `Zeros.eqOn_harmonic_add_sum_log`, `Zeros.exists_continuousOn_ae_eq`.
  Done: M16 imports `Zeros/Theorem51.lean`, M17 imports `Zeros/LogModulus.lean` and `Zeros/Theorem51.lean`;
  M17's former copies (`Stab.diracSum`, `Stab.zeroCount`, the §7a statements) were deleted before the freeze
  (rv5 F1, rv7 G7); M17 keeps only `Stab.zeroMeasure_subtype_le` (no M15 counterpart).
- **M09**: `dyadicCondition_of_memA` and `exists_memA_of_dyadicCondition` use the pinned `BrOC.theorem3_1`
  (local-finiteness form) for `Ω = disc`, `μ = zeroMeasure a`; the implementation must import
  `BrunaOrtegaCerda.Theorem31`.
- **README** (coordinator): README §3 row M15 lists five files; dependency graph `M15 ◄─ M00 M02 M09 M12 M14 OC(LogModulus,
  Polar)`.
- **M16**: also available: `zeroMeasure`, `dyadicCondition_iff_zeroMeasure`, `annulusCount_eq_sum`,
  `radialCondition_norm_iff`, `radialCondition_radii_of_memB` (the necessity half of "(7) is the exact
  condition on the radii").
- **M17**: Theorem 5.3 at `p = 1` (E-08): `ℬ_1 = 𝒲_1 = 𝒜_1` follows from `MemA.memB`, `MemB.memW`,
  `memA_one_iff_memW_one`, and the zero sets are `{(7)_{p=1}}` (`theorem5_1_W` at `p = 1`).
