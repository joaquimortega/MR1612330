# M14 — Theorem 4.4 (Toeplitz, Berezin, Carleson) and the dyadic form of `μ*_λ ∈ L^p` (§4.3, §4.4)

**Paper.** §4.3 (Toeplitz operator, Berezin symbol, Theorem 4.4 and the paragraph after it) and §4.4
(dyadic regions), journal p. 585 (PDF p. 16), TeX ll. 832–886. The Berezin symbol and (d), (e) at
`p = 1` are affected by `fixed/SOURCE_DIFFERENCES.md` E-02, E-03.

**Lean files.** `BrunaOrtegaCerda/Disc/Dyadic.lean` (dyadic geometry, bounded overlap, `BrOC.dyadic_iff`),
`BrunaOrtegaCerda/Disc/Theorem44.lean` (`BrOC.theorem4_4`, the `p = 1` counterexample). Both are plain
files (they import the plain `Disc/*` files of M12/M13 and the vendored `OC` polar coordinates).
Internal lemmas live in `BrOC.Disc`. Import chain: `Theorem42 ← Dyadic`, `Theorem42 + Basic ← Theorem44`
(`Theorem44` does not need `Dyadic`). **The implementation of `theorem4_4_ab` additionally imports
`BrunaOrtegaCerda.Theorem31` (M09)** for `BrOC.theorem3_1`; the scaffold cites it by its pinned statement
(README §5) and does not import it.

**Depends on.**
- M00 (`Defs.lean`, `Basic.lean`): `disc`, `bdist`, `localMaximal`, `berezin`, `arg02pi`, `dyadicRegion`,
  `dyadicAnnulus`, `IsWeakLaplacian`; `BrOC.isC2Domain_disc`, `BrOC.bdist_disc`,
  `BrOC.measurable_localMaximal`.
- M09 (pinned, README §5): `BrOC.theorem3_1` (local-finiteness form `hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞`).
- M12/M13 (`Disc/*`): `BrOC.Disc.localMaximal_disc_eq`, `BrOC.Disc.norm_sub_lt_of_norm_sub_lt`, `BrOC.Disc.rpow_setLIntegral_le`, `BrOC.Disc.lintegral_u2_le`,
  `BrOC.Disc.sigmaFinite_restrict_disc`, `BrOC.Disc.measure_lt_top_of_ae_localMaximal_lt_top`.
- Vendored `OC`: `OC.lintegral_ball_eq_lintegral_circle` (polar coordinates with angle in `Ioc 0 (2π)`),
  `OC.lintegral_Ioo_ofReal_id`, `OC.one_sub_mul_le_norm_one_sub_conj_mul`.
- Mathlib: named in each proof.

**Provides.**
- Main: `BrOC.theorem4_4`, `BrOC.dyadic_iff`, `BrOC.theorem4_4_e_one_counterexample`.
- For M15–M17: the dyadic geometry `BrOC.Disc.measurableSet_dyadicRegion`, `measurableSet_dyadicAnnulus`,
  `dyadicRegion_subset_dyadicAnnulus`, `dyadicAnnulus_subset_disc`, `one_sub_norm_mem_of_mem_dyadicAnnulus`,
  `zero_notMem_dyadicAnnulus`, `exists_mem_dyadicAnnulus`, `dyadicRegion_eq_empty`,
  `dyadicAnnulus_eq_biUnion`, `disjoint_dyadicAnnulus`, `disjoint_dyadicRegion`, `volume_dyadicRegion`,
  `volume_dyadicRegion_ge`, `norm_sub_le_of_mem_dyadicRegion`, `arg02pi_circleMap`,
  `circleMap_mem_dyadicRegion_iff`, `arg02pi_mem_Ioc`, `norm_mul_exp_arg02pi_mul_I` (M17 uses these instead
  of its former copies, rv7 F5); the parts `theorem4_4_ab`, `theorem4_4_ea`, `theorem4_4_ae`,
  `theorem4_4_ac`, `lintegral_bergmanRatio_le`, `measure_disc_lt_top_of_bergmanRatio`,
  `measure_lt_top_of_bergmanRatio`, `enorm_le_setLIntegral_ball` (sub-mean value of `|f|`).
  (`enorm_le_eLpNormEssSup` was deleted, rv7 F2: 9.6 uses Mathlib's `ae_le_eLpNormEssSup`.)

---

## 0. Overview and route changes

**Notation.** `δ(z) = 1 − |z|` (`= bdist disc z` on `𝔻`, `BrOC.bdist_disc`), `D(z, r) = ball z r`,
`ν_λ(z) = ν(D(z, λδ(z)))/δ(z)²` (`bergmanRatio ν λ z`, ENNReal division),
`μ_ν = (ν|𝔻).withDensity ((1 − |z|²)²)⁻¹` (`weightedMeasure ν`), `T_{kj} = dyadicRegion k j`,
`A_k = dyadicAnnulus k`. `κ = λ/(1 + λ)` throughout; note `κ/(1 − κ) = λ`.

**Theorem 4.4 as formalized** (`BrOC.theorem4_4`). `ν` is a measure on `ℂ`, finite on compact subsets of
`𝔻` (`hν`), `1 ≤ p`:
1. TFAE: (a∃) `∃ λ ∈ (0,1), ν_λ ∈ L^p(𝔻)`; (a∀) `∀ λ ∈ (0,1), ν_λ ∈ L^p(𝔻)`; (b) `∃ u ∈ L^p(𝔻)` with
   `Δu = μ_ν` weakly on `𝔻` (i.e. `(1 − |z|²)²Δu = ν`);
2. (e) `ν̃ ∈ L^p(𝔻)` (`berezin`, with E-03 corrected) ⇒ (a∀), for every `p ≥ 1` (rv7 F1; helper
   `theorem4_4_ea`, which holds for every `p ≥ 0`);
3. for `1 < p`: (a∀) ⟺ (e);
4. (a∀) ⇒ (c): for every `q` with `1/p + 1/q = 1` (ENNReal; `q = ∞` when `p = 1`) there is `C` with
   `∫_𝔻 |f| dν ≤ C ‖f‖_{L^q(𝔻)}` for all `f` holomorphic on `𝔻`.

Differences with the printed statement (NOTEBOOK N14-1…N14-5):
- (d) is dropped (Schatten classes are not formalized, README §4; and (d) is false as printed, E-02).
- (a) ⇒ (e) only for `1 < p`; for `p = 1`, (a) ⇏ (e): `BrOC.theorem4_4_e_one_counterexample`. The other
  half (e) ⇒ (a) holds for every `p ≥ 1` and is the second conjunct.
- (c) ⇒ (a) ([Lue1]) is not formalized (README §4).
- "finite Borel measure in `𝔻`" is weakened to "finite on compact subsets of `𝔻`" (`hν`, needed only for
  (b) ⇒ (a)); nothing is assumed on `ν(𝔻ᶜ)` (every quantity only sees `ν|𝔻`). The helpers `theorem4_4_ae`,
  `theorem4_4_ac` need no hypothesis on `ν` (local finiteness follows from (a), `measure_lt_top_of_bergmanRatio`). Each of (a), (c), (e) forces `ν(𝔻) < ∞`
  (`measure_disc_lt_top_of_bergmanRatio`; (e): `ν̃(z) ≥ (1 − |z|²)²ν(𝔻)/16`; (c): `f = 1`).
- "For `0 < λ < 1`" in (a) is read both as "for some" and "for all" (they are equivalent).
- (a) ⟺ (e) and (a) ⇒ (c) are cited in the paper ([Lue2], [Zhu], [Lue1]); here they are proved:
  (e) ⇒ (a) is the pointwise bound `ν_λ ≤ 81 ν̃`; (a) ⇒ (e) is `ν̃ ≤ 4 u₂[μ_ν]` and Lemma 4.1 through
  M13's `lintegral_u2_le`; (a) ⇒ (c) is the sub-mean value property, Tonelli and Hölder.

**§4.4 as formalized** (`BrOC.dyadic_iff`): for every fixed `λ ∈ (0, 1)`, `1 ≤ p`, `μ` finite on compact
subsets of `𝔻`: `∫_𝔻 (μ*_λ)^p < ∞ ⟺ ∑_k 2^{−2k} ∑_{j=1}^{2^k} μ(T_{kj})^p < ∞`. The paper's
"using the independence in `λ`" is not needed (N14-5, S): the proof works for each `λ` with
`λ`-dependent constants. Local finiteness is necessary (the origin is in no `T_{kj}`: `μ = ∞·δ₀` has
dyadic sum `0` and `μ*_λ = ∞` near `0`).

**Route for §4.4.**
- `T_{kj}`, `1 ≤ j ≤ 2^k`, partition `A_k`, and the `A_k` partition `𝔻 ∖ {0}`.
- Polar coordinates with the angle in `(0, 2π]` (`OC.lintegral_ball_eq_lintegral_circle` uses exactly
  `Ioc 0 (2π)`, the range of `arg02pi`) give `|T_{kj}| = π2^{−k}((1 − 2^{−k−1})² − (1 − 2^{−k})²) ≥ (π/4)4^{−k}`;
  chord ≤ arc gives `diam T_{kj} ≤ 7·2^{−k}`.
- Packing: at most `M_λ = 3364/(1 − λ)²` regions meet `D(z, λδ(z))`.
- (⇐) `μ*_λ(z)^p ≤ M_λ^{p−1} ∑ μ(T)^p 1_{U'_T}(z)` with `|U'_T| ≲ 4^{−k}` for `|z| ≥ 1/2`; the disc
  `|z| < 1/2` contributes `≤ π/4 · μ(D̄(0, (1+λ)/2))^p`.
- (⇒) Tonelli: `μ(T) ≲ 4^k ∫_{U_T} μ*_λ`; Hölder; the neighbourhoods `U_T` overlap at most `M_λ` times.

---

## 1. `Disc/Dyadic.lean` §1 — `arg02pi` and polar coordinates

### 1.1 `arg02pi_mem_Ioc`
`arg02pi z = toIocMod Real.two_pi_pos 0 (arg z) ∈ Ioc 0 (0 + 2π)`: `toIocMod_mem_Ioc`, `zero_add`.

### 1.2 `norm_mul_exp_arg02pi_mul_I` (`‖z‖ · exp(arg02pi z · I) = z`)
By definition `toIocMod hp 0 b = b − toIocDiv hp 0 b • (2π)` (`toIocMod`, `self_sub_toIocDiv_zsmul`), so
`arg02pi z = arg z − n·2π`, `n : ℤ`. Then `exp(arg02pi z · I) = exp(arg z · I) · exp(−n·2π·I) = exp(arg z · I)`
(`Complex.exp_sub`/`exp_add`, `Complex.exp_int_mul_two_pi_mul_I`; push casts with `push_cast`), and
`Complex.norm_mul_exp_arg_mul_I z : ‖z‖ * exp (arg z * I) = z`.

### 1.3 `arg02pi_circleMap` (`0 < s`, `θ ∈ (0, 2π]`)
`circleMap 0 s θ = s · exp(θ I) = s(cos θ + sin θ I)` (`circleMap`, `zero_add`, `Complex.exp_mul_I`, push casts).
`Complex.arg_mul_cos_add_sin_mul_I_eq_toIocMod hs θ : arg (s * (cos θ + sin θ * I)) = toIocMod two_pi_pos (−π) θ`.
Hence `arg02pi (circleMap 0 s θ) = toIocMod hp 0 (toIocMod hp (−π) θ) = toIocMod hp 0 θ` (`toIocMod_toIocMod`)
`= θ` (`(toIocMod_eq_self hp).2`, with `θ ∈ Ioc 0 (0 + 2π)`).

### 1.4 `measurable_arg02pi`, `measurableSet_dyadicRegion`, `measurableSet_dyadicAnnulus`
Since `arg z ∈ (−π, π]` (`Complex.neg_pi_lt_arg`, `Complex.arg_le_pi`), `arg02pi z = if 0 < arg z then arg z
else arg z + 2π` (both branches lie in `(0, 2π]` and differ from `arg z` by `0` or `2π`; use
`toIocMod_eq_self` resp. `toIocMod_add_zsmul`/`toIocMod_eq_iff`). So `arg02pi` is measurable
(`Measurable.ite` with `measurableSet_lt measurable_const Complex.measurable_arg`, `Complex.measurable_arg`,
`.add_const`). The regions are finite intersections of sets `{c < ‖z‖}`, `{‖z‖ ≤ c}`, `{c < arg02pi z}`,
`{arg02pi z ≤ c}` (`measurableSet_lt`, `measurableSet_le`, `measurable_norm`, `MeasurableSet.inter`;
`dyadicRegion`/`dyadicAnnulus` are `setOf` of conjunctions: `Set.setOf_and`).

## 2. `Disc/Dyadic.lean` §2 — the partition

Write `r_k = 1 − 2^{−k}`, `τ_k = 2·2^{−k}π` (so `T_{kj} = {r_k < |z| ≤ r_{k+1}, (j−1)τ_k < arg02pi z ≤ jτ_k}`).

- `dyadicRegion_subset_dyadicAnnulus`: the first two conjuncts.
- `dyadicAnnulus_subset_disc`: `‖z‖ ≤ 1 − 2^{−k−1} < 1` (`pow_pos`).
- `one_sub_norm_mem_of_mem_dyadicAnnulus`: rewrite the two inequalities (`linarith`; `pow_succ`).
- `zero_notMem_dyadicAnnulus`: `‖0‖ = 0` and `1 − 2^{−k} ≥ 0` (`pow_le_one₀`).
- `exists_mem_dyadicAnnulus` (`z ∈ 𝔻`, `z ≠ 0`): `δ = 1 − ‖z‖ ∈ (0, 1)`. Since `2⁻¹^(k+1) → 0`
  (`tendsto_pow_atTop_nhds_zero_of_lt_one`), `∃ k, 2⁻¹^(k+1) ≤ δ`; let `k = Nat.find` of it. Then
  `2⁻¹^(k+1) ≤ δ` and `δ < 2⁻¹^k`: for `k = 0`, `δ < 1 = 2⁻¹^0` because `z ≠ 0`; for `k = k' + 1`,
  `Nat.find_min` gives `¬ 2⁻¹^(k'+1) ≤ δ`. These are the two annulus inequalities.
- `dyadicRegion_eq_empty` (`j ∉ Icc 1 (2^k)`): if `j = 0` the angular condition reads
  `−τ_k < θ ≤ 0`, impossible since `θ = arg02pi z > 0` (1.1); if `j > 2^k`, i.e. `j ≥ 2^k + 1`, then
  `(j − 1)τ_k ≥ 2^k·2·2^{−k}π = 2π ≥ θ` contradicts `(j−1)τ_k < θ` (cast `j ≥ 2^k + 1` to `ℝ`;
  `2^k · 2⁻¹^k = 1`: `mul_inv_cancel₀`, `inv_pow`).
- `dyadicAnnulus_eq_biUnion`: `⊇` from the first bullet. `⊆`: for `z ∈ A_k` let `θ = arg02pi z ∈ (0, 2π]`
  and `j = ⌈θ 2^k/(2π)⌉₊`. Then `0 < θ2^k/(2π) ≤ 2^k`, so `1 ≤ j ≤ 2^k` (`Nat.one_le_iff_ne_zero`,
  `Nat.ceil_pos`, `Nat.ceil_le` with `(2^k : ℝ) = ((2^k : ℕ) : ℝ)`), and `j − 1 < θ2^k/(2π) ≤ j`
  (`Nat.ceil_lt_add_one`, `Nat.le_ceil`), i.e. `(j − 1)τ_k < θ ≤ jτ_k` (multiply by `2π·2^{−k} > 0`).
- `disjoint_dyadicAnnulus` (`k ≠ k'`): w.l.o.g. `k < k'` (`Nat.lt_or_gt_of_ne`, `Disjoint.symm`); then
  `1 − 2^{−k−1} ≤ 1 − 2^{−k'}` (`pow_le_pow_of_le_one`, `k + 1 ≤ k'`), so `‖z‖ ≤ 1 − 2^{−k−1}` and
  `1 − 2^{−k'} < ‖z‖` are incompatible (`Set.disjoint_left`).
- `disjoint_dyadicRegion` (`(k, j) ≠ (k', j')`): if `k ≠ k'`, use the previous item and the first
  bullet (`Disjoint.mono`). If `k = k'` then `j ≠ j'`, w.l.o.g. `j < j'`, so `j ≤ j' − 1` and
  `θ ≤ jτ_k ≤ (j' − 1)τ_k < θ` for a common point: contradiction (cast `j + 1 ≤ j'`).

## 3. `Disc/Dyadic.lean` §3 — sizes

### 3.1 `norm_sub_le_of_mem_dyadicRegion` (`‖w − w'‖ ≤ 7·2^{−k}`)
Let `θ = arg02pi w`, `θ' = arg02pi w'`; both lie in `((j−1)τ_k, jτ_k]`, so `|θ − θ'| ≤ τ_k = 2π·2^{−k}`.
By 1.2, `w = ‖w‖e^{iθ}`, `w' = ‖w'‖e^{iθ'}`, so
`w − w' = (‖w‖ − ‖w'‖)e^{iθ} + ‖w'‖ e^{iθ'}(e^{i(θ−θ')} − 1)` and
`‖w − w'‖ ≤ |‖w‖ − ‖w'‖| + ‖w'‖·‖exp(I(θ − θ')) − 1‖ ≤ 2^{−k−1} + |θ − θ'|`
(both norms in `(r_k, r_{k+1}]`, an interval of length `2^{−k−1}`; `‖w'‖ ≤ 1`;
`Real.norm_exp_I_mul_ofReal_sub_one_le : ‖exp (I * x) − 1‖ ≤ ‖x‖` (namespace `Real`, implicit `x`);
`Complex.norm_exp_ofReal_mul_I`).
Finally `2^{−k−1} + 2π2^{−k} = (1/2 + 2π)2^{−k} ≤ 7·2^{−k}` (`Real.pi_lt_d2 : π < 3.15`).

### 3.1′ `circleMap_mem_dyadicRegion_iff` (`0 < s`, `θ ∈ (0, 2π]`)
`‖circleMap 0 s θ‖ = |s| = s` (`OC.norm_circleMap_sub_center`, `sub_zero`, `abs_of_pos`) and
`arg02pi (circleMap 0 s θ) = θ` (1.3); unfold `dyadicRegion` (`Set.mem_setOf_eq`, `Set.mem_Ioc`, `and_assoc`).

### 3.2 `volume_dyadicRegion` (`1 ≤ j ≤ 2^k`)
`T ⊆ 𝔻` (§2), so `volume T = ∫⁻_{ball 0 1} 1_T` (`lintegral_indicator_one`, `setLIntegral_indicator`).
`OC.lintegral_ball_eq_lintegral_circle 0 1 (measurable_one.indicator (measurableSet_dyadicRegion k j))`:
`= ∫⁻_{s ∈ (0,1)} ofReal s · ∫⁻_{θ ∈ (0,2π]} 1_T(circleMap 0 s θ) dθ ds`.
For `s ∈ (0, 1)` and `θ ∈ (0, 2π]`, by 3.1′,
`1_T(circleMap 0 s θ) = 1_{(r_k, r_{k+1}]}(s) · 1_{((j−1)τ_k, jτ_k]}(θ)`
(`setLIntegral_congr_fun` on `Ioc 0 (2π)` and on `Ioo 0 1`). Since `0 ≤ (j−1)τ_k < jτ_k ≤ 2π`, the inner
integral is `1_{(r_k, r_{k+1}]}(s) · ofReal τ_k` (`Measure.restrict_apply`, `Ioc ∩ Ioc`,
`Real.volume_Ioc`). The outer integral is `ofReal τ_k · ∫⁻_{(r_k, r_{k+1}]} ofReal s ds =
ofReal τ_k · ofReal((r_{k+1}² − r_k²)/2)` (`Ioc r_k r_{k+1} ⊆ Ioo 0 1`, also for `k = 0` where it is `Ioc 0 (1/2)`;
`ofReal_integral_eq_lintegral_ofReal`, `integral_id`; or `OC.lintegral_Ioo_ofReal_id` twice). Since
`τ_k/2 = π2^{−k}`, this is the claim (`ENNReal.ofReal_mul`).

### 3.3 `volume_dyadicRegion_ge`
`r_{k+1}² − r_k² = (r_{k+1} − r_k)(r_{k+1} + r_k) = 2^{−k−1}(2 − 3·2^{−k−1}) ≥ 2^{−k−1}·(1/2)` because
`3·2^{−k−1} ≤ 3/2`. Hence `π2^{−k}(r_{k+1}² − r_k²) ≥ (π/4)2^{−2k}` (`pow_add`, `pow_mul`, `nlinarith`/`gcongr`);
`ENNReal.ofReal_le_ofReal` and 3.2.

### 3.4 `dyadicNbhd` and its lemmas
`dyadicNbhd c k j = ⋃_{w ∈ T_{kj}} D(w, c2^{−k})`; recall `2^{−k−1} ≤ δ(w) < 2^{−k}` on `T_{kj}` (§2).
- `isOpen_dyadicNbhd`: `isOpen_biUnion fun _ _ ↦ isOpen_ball`.
- `volume_dyadicNbhd_le` (any `c`): if `T = ∅` or `c ≤ 0`, `U = ∅` (`Set.biUnion_empty`, `ball_eq_empty`).
  Otherwise fix `w₀ ∈ T`; for `z ∈ D(w, c2^{−k})`, `w ∈ T`: `‖z − w₀‖ ≤ ‖z − w‖ + ‖w − w₀‖ < c2^{−k} + 7·2^{−k}`
  (3.1), so `U ⊆ D(w₀, (7 + c)2^{−k})` and `volume U ≤ ofReal((7+c)2^{−k})²·π = ofReal(π(7+c)²2^{−2k})`
  (`measure_mono`, `Complex.volume_ball`, `NNReal.coe_real_pi`, `ENNReal.ofReal_pow`, `ENNReal.ofReal_mul`).
- `dyadicNbhd_subset_disc` (`c < 1/2`): for `z ∈ D(w, c2^{−k})`, `w ∈ T`: if `c ≤ 0` the ball is empty;
  else `c2^{−k} ≤ 2cδ(w) < δ(w)`, so `‖z‖ < ‖w‖ + δ(w) = 1`.
- `ball_subset_dyadicNbhd` (any `c`): if `c ≤ 0`, `D(w, cδ(w)) = ∅`; else `cδ(w) ≤ c2^{−k}`
  (`ball_subset_ball`) and `Set.subset_biUnion_of_mem` (`subset_iUnion₂`).
- `half_one_sub_norm_lt_of_mem_dyadicNbhd` (`c ≤ 1`): for `z ∈ D(w, c2^{−k})`, `w ∈ T`:
  `1 − ‖z‖ ≤ δ(w) + ‖z − w‖ < 2^{−k} + c2^{−k} ≤ 2·2^{−k}` (if `c ≤ 0` the ball is empty).
- `mem_dyadicNbhd_of_nonempty` (`λ ∈ (0,1)`): take `w ∈ T ∩ D(z, λδ(z))`. Nonemptiness of the ball gives
  `λδ(z) > 0`, so `δ(z) > 0`. `δ(w) ≥ δ(z) − ‖w − z‖ > (1 − λ)δ(z)` (`norm_sub_norm_le`), hence
  `δ(z) < δ(w)/(1 − λ) < (1 − λ)⁻¹2^{−k}`, and `‖z − w‖ < λδ(z) < δ(z) < (1 − λ)⁻¹2^{−k}`: `z ∈ D(w, (1−λ)⁻¹2^{−k})`.
- `nonempty_of_mem_dyadicNbhd` (`λ > 0`): `c = κ/2`, `κ = λ/(1 + λ) ∈ (0, 1)`. Take `w ∈ T` with
  `‖z − w‖ < c2^{−k} ≤ 2cδ(w) = κδ(w)`. Then `δ(z) ≥ δ(w) − ‖z − w‖ > (1 − κ)δ(w)`, so
  `‖w − z‖ < κδ(w) < κ/(1 − κ)·δ(z) = λδ(z)`: `w ∈ T ∩ D(z, λδ(z))` (`field_simp` for `κ/(1−κ) = λ`).

## 4. `Disc/Dyadic.lean` §4 — bounded overlap

### 4.1 `card_le_of_nonempty_inter_ball` (`λ ∈ (0,1)`; `#s ≤ 3364/(1 − λ)²`)
If `s = ∅` trivial. Otherwise some ball is nonempty, so `δ := δ(z) > 0` (as in 3.4). For `kj = (k, j) ∈ s`
pick `w ∈ T_{kj} ∩ D(z, λδ)`. Then `(1 − λ)δ < δ(w) < (1 + λ)δ < 2δ`, so
`(1 − λ)δ < 2^{−k} ≤ 2δ(w) < 4δ`. Consequently
- `j ∈ Icc 1 (2^k)` (`T_{kj} ≠ ∅`, contrapositive of `dyadicRegion_eq_empty`) and
  `volume T_{kj} ≥ (π/4)2^{−2k} ≥ (π/4)(1 − λ)²δ²` (3.3);
- `T_{kj} ⊆ D(z, 29δ)`: for `w' ∈ T_{kj}`, `‖w' − z‖ ≤ 7·2^{−k} + ‖w − z‖ < 28δ + δ` (3.1).
The `T_{kj}`, `kj ∈ s`, are pairwise disjoint (`disjoint_dyadicRegion`) and measurable, so
`∑_{kj ∈ s} volume T_{kj} = volume (⋃_{kj ∈ s} T_{kj}) ≤ volume D(z, 29δ) = 841πδ²`
(`measure_biUnion_finset`, `measure_mono`, `Complex.volume_ball`). Hence
`#s · (π/4)(1 − λ)²δ² ≤ 841πδ²` (`Finset.card_nsmul_le_sum`/`Finset.sum_le_sum`; convert with
`ENNReal.toReal`/`ofReal_le_ofReal` or work with `ENNReal.ofReal` of the real bound) and divide.

### 4.2 `tsum_indicator_dyadicNbhd_le` (`λ ∈ (0,1)`)
Let `c = κ/2 < 1/2`, `U_{kj} = dyadicNbhd c k j ⊆ 𝔻` (3.4). If `z ∉ 𝔻` every term is `0`. Let `z ∈ 𝔻`,
`δ = δ(z) > 0`. If `z ∈ U_{kj}` then `δ/2 < 2^{−k}` (`half_one_sub_norm_lt_of_mem_dyadicNbhd`, `c < 1`).
Choose `K` with `2⁻¹^K ≤ δ/2` (`exists_pow_lt_of_lt_one`); then `z ∈ U_{kj}` forces `k < K`. So the
tsum is a finite sum (`tsum_eq_sum` with `Finset.range K`) and equals `#S` for
`S = ((Finset.range K).sigma fun k ↦ Finset.Icc 1 (2^k)).filter (z ∈ U)` (mapped to `ℕ × ℕ`;
`Finset.sum_sigma`, `Finset.sum_boole`, `Set.indicator_apply`). Every `kj ∈ S` satisfies
`(T_{kj} ∩ D(z, λδ)).Nonempty` (`nonempty_of_mem_dyadicNbhd`), so `#S ≤ 3364/(1 − λ)²` (4.1);
`(#S : ℝ≥0∞) = ENNReal.ofReal #S ≤ ENNReal.ofReal (3364/(1−λ)²)`.

## 5. `Disc/Dyadic.lean` §5 — the two inequalities and `dyadic_iff`

Throughout `λ ∈ (0, 1)`, `M = 3364/(1 − λ)²`, `κ = λ/(1 + λ)`, `U_{kj} = dyadicNbhd (κ/2) k j`
(`κ/2 = λ/(2(1 + λ))`), `U'_{kj} = dyadicNbhd ((1 − λ)⁻¹) k j`.

### 5.0 `exists_finset_dyadicRegion_cover` (`λ ∈ (0,1)`, `z ∈ 𝔻`, `1/2 ≤ ‖z‖`)
`δ = δ(z) ∈ (0, 1/2]`, `B = D(z, λδ)`. Every `w ∈ B` satisfies
`0 < 2‖z‖ − 1 ≤ ‖z‖ − δ < ‖w‖ < ‖z‖ + δ = 1`, so `w ∈ 𝔻 ∖ {0}` lies in some `T_{kj}`, `j ∈ Icc 1 (2^k)`
(`exists_mem_dyadicAnnulus`, `dyadicAnnulus_eq_biUnion`), and `2^{−k} > δ(w) > (1 − λ)δ`, so `k < K` for
`K` with `2⁻¹^K ≤ (1 − λ)δ` (`exists_pow_lt_of_lt_one`). Take
`S = ((Finset.range K).sigma fun k ↦ Finset.Icc 1 (2^k)).filter (fun kj ↦ (T_{kj} ∩ B).Nonempty)`
(mapped to `ℕ × ℕ` by `Finset.map` with `Equiv.sigmaEquivProd`, or built with `Finset.biUnion` and
`Finset.image`; decidability via `Classical.decPred`).

### 5.1 `localMaximal_rpow_le_tsum` (`1 ≤ p`, `z ∈ 𝔻`, `1/2 ≤ ‖z‖`)
`μ*_λ(z) = μ(B)` (`localMaximal_disc_eq`), `S` from 5.0, `B ⊆ ⋃_{kj ∈ S} T_{kj}`, and
1. `μ(B) ≤ ∑_{S} μ(T)` (`measure_mono`, `measure_biUnion_finset_le`);
2. `(∑_S μ(T))^p ≤ (#S)^{p−1} ∑_S μ(T)^p` (`ENNReal.rpow_sum_le_const_mul_sum_rpow hp`);
3. `(#S : ℝ≥0∞)^{p−1} ≤ ofReal(M^{p−1})` (4.1; `ENNReal.rpow_le_rpow` with `p − 1 ≥ 0`,
   `ENNReal.ofReal_rpow_of_nonneg`);
4. for `kj ∈ S`, `z ∈ U'_{kj}` (`mem_dyadicNbhd_of_nonempty`), so `μ(T)^p = μ(T)^p · 1_{U'}(z)`;
5. `∑_{kj ∈ S} g(kj) ≤ ∑_{k < K} ∑_{j ∈ Icc} g(k, j) ≤ ∑'_k ∑_{j ∈ Icc} g(k, j)` for `g ≥ 0`
   (`Finset.sum_le_sum_of_subset`, `Finset.sum_sigma`, `ENNReal.sum_le_tsum`).
Combine with `ENNReal.rpow_le_rpow` (monotonicity of `x ↦ x^p`, `p ≥ 0`).

### 5.2 `lintegral_localMaximal_rpow_ball_half_lt_top` (`0 ≤ p`, `hμ`)
For `‖z‖ < 1/2`, `D(z, λδ(z)) ⊆ D̄(0, ρ)`, `ρ = (1 + λ)/2 < 1`: `‖w‖ < ‖z‖ + λ(1 − ‖z‖) = λ + (1 − λ)‖z‖ ≤ ρ`.
`D̄(0, ρ)` is compact in `𝔻` (`isCompact_closedBall`, `closedBall_subset_ball`), so
`m := μ(D̄(0, ρ)) < ∞` (`hμ`), `μ*_λ(z) ≤ m` (`localMaximal_disc_eq`, `measure_mono`), and
`∫_{D(0,1/2)} (μ*_λ)^p ≤ m^p · volume D(0, 1/2) < ∞` (`setLIntegral_mono'`/`lintegral_mono`,
`setLIntegral_const`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_lt_top_of_nonneg`, `measure_ball_lt_top`).

### 5.3 `lintegral_localMaximal_rpow_le_dyadic` (`1 ≤ p`)
`C = M^{p−1} · π(7 + (1 − λ)⁻¹)²`. For every `μ` (no hypothesis), integrate 5.1 over `𝔻 ∖ D(0,1/2)`
(measurable, every point satisfies `z ∈ 𝔻`, `1/2 ≤ ‖z‖`; `setLIntegral_mono'`):
`∫ (μ*)^p ≤ ofReal(M^{p−1}) ∑'_k ∑_j μ(T)^p ∫ 1_{U'_{kj}}` (`lintegral_const_mul'`, `lintegral_tsum` with
`AEMeasurable` of indicators of open sets, `lintegral_finsetSum`, `lintegral_const_mul`,
`lintegral_indicator_one`, `Measure.restrict_apply`, `measure_mono`) `≤ ofReal(M^{p−1}) ∑'_k ∑_j μ(T)^p
ofReal(π(7 + (1−λ)⁻¹)²2^{−2k})` (3.4). Pull out the constants (`ENNReal.tsum_mul_left`, `Finset.mul_sum`)
and use `ENNReal.ofReal ((2:ℝ)⁻¹ ^ (2k)) = (2:ℝ≥0∞)⁻¹ ^ (2k)` (`ENNReal.ofReal_pow`, `ENNReal.ofReal_inv_of_pos`,
`ENNReal.ofReal_ofNat`).

### 5.4 `measure_dyadicRegion_le_lintegral` (`hμ`)
`T = T_{kj}`, `U = U_{kj} ⊆ 𝔻` (`κ/2 < 1/2`). If `T = ∅` trivial. `T ⊆ D̄(0, 1 − 2^{−k−1})` is relatively
compact in `𝔻`, so `μ(T) < ∞` and `μ.restrict T` is finite (s-finite). For `z ∈ U`:
`μ*_λ(z) = μ(D(z, λδ(z))) ≥ μ(T ∩ D(z, λδ(z))) = ∫⁻_T 1_{S}(z, w) dμ(w)`, `S = {(z, w) | ‖w − z‖ < λ(1 − ‖z‖)}`
(open: `isOpen_lt` of continuous maps; `MeasurableSet` by `IsOpen.measurableSet`). Tonelli
(`lintegral_lintegral_swap` with `(measurable_one.indicator hS).aemeasurable`):
`∫⁻_U μ*_λ ≥ ∫⁻_T volume({z ∈ U | ‖w − z‖ < λδ(z)}) dμ(w)`. For `w ∈ T`:
`D(w, (κ/2)δ(w)) ⊆ U` (`ball_subset_dyadicNbhd`) and `⊆ {z | ‖w − z‖ < λδ(z)}` (for `‖z − w‖ < κδ(w)`:
`δ(z) > (1 − κ)δ(w)` and `‖w − z‖ < κδ(w) < λδ(z)`, as in 3.4), so the inner volume is
`≥ π(κ/2)²δ(w)² ≥ π(κ/2)²2^{−2k−2}` (`Complex.volume_ball`). Thus `∫⁻_U μ* ≥ (πκ²/16)2^{−2k} μ(T)`, i.e.
`μ(T) ≤ 16/(πκ²) · 2^{2k} ∫⁻_U μ*`, and `16/(πκ²) = 16(1 + λ)²/(πλ²)`. In ENNReal: multiply by the
inverse (`ENNReal.mul_le_iff_le_inv`/`ENNReal.le_div_iff_mul_le`), `(2:ℝ≥0∞)^(2k) * 2⁻¹^(2k) = 1`.

### 5.5 `rpow_measure_dyadicRegion_le` (`1 ≤ p`)
`A = 16(1 + λ)²/(πλ²)`, `B = π(7 + κ/2)²`, `C = A^p B^{p−1}`. From 5.4 (raise to `p`, `ENNReal.rpow_le_rpow`,
`ENNReal.mul_rpow_of_nonneg`) and Hölder on `U` (`rpow_setLIntegral_le hp volume U` from M13, with
`AEMeasurable` from `BrOC.measurable_localMaximal`):
`μ(T)^p ≤ A^p 2^{2kp} (∫_U μ*)^p ≤ A^p 2^{2kp} volume(U)^{p−1} ∫_U (μ*)^p ≤ A^p 2^{2kp} (B2^{−2k})^{p−1} ∫_U (μ*)^p`
(3.4; `p − 1 ≥ 0`). Multiply by `2^{−2k}`: `2^{−2k}·2^{2kp}·2^{−2k(p−1)} = 1` (work with
`(2:ℝ≥0∞)^(2k) = ENNReal.ofReal (2^(2k))` and `ENNReal.ofReal_rpow_of_nonneg`, `Real.rpow_natCast`,
`Real.mul_rpow`, `Real.rpow_add`; or `ENNReal.rpow_add` with base `≠ 0, ≠ ∞`).

### 5.6 `dyadic_le_lintegral_localMaximal` (`1 ≤ p`; no hypothesis on `μ`)
`C = C_{5.5} · M`. If `∫_𝔻 (μ*_λ)^p = ∞` there is nothing to prove. Otherwise `μ*_λ < ∞` a.e. on `𝔻`
(`ae_lt_top'` with `BrOC.measurable_localMaximal`, then `ENNReal.rpow_lt_top_iff_of_pos`-type, `p > 0`), so
`μ` is finite on compact subsets of `𝔻` (`measure_lt_top_of_ae_localMaximal_lt_top`, M13) and 5.5 applies. `∑'_k 2^{−2k} ∑_j μ(T)^p = ∑'_k ∑_j 2^{−2k}μ(T)^p ≤ C_{5.5} ∑'_k ∑_j ∫⁻_{U_{kj}} (μ*)^p
= C_{5.5} ∫⁻ (∑'_k ∑_j 1_{U_{kj}}) (μ*)^p` (`lintegral_tsum`, `lintegral_finsetSum`, `lintegral_indicator`,
`ENNReal.tsum_mul_right`, `Finset.sum_mul`) `≤ C_{5.5} ∫⁻_𝔻 M (μ*)^p` (4.2; the sum of indicators
vanishes off `𝔻` because `U_{kj} ⊆ 𝔻`; `lintegral_mono` with `Set.indicator` of `disc`).

### 5.7 `BrOC.dyadic_iff`
(⇒) 5.6. (⇐) `𝔻 = D(0, 1/2) ∪ (𝔻 ∖ D(0, 1/2))`, `lintegral_union_le`; the first part is finite by 5.2, the
second by 5.3 (`ENNReal.mul_lt_top`).

---

## 6. `Disc/Theorem44.lean` §1 — the two measures

### 6.0 `measure_lt_top_of_bergmanRatio` (`λ ∈ (0,1)`, `0 < p`, `∫ν_λ^p < ∞`)
`ν_λ^p < ∞` a.e. on `𝔻` (`ae_lt_top'`; `ν_λ` is measurable as in 9.6), hence `ν_λ < ∞` a.e. (`p > 0`),
hence `localMaximal disc λ ν z = ν(D(z, λδ(z))) = ν_λ(z)·δ(z)² < ∞` a.e. on `𝔻` (`localMaximal_disc_eq`,
`ENNReal.div_mul_cancel` with `ofReal(δ²) ∉ {0, ∞}`); `measure_lt_top_of_ae_localMaximal_lt_top hlam.1` (M13).

### 6.1 `weightedMeasure_lt_top` (`hν`)
`K ⊆ 𝔻` compact ⇒ `K ⊆ D̄(0, r)` with `r < 1` (if `K ≠ ∅`, `r = max_K ‖·‖`: `IsCompact.exists_isMaxOn`
with `continuous_norm.continuousOn`). `weightedMeasure ν K = ∫⁻_{K} ρ d(ν|𝔻) ≤ ∫⁻_K ρ dν`
(`withDensity_apply'`/`withDensity_apply _ hK.measurableSet`, `Measure.restrict_mono`) with
`ρ(w) = (ofReal((1 − ‖w‖²)²))⁻¹ ≤ (ofReal((1 − r²)²))⁻¹` on `K` (`ENNReal.inv_le_inv`, `ofReal_le_ofReal`,
`1 − ‖w‖² ≥ 1 − r² > 0`), hence `≤ (ofReal((1−r²)²))⁻¹ ν(K) < ∞` (`setLIntegral_const`,
`ENNReal.inv_ne_top` from `ofReal_pos`).

### 6.2 `weightedMeasure_ball_le`, `le_weightedMeasure_ball` (`λ ∈ (0,1)`, `z ∈ 𝔻`)
`δ = δ(z) > 0`, `B = D(z, λδ) ⊆ 𝔻` (`‖w‖ < ‖z‖ + λδ < 1`). `weightedMeasure ν B = ∫⁻_B ρ dν`
(`withDensity_apply _ measurableSet_ball`, `Measure.restrict_restrict`, `inter_eq_left.2`). For `w ∈ B`:
`(1 − λ)δ < δ(w) < (1 + λ)δ` and `δ(w) ≤ 1 − ‖w‖² = δ(w)(1 + ‖w‖) ≤ 2δ(w)`, so
`(1 − λ)²δ² < (1 − ‖w‖²)² < 4(1 + λ)²δ²`. Hence
`ρ(w) ≤ ofReal((1 − λ)⁻¹²) · (ofReal(δ²))⁻¹` and `ρ(w) ≥ ofReal((2(1 + λ))⁻¹²) · (ofReal(δ²))⁻¹`
(`ENNReal.ofReal_mul`, `ENNReal.ofReal_inv_of_pos`, `ENNReal.inv_le_inv`), and integrate over `B`
(`setLIntegral_mono`, `setLIntegral_const`; `bergmanRatio ν λ z = ν(B) * (ofReal(δ²))⁻¹` by `div_eq_mul_inv`).

### 6.3 `lintegral_localMaximal_weightedMeasure_lt_top_iff` (`λ ∈ (0,1)`, `0 ≤ p`)
On `𝔻`, `localMaximal disc λ μ_ν z = μ_ν(D(z, λδ(z)))` (`localMaximal_disc_eq hλ.1`), squeezed by 6.2 between
`c₁ ν_λ(z)` and `c₂ ν_λ(z)` with `c₁ = ofReal((2(1+λ))⁻¹²)`, `c₂ = ofReal((1−λ)⁻¹²)`, both in `(0, ∞)`.
Raise to `p ≥ 0` (`ENNReal.rpow_le_rpow`, `ENNReal.mul_rpow_of_nonneg`) and integrate
(`setLIntegral_mono'`/`lintegral_mono_ae` with `ae_restrict_mem measurableSet_ball`, `lintegral_const_mul'`):
`∫(μ*)^p ≤ c₂^p ∫ ν_λ^p` and `c₁^p ∫ ν_λ^p ≤ ∫(μ*)^p`; finiteness transfers (`ENNReal.mul_lt_top`,
`ENNReal.rpow_pos`, `ENNReal.lt_top_of_mul_ne_top_right`).

## 7. `Disc/Theorem44.lean` §2 — `theorem4_4_ab`

Let `μ = μ_ν`, `hμ = weightedMeasure_lt_top hν`, and
`T := theorem3_1 (E := ℂ) (by rw [Complex.finrank_real_complex]) isC2Domain_disc hμ hp`, a TFAE of
`[(b), ∃λ T_λμ ∈ L^p, ∃λ μ*_λ ∈ L^p, ∀λ T_λμ ∈ L^p, ∀λ μ*_λ ∈ L^p]` (indices 0–4); (b) is literally the third
item of `theorem4_4_ab`. `tfae_have`:
- `1 → 3`: from `λ ∈ (0,1)` with `∫ ν_λ^p < ∞`, 6.3 gives `∫(μ*_λ)^p < ∞`, i.e. item 2 of `T`; then
  `T.out 2 0`.
- `3 → 2`: `T.out 0 4` gives `∀ λ, ∫(μ*_λ)^p < ∞`; 6.3 for each `λ`.
- `2 → 1`: `λ = 1/2`.
(`List.TFAE` with `tfae_have`/`tfae_finish`; `p ≥ 0` from `hp`.)

## 8. `Disc/Theorem44.lean` §3 — (a) ⟺ (e)

### 8.1 `bergmanRatio_le_berezin` (`λ ≤ 1`, `z ∈ 𝔻`)
If `λ ≤ 0`, `B = D(z, λδ) = ∅` and `ν_λ(z) = 0`. Otherwise `B ⊆ 𝔻`. For `w ∈ B`:
`1 − z w̄ = (1 − |z|²) + z(z̄ − w̄)` (`ring`, `Complex.mul_conj`, `Complex.normSq_eq_norm_sq`), so
`‖1 − z w̄‖ ≤ (1 − ‖z‖²) + ‖z‖‖z − w‖ ≤ 2δ + λδ ≤ 3δ` (`norm_add_le`, `norm_mul`, `Complex.norm_conj`,
`1 − ‖z‖² ≤ 2δ`). With `(1 − ‖z‖²)² ≥ δ²`: the kernel `(1 − ‖z‖²)²/‖1 − z w̄‖⁴ ≥ δ²/(81δ⁴) = 1/(81δ²)` on `B`
(`div_le_div₀` or `gcongr`, `pow_le_pow_left₀`). Hence
`ν̃(z) ≥ ∫⁻_{B} ofReal(1/(81δ²)) dν = ν(B)/(81 δ²)` (`setLIntegral_mono` after restricting the integral over
`𝔻` to `B ⊆ 𝔻`: `lintegral_mono_set`/`Measure.restrict_mono`), i.e. `ν_λ(z) ≤ 81 ν̃(z)` (ENNReal algebra:
`ENNReal.div_eq_inv_mul`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_inv_of_pos`).

### 8.1a `theorem4_4_ea` (`0 ≤ p`; no hypothesis on `ν`; (e) ⇒ (a), rv7 F1)
Fix `λ ∈ (0, 1)`. On `𝔻`, `ν_λ ≤ 81 ν̃` (8.1 with `λ ≤ 1`), so `ν_λ^p ≤ (81 ν̃)^p = 81^p ν̃^p`
(`ENNReal.rpow_le_rpow` with `0 ≤ p`, `ENNReal.mul_rpow_of_nonneg`). Integrate over `𝔻`
(`setLIntegral_mono'` with `measurableSet_ball`, no measurability of the integrands needed;
`lintegral_const_mul'` with `81^p ≠ ∞`: `ENNReal.rpow_ne_top_of_nonneg`): `∫_𝔻 ν_λ^p ≤ 81^p ∫_𝔻 ν̃^p < ∞`
(`ENNReal.mul_lt_top`). `p ≥ 0` is needed (for `p < 0` the pointwise bound reverses).

### 8.2 `berezin_le_u2` (`z ∈ 𝔻`)
`∫⁻_𝔻 ofReal((1−|ζ|²)²/|1 − ζ̄z|²) dμ_ν = ∫⁻_𝔻 ofReal((1−|ζ|²)²/|1 − ζ̄z|²) · ρ(ζ) dν`
(`setLIntegral_withDensity_eq_setLIntegral_mul` / `lintegral_withDensity_eq_lintegral_mul₀` with measurable
density `ρ`, restrict to `𝔻` twice) `= ∫⁻_𝔻 ofReal(1/|1 − ζ̄z|²) dν` (for `ζ ∈ 𝔻`,
`ofReal(a/b) · (ofReal a)⁻¹ = ofReal(1/b)` with `a = (1 − |ζ|²)² > 0`: `ENNReal.ofReal_div_of_pos`,
`ENNReal.mul_inv_cancel`). Pointwise for `w, z ∈ 𝔻`: `‖1 − z w̄‖ = ‖1 − w̄ z‖ ≥ 1 − ‖w‖‖z‖ ≥ 1 − ‖z‖`
(`mul_comm`, `OC.one_sub_mul_le_norm_one_sub_conj_mul`) and `1 − ‖z‖² ≤ 2(1 − ‖z‖)`, so
`(1 − ‖z‖²)² ≤ 4‖1 − z w̄‖²` and `(1−|z|²)²/‖1 − zw̄‖⁴ ≤ 4/‖1 − w̄ z‖²` (`div_le_div_iff₀`, positivity of
`‖1 − w̄z‖` by `OC.norm_one_sub_conj_mul_pos`). Integrate (`setLIntegral_mono`, `lintegral_const_mul'`).

### 8.3 `theorem4_4_ae` (`1 < p`; no hypothesis on `ν`)
(⇒) Take `λ = 1/2`: `∫ν_{1/2}^p < ∞`, so `ν` is locally finite on `𝔻` (6.0) and `∫(μ_ν)*_{1/2}^p < ∞` (6.3). `lintegral_u2_le hp (λ := 1/2)`
(M13; `0 < 1/2 ≤ 1/2`) gives `C` with `∫⁻_𝔻 u₂^p ≤ C ∫⁻_𝔻 (μ*_{1/2})^p` for the locally finite `μ_ν`
(6.1), where `u₂(z) = ∫⁻_𝔻 ofReal((1−|ζ|²)²/|1 − ζ̄z|²) dμ_ν`. By 8.2, `ν̃^p ≤ 4^p u₂^p` on `𝔻`
(`ENNReal.rpow_le_rpow`, `ENNReal.mul_rpow_of_nonneg`), so `∫ν̃^p ≤ 4^p C ∫(μ*)^p < ∞`.
(⇐) `theorem4_4_ea (zero_le_one.trans hp.le)` (8.1a).

## 9. `Disc/Theorem44.lean` §4 — (a) ⇒ (c)

### 9.1 `enorm_le_setLIntegral_ball` (`f` holomorphic on `𝔻`, `0 < R`, `D(w, R) ⊆ 𝔻`)
Let `g = disc.indicator (‖f ·‖ₑ)`: measurable (`ContinuousOn.measurable_piecewise` with
`hf.continuousOn.enorm`, `continuousOn_const`, `isOpen_ball.measurableSet`… or
`(hf.continuousOn.enorm).measurable_piecewise`), equal to `‖f‖ₑ` on `D(w, R)`.
For `0 < s < R`: `f` is `DiffContOnCl` on `ball w s` (`DifferentiableOn.diffContOnCl` with
`closure_ball ⊆ D(w,R) ⊆ 𝔻`), so `circleAverage f w s = f w` (`DiffContOnCl.circleAverage`, `abs_of_pos`),
and `‖f w‖ ≤ circleAverage ‖f‖ w s` (`Real.norm_circleAverage_le_circleAverage_norm`); in ENNReal
`ofReal(2π)‖f w‖ₑ ≤ ∫⁻_{θ ∈ (0,2π]} ‖f(circleMap w s θ)‖ₑ` (`Real.circleAverage_def`,
`intervalIntegral.integral_of_le`, `ofReal_integral_eq_lintegral_ofReal` with the continuous integrand,
`ofReal_norm_eq_enorm`). By `OC.lintegral_ball_eq_lintegral_circle w R`:
`∫⁻_{D(w,R)} ‖f‖ₑ = ∫⁻_{s ∈ (0,R)} ofReal s ∫⁻_θ g(circleMap w s θ) ≥ ∫⁻_{(0,R)} ofReal s · ofReal(2π)‖f w‖ₑ
= ofReal(R²/2)·ofReal(2π)·‖f w‖ₑ` (`setLIntegral_mono`, `lintegral_mul_const`, `OC.lintegral_Ioo_ofReal_id`)
`= ofReal(πR²)‖f w‖ₑ`.

### 9.2 `lintegral_enorm_le_bergmanRatio` (`λ ∈ (0,1)`, `hν`)
`s = κ = λ/(1 + λ) ∈ (0, 1/2)`; note `s/(1 − s) = λ`, `(1 + s)²/s² = (1 + 2λ)²/λ²`. For `w ∈ 𝔻`:
`D(w, sδ(w)) ⊆ 𝔻`, so by 9.1
`‖f w‖ₑ ≤ ofReal((πs²δ(w)²)⁻¹) ∫⁻_z 1_{‖z − w‖ < sδ(w)} ‖f z‖ₑ dA(z)` (`ENNReal.mul_le_iff_le_inv : r ≠ 0 → r ≠ ∞ → (r * a ≤ b ↔ a ≤ r⁻¹ * b)` with
`r = ofReal(πs²δ(w)²)`).
Integrate in `ν|𝔻` and swap (`lintegral_lintegral_swap`; `ν|𝔻` σ-finite by `sigmaFinite_restrict_disc hν`;
the integrand `(w, z) ↦ ofReal((πs²δ(w)²)⁻¹) 1_{S'}(w, z) g(z)` is measurable, `S' = {‖z − w‖ < s(1 − ‖w‖)}` open):
`∫⁻_𝔻 ‖f‖ₑ dν ≤ ∫⁻_z g(z) ∫⁻_{w ∈ 𝔻} 1_{S'}(w,z) ofReal((πs²δ(w)²)⁻¹) dν(w) dA(z)`. For `(w, z) ∈ S'`:
`z ∈ 𝔻`, `δ(z) < (1 + s)δ(w)` so `(πs²δ(w)²)⁻¹ < (1 + s)²/(πs²) · δ(z)^{−2}`, and `‖z − w‖ < λδ(z)`
(`norm_sub_lt_of_norm_sub_lt` (M13) with `ε = s`), i.e. `w ∈ D(z, λδ(z))`. Hence the inner integral is
`≤ (1 + 2λ)²/(πλ²) · ν_λ(z)`; and `g = 0` off `𝔻`.

### 9.3 `lintegral_bergmanRatio_le` (`λ ∈ (0,1)`, any `ν`)
If `ν(𝔻) = ∞` the right side is `∞` (the constant is positive). Otherwise `ν|𝔻` is finite, hence s-finite,
and Tonelli as in 9.2 applies: `∫⁻_𝔻 ν_λ = ∫⁻_{w ∈ 𝔻} ∫⁻_{z ∈ 𝔻} 1_{‖w−z‖ < λδ(z)} δ(z)^{−2} dA(z) dν(w)` (for `z ∈ 𝔻`,
`D(z, λδ(z)) ⊆ 𝔻` so `ν(D) = (ν|𝔻)(D)`). For such `(z, w)`: `δ(w) < (1 + λ)δ(z)`, so
`δ(z)^{−2} < (1+λ)²δ(w)^{−2}`, and `‖z − w‖ < λδ(z) ≤ λ(δ(w) + ‖z − w‖)` gives
`z ∈ D(w, λ/(1−λ)·δ(w))`. Inner `≤ (1+λ)²δ(w)^{−2} · π(λ/(1−λ))²δ(w)² = π(1+λ)²λ²/(1−λ)²`.

### 9.4 `measure_disc_lt_top_of_bergmanRatio` (`λ ∈ (0,1)`, `1 ≤ p`)
`ν` is locally finite on `𝔻` (6.0), so `ν|𝔻` is σ-finite (`sigmaFinite_restrict_disc`). Lower bound: as in 9.3 but for `z ∈ D(w, κδ(w))` (`κ = λ/(1+λ)`): `‖w − z‖ < λδ(z)` and
`δ(z) < (1 + κ)δ(w)`, so the inner integral is `≥ πκ²δ(w)² · (1+κ)^{−2}δ(w)^{−2} = πλ²/(1 + 2λ)²`, i.e.
`πλ²/(1+2λ)² · ν(𝔻) ≤ ∫⁻_𝔻 ν_λ`. Upper bound: for `p = 1` the hypothesis; for `p > 1`, Hölder with
`1` on the finite measure space `(𝔻, dA)`: `∫ ν_λ ≤ (∫ν_λ^p)^{1/p} π^{1−1/p}`
(`ENNReal.lintegral_mul_le_Lp_mul_Lq` with `Real.HolderConjugate.conjExponent`, `lintegral_const`,
`Complex.volume_ball`). Conclude `ν(𝔻) < ∞`.

### 9.5 (deleted) `enorm_le_eLpNormEssSup`
The pointwise bound `|f(z)| ≤ ‖f‖_{L^∞(𝔻)}` is not needed (rv7 F2): 9.6 uses the a.e. bound
`ae_le_eLpNormEssSup : ∀ᵐ w ∂(volume.restrict disc), ‖f w‖ₑ ≤ eLpNormEssSup f (volume.restrict disc)`
with `lintegral_mono_ae`.

### 9.6 `theorem4_4_ac` (`(ofReal p).HolderConjugate q`, one `λ ∈ (0,1)` with `∫ν_λ^p < ∞`)
*Measurability of `ν_λ`* (used here, in 6.0 and in 9.4; rv7 F7). For `λ > 0` and `z ∈ 𝔻`,
`ν_λ(z) = localMaximal disc λ ν z / ofReal((1 − ‖z‖)²)` (`localMaximal_disc_eq hλ ν hz`, M13). The right
side is measurable on `ℂ` (`(BrOC.measurable_localMaximal disc λ ν).div` (M00) with the measurable
denominator `(by fun_prop : Measurable fun z : ℂ ↦ (1 − ‖z‖) ^ 2).ennreal_ofReal`), so `ν_λ` is
a.e.-measurable for `volume.restrict disc`: `AEMeasurable.congr` with
`(ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ …)`. No lower-semicontinuity lemma is needed.
`hν` is derived from `ha` (6.0; `p ≥ 1` from `hpq`). From `hpq`: `(ofReal p)⁻¹ + q⁻¹ = 1` (`ENNReal.HolderConjugate.inv_add_inv_eq_one`). Two cases.
- `ofReal p = 1` (then `q⁻¹ = 0`, `q = ∞`, and `p = 1`): `C = C₁ · (∫ν_λ).toReal` with
  `C₁ = (1+2λ)²/(πλ²)`. By 9.2 and `ae_le_eLpNormEssSup` (a.e. on `𝔻`),
  `∫|f|dν ≤ C₁ ∫_𝔻 ‖f‖ₑ ν_λ ≤ C₁ ‖f‖_∞ ∫ν_λ` (`lintegral_mono_ae`; then `lintegral_const_mul''` with
  the a.e.-measurability of `ν_λ` above, since the constant `‖f‖_∞` may be `∞`; `eLpNorm_exponent_top`), and `∫ν_λ = ∫ν_λ^1 < ∞` (`ENNReal.rpow_one`).
- `ofReal p ≠ 1`: then `ofReal p > 1` (from `(ofReal p)⁻¹ < 1`), `p > 1`, `q = ofReal(p/(p−1))` finite
  (`q⁻¹ = 1 − 1/p`), `q.toReal = p/(p−1)` and `(q.toReal).HolderConjugate p`. Hölder
  (`ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict disc) hqp` with `AEMeasurable` of `‖f‖ₑ`
  (`hf.continuousOn.aemeasurable isOpen_ball.measurableSet`) and of `ν_λ` (above)):
  `∫‖f‖ₑ ν_λ ≤ (∫‖f‖ₑ^{q'})^{1/q'} (∫ ν_λ^p)^{1/p} = eLpNorm f q · (∫ν_λ^p)^{1/p}`
  (`eLpNorm_eq_lintegral_rpow_enorm_toReal` with `q ≠ 0, ∞`). `C = C₁ · ((∫ν_λ^p)^{1/p}).toReal`.
In both cases `ENNReal.ofReal_mul`, `ENNReal.ofReal_toReal` (finite).

## 10. `Disc/Theorem44.lean` §5 — the counterexample for `p = 1`

`ν = ∑_k 2^{−k} δ_{ρ_k}`, `ρ_k = 1 − e^{−2^k}/2 ∈ [1 − 1/(2e), 1) ⊆ [1/2, 1)`;
`log(1/(2(1 − ρ_k))) = log(e^{2^k}) = 2^k`.

### 10.1 `lintegral_berezinKernel_ge` (`ρ < 1`)
If `ρ < 1/2`, then `2(1 − ρ) > 1`, the logarithm is negative and the left side is `ofReal` of a
negative number, i.e. `0`. Let `1/2 ≤ ρ < 1`. Region `R = {x + iy : 1/2 < x < ρ, |y| < 1 − x}`. For `z ∈ R`:
- `‖z‖² = x² + y² < x² + (1−x)² = 1 − 2x(1 − x) < 1`, so `R ⊆ 𝔻`;
- `1 − ‖z‖² > 2x(1 − x) ≥ 1 − x` (as `x ≥ 1/2`), so `(1 − ‖z‖²)² ≥ (1 − x)²`;
- `‖1 − zρ‖ ≤ (1 − xρ) + |y|ρ ≤ (1 − x²) + (1 − x) ≤ 3(1 − x)` (`xρ ≥ x²` as `ρ > x`;
  `Complex.norm_le_abs_re_add_abs_im` with `re = 1 − xρ`, `im = −yρ`);
so the integrand is `≥ 1/(81(1 − x)²)`. Change variables `ℂ ≅ ℝ × ℝ`
(`Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp`/`MeasurePreserving.lintegral_comp_emb`,
`Measure.volume_eq_prod`, `lintegral_prod`): `∫⁻_𝔻 ≥ ∫⁻_{x ∈ (1/2, ρ)} ∫⁻_{y ∈ (x−1, 1−x)} ofReal(1/(81(1−x)²))
= ∫⁻_{(1/2,ρ)} ofReal(2/(81(1 − x)))` (`setLIntegral_const`, `Real.volume_Ioo`)
`= ofReal((2/81)(log(1/2) − log(1 − ρ)))` (`ofReal_integral_eq_lintegral_ofReal`; `∫_{1/2}^ρ (1−x)⁻¹ dx`
by `intervalIntegral.integral_comp_sub_left` and `integral_inv_of_pos`), and
`log(1/2) − log(1−ρ) = log(1/(2(1−ρ)))` (`Real.log_div`, `Real.log_mul`).

### 10.2 `isFiniteMeasure_berezinCounterexample`, `berezinCounterexample_compl_disc`
`ν univ = ∑' k, 2⁻¹^k = 2` (`Measure.sum_apply`, `Measure.smul_apply`, `Measure.dirac_apply_of_mem`,
`ENNReal.tsum_geometric`, `ENNReal.one_sub_inv_two`, `inv_inv`). `ν(𝔻ᶜ) = ∑' 2⁻¹^k · 1_{𝔻ᶜ}(ρ_k) = 0`
since `ρ_k ∈ 𝔻` (`‖(ρ_k : ℂ)‖ = |ρ_k| = ρ_k < 1`, `Complex.norm_real`).

### 10.3 `lintegral_berezin_berezinCounterexample`
`berezin ν z = ∑' k 2^{−k} ofReal((1 − |z|²)²/‖1 − zρ_k‖⁴)` (restrict the sum measure to `𝔻`:
`Measure.restrict_sum`/`lintegral_sum_measure`, `lintegral_smul_measure`, `lintegral_dirac`/
`setLIntegral_dirac`, `ρ_k ∈ 𝔻`, `Complex.conj_ofReal`). `∫⁻_𝔻 berezin ν = ∑' k 2^{−k} ∫⁻_𝔻 ofReal(…)`
(`lintegral_tsum` (measurable summands), `lintegral_const_mul`) `≥ ∑' k 2^{−k} · ofReal((2/81)·2^k) = ∑' 2/81 = ∞`
(10.1; `ENNReal.tsum_const_eq_top_of_ne_zero`/`ENNReal.tsum_eq_top_of_eq_top`… e.g.
`ENNReal.tsum_const_eq_top_of_ne_zero` after `2^{−k}·ofReal(2·2^k/81) = ofReal(2/81)`).

### 10.4 `BrOC.theorem4_4_e_one_counterexample`
`ν = berezinCounterexample`. Finite (10.2), so `hν` holds (`measure_lt_top`). (a) for every `λ`: 9.3
(`lintegral_bergmanRatio_le hλ ν`) with `ν(𝔻) < ∞`. (b): `theorem4_4` with `p = 1` (first conjunct, TFAE
item 2 ⇒ item 3 in the 1-based numbering of the statement, i.e. `(…).1.out 1 2` in 0-based `List.TFAE.out`
indices, as in §7; `ENNReal.ofReal_one`, `ENNReal.rpow_one` to
match `^ (1:ℝ)`). (c) with `q = ⊤`: `(ENNReal.ofReal 1).HolderConjugate ⊤` (`ENNReal.ofReal_one`,
`ENNReal.HolderConjugate.one_top` or by `⟨by simp⟩`), and the fourth (last) conjunct of `theorem4_4`
(`(theorem4_4 le_rfl hν).2.2.2`).
`∫ν̃ = ∞`: 10.3.

## 11. `BrOC.theorem4_4` (assembly)
First conjunct: `theorem4_4_ab hp hν` (the items are definitionally those of `theorem4_4_ab` after unfolding
`bergmanRatio`, `weightedMeasure`; `simpa only [bergmanRatio, weightedMeasure]`). Second ((e) ⇒ (a), every
`p ≥ 1`): `theorem4_4_ea (zero_le_one.trans hp)` (8.1a; `simpa only [bergmanRatio]`). Third (`1 < p`):
`theorem4_4_ae`. Fourth: given `q`, `hpq`, (a∀): apply
`theorem4_4_ac hpq (λ := 1/2) ⟨by norm_num, by norm_num⟩ (ha _ …)`.

---

## 12. Lean statements

(Verbatim from the scaffold, proofs omitted.)

### `BrunaOrtegaCerda/Disc/Dyadic.lean`

```lean
open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology

noncomputable section

namespace BrOC

namespace Disc

/-! ## §1 The argument in `(0, 2π]` and polar coordinates -/

/-- `arg02pi z ∈ (0, 2π]`. -/
theorem arg02pi_mem_Ioc (z : ℂ) : arg02pi z ∈ Ioc 0 (2 * Real.pi)

/-- `z = |z| e^{i arg02pi z}`. -/
theorem norm_mul_exp_arg02pi_mul_I (z : ℂ) : (‖z‖ : ℂ) * exp (arg02pi z * I) = z

/-- On the circle of radius `s > 0`, `arg02pi (s e^{iθ}) = θ` for `θ ∈ (0, 2π]`. -/
theorem arg02pi_circleMap {s θ : ℝ} (hs : 0 < s) (hθ : θ ∈ Ioc 0 (2 * Real.pi)) :
    arg02pi (circleMap 0 s θ) = θ

theorem measurable_arg02pi : Measurable arg02pi

theorem measurableSet_dyadicRegion (k j : ℕ) : MeasurableSet (dyadicRegion k j)

theorem measurableSet_dyadicAnnulus (k : ℕ) : MeasurableSet (dyadicAnnulus k)

/-! ## §2 The partition of `𝔻 ∖ {0}` -/

theorem dyadicRegion_subset_dyadicAnnulus (k j : ℕ) : dyadicRegion k j ⊆ dyadicAnnulus k

theorem dyadicAnnulus_subset_disc (k : ℕ) : dyadicAnnulus k ⊆ disc

/-- On the annulus of index `k`, `2^{−k−1} ≤ 1 − |z| < 2^{−k}`. -/
theorem one_sub_norm_mem_of_mem_dyadicAnnulus {k : ℕ} {z : ℂ} (hz : z ∈ dyadicAnnulus k) :
    (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - ‖z‖ ∧ 1 - ‖z‖ < (2 : ℝ)⁻¹ ^ k

/-- The origin lies in no dyadic annulus (hence in no dyadic region). -/
theorem zero_notMem_dyadicAnnulus (k : ℕ) : (0 : ℂ) ∉ dyadicAnnulus k

/-- Every `z ∈ 𝔻 ∖ {0}` lies in some dyadic annulus. -/
theorem exists_mem_dyadicAnnulus {z : ℂ} (hz : z ∈ disc) (hz0 : z ≠ 0) :
    ∃ k, z ∈ dyadicAnnulus k

/-- `T_{kj} = ∅` unless `1 ≤ j ≤ 2^k`. -/
theorem dyadicRegion_eq_empty {k j : ℕ} (hj : j ∉ Finset.Icc 1 (2 ^ k)) :
    dyadicRegion k j = ∅

/-- The annulus of index `k` is the union of the `2^k` regions `T_{kj}`. -/
theorem dyadicAnnulus_eq_biUnion (k : ℕ) :
    dyadicAnnulus k = ⋃ j ∈ Finset.Icc 1 (2 ^ k), dyadicRegion k j

theorem disjoint_dyadicAnnulus {k k' : ℕ} (h : k ≠ k') :
    Disjoint (dyadicAnnulus k) (dyadicAnnulus k')

theorem disjoint_dyadicRegion {k j k' j' : ℕ} (h : (k, j) ≠ (k', j')) :
    Disjoint (dyadicRegion k j) (dyadicRegion k' j')

/-! ## §3 Size of the regions and their neighbourhoods -/

/-- `diam T_{kj} ≤ 7 · 2^{−k}` (chord ≤ arc). -/
theorem norm_sub_le_of_mem_dyadicRegion {k j : ℕ} {w w' : ℂ} (hw : w ∈ dyadicRegion k j)
    (hw' : w' ∈ dyadicRegion k j) : ‖w - w'‖ ≤ 7 * (2 : ℝ)⁻¹ ^ k

/-- On the circle of radius `s > 0`, membership in `T_{kj}` is a product condition on `(s, θ)`. -/
theorem circleMap_mem_dyadicRegion_iff {s θ : ℝ} (hs : 0 < s) (hθ : θ ∈ Ioc 0 (2 * Real.pi))
    (k j : ℕ) :
    circleMap 0 s θ ∈ dyadicRegion k j ↔
      s ∈ Ioc (1 - (2 : ℝ)⁻¹ ^ k) (1 - (2 : ℝ)⁻¹ ^ (k + 1)) ∧
        θ ∈ Ioc (((j : ℝ) - 1) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi)
          ((j : ℝ) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi)

/-- The area of a dyadic region (polar coordinates). -/
theorem volume_dyadicRegion {k j : ℕ} (hj : j ∈ Finset.Icc 1 (2 ^ k)) :
    volume (dyadicRegion k j) = ENNReal.ofReal (Real.pi * (2 : ℝ)⁻¹ ^ k *
      ((1 - (2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 - (1 - (2 : ℝ)⁻¹ ^ k) ^ 2))

/-- `|T_{kj}| ≥ (π/4) 2^{−2k}`. -/
theorem volume_dyadicRegion_ge {k j : ℕ} (hj : j ∈ Finset.Icc 1 (2 ^ k)) :
    ENNReal.ofReal (Real.pi / 4 * (2 : ℝ)⁻¹ ^ (2 * k)) ≤ volume (dyadicRegion k j)

/-- The `c 2^{−k}`-neighbourhood `⋃_{w ∈ T_{kj}} D(w, c 2^{−k})` of a dyadic region. -/
def dyadicNbhd (c : ℝ) (k j : ℕ) : Set ℂ :=
  ⋃ w ∈ dyadicRegion k j, ball w (c * (2 : ℝ)⁻¹ ^ k)

theorem isOpen_dyadicNbhd (c : ℝ) (k j : ℕ) : IsOpen (dyadicNbhd c k j)

/-- `|U| ≤ π (7 + c)² 2^{−2k}` for the `c 2^{−k}`-neighbourhood `U` of `T_{kj}`. -/
theorem volume_dyadicNbhd_le (c : ℝ) (k j : ℕ) :
    volume (dyadicNbhd c k j) ≤ ENNReal.ofReal (Real.pi * (7 + c) ^ 2 * (2 : ℝ)⁻¹ ^ (2 * k))

/-- For `c < 1/2` the neighbourhood stays inside `𝔻`. -/
theorem dyadicNbhd_subset_disc {c : ℝ} (hc : c < 1 / 2) (k j : ℕ) : dyadicNbhd c k j ⊆ disc

/-- `D(w, c(1 − |w|)) ⊆ U` for `w ∈ T_{kj}`. -/
theorem ball_subset_dyadicNbhd (c : ℝ) {k j : ℕ} {w : ℂ} (hw : w ∈ dyadicRegion k j) :
    ball w (c * (1 - ‖w‖)) ⊆ dyadicNbhd c k j

/-- A point of the `c 2^{−k}`-neighbourhood of `T_{kj}`, `c ≤ 1`, has `(1 − |z|)/2 < 2^{−k}`. -/
theorem half_one_sub_norm_lt_of_mem_dyadicNbhd {c : ℝ} (hc : c ≤ 1) {k j : ℕ} {z : ℂ}
    (hz : z ∈ dyadicNbhd c k j) : (1 - ‖z‖) / 2 < (2 : ℝ)⁻¹ ^ k

/-- If `T_{kj}` meets `D(z, λ(1 − |z|))`, then `z` lies in the `(1 − λ)⁻¹ 2^{−k}`-neighbourhood
of `T_{kj}`. -/
theorem mem_dyadicNbhd_of_nonempty {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {k j : ℕ} {z : ℂ}
    (h : (dyadicRegion k j ∩ ball z (lam * (1 - ‖z‖))).Nonempty) :
    z ∈ dyadicNbhd (1 - lam)⁻¹ k j

/-- If `z` lies in the `λ/(2(1 + λ)) 2^{−k}`-neighbourhood of `T_{kj}`, then `T_{kj}` meets
`D(z, λ(1 − |z|))`. -/
theorem nonempty_of_mem_dyadicNbhd {lam : ℝ} (hlam : 0 < lam) {k j : ℕ} {z : ℂ}
    (hz : z ∈ dyadicNbhd (lam / (2 * (1 + lam))) k j) :
    (dyadicRegion k j ∩ ball z (lam * (1 - ‖z‖))).Nonempty

/-! ## §4 Bounded overlap -/

/-- **Packing.** At most `3364/(1 − λ)²` dyadic regions meet a disc `D(z, λ(1 − |z|))`. -/
theorem card_le_of_nonempty_inter_ball {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (s : Finset (ℕ × ℕ))
    (hs : ∀ kj ∈ s, (dyadicRegion kj.1 kj.2 ∩ ball z (lam * (1 - ‖z‖))).Nonempty) :
    (s.card : ℝ) ≤ 3364 / (1 - lam) ^ 2

/-- **Bounded overlap** of the neighbourhoods `U_{kj} = dyadicNbhd (λ/(2(1 + λ))) k j`. -/
theorem tsum_indicator_dyadicNbhd_le {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (z : ℂ) :
    ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (2 ^ k),
        (dyadicNbhd (lam / (2 * (1 + lam))) k j).indicator (1 : ℂ → ℝ≥0∞) z ≤
      ENNReal.ofReal (3364 / (1 - lam) ^ 2)

/-! ## §5 The two inequalities -/

/-- **Finite covering.** For `1/2 ≤ |z| < 1`, the disc `D(z, λ(1 − |z|))` is covered by the
finitely many dyadic regions that meet it. -/
theorem exists_finset_dyadicRegion_cover {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ disc) (hz2 : 1 / 2 ≤ ‖z‖) :
    ∃ S : Finset (ℕ × ℕ), (∀ kj ∈ S, kj.2 ∈ Finset.Icc 1 (2 ^ kj.1) ∧
        (dyadicRegion kj.1 kj.2 ∩ ball z (lam * (1 - ‖z‖))).Nonempty) ∧
      ball z (lam * (1 - ‖z‖)) ⊆ ⋃ kj ∈ S, dyadicRegion kj.1 kj.2

/-- **`(⇐)`, pointwise.** For `1/2 ≤ |z| < 1`,
`μ*_λ(z)^p ≤ M^{p−1} ∑_{k,j} μ(T_{kj})^p 1_{U'_{kj}}(z)`, `M = 3364/(1 − λ)²`,
`U'_{kj} = dyadicNbhd ((1 − λ)⁻¹) k j`. -/
theorem localMaximal_rpow_le_tsum {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ} (hp : 1 ≤ p)
    (μ : Measure ℂ) {z : ℂ} (hz : z ∈ disc) (hz2 : 1 / 2 ≤ ‖z‖) :
    localMaximal disc lam μ z ^ p ≤ ENNReal.ofReal ((3364 / (1 - lam) ^ 2) ^ (p - 1)) *
      ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (2 ^ k),
        μ (dyadicRegion k j) ^ p * (dyadicNbhd (1 - lam)⁻¹ k j).indicator (1 : ℂ → ℝ≥0∞) z

/-- **`(⇐)`, the compact part.** `∫_{|z| < 1/2} (μ*_λ)^p < ∞` for `μ` locally finite on `𝔻`. -/
theorem lintegral_localMaximal_rpow_ball_half_lt_top {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {p : ℝ} (hp : 0 ≤ p) {μ : Measure ℂ} (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∫⁻ z in ball (0 : ℂ) (1 / 2), localMaximal disc lam μ z ^ p < ∞

/-- **`(⇐)`, the boundary part.**
`∫_{1/2 ≤ |z| < 1} (μ*_λ)^p ≤ C ∑_k 2^{−2k} ∑_j μ(T_{kj})^p`. -/
theorem lintegral_localMaximal_rpow_le_dyadic {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ}
    (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ,
      ∫⁻ z in disc \ ball (0 : ℂ) (1 / 2), localMaximal disc lam μ z ^ p ≤
        ENNReal.ofReal C * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
          ∑ j ∈ Finset.Icc 1 (2 ^ k), μ (dyadicRegion k j) ^ p

/-- **`(⇒)`, one region (Tonelli).**
`μ(T_{kj}) ≤ 16(1 + λ)²/(πλ²) · 2^{2k} ∫_{U_{kj}} μ*_λ`. -/
theorem measure_dyadicRegion_le_lintegral {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) (k j : ℕ) :
    μ (dyadicRegion k j) ≤ ENNReal.ofReal (16 * (1 + lam) ^ 2 / (Real.pi * lam ^ 2)) *
      (2 : ℝ≥0∞) ^ (2 * k) *
        ∫⁻ z in dyadicNbhd (lam / (2 * (1 + lam))) k j, localMaximal disc lam μ z

/-- **`(⇒)`, one region with the power `p` (Hölder).**
`2^{−2k} μ(T_{kj})^p ≤ C ∫_{U_{kj}} (μ*_λ)^p`. -/
theorem rpow_measure_dyadicRegion_le {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ, (∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) →
      ∀ k j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) * μ (dyadicRegion k j) ^ p ≤
        ENNReal.ofReal C *
          ∫⁻ z in dyadicNbhd (lam / (2 * (1 + lam))) k j, localMaximal disc lam μ z ^ p

/-- **`(⇒)`.** `∑_k 2^{−2k} ∑_j μ(T_{kj})^p ≤ C ∫_𝔻 (μ*_λ)^p`. -/
theorem dyadic_le_lintegral_localMaximal {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ}
    (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Measure ℂ,
      ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) * ∑ j ∈ Finset.Icc 1 (2 ^ k), μ (dyadicRegion k j) ^ p ≤
        ENNReal.ofReal C * ∫⁻ z in disc, localMaximal disc lam μ z ^ p

end Disc

/-- **§4.4** (p. 585). For `0 < λ < 1`, `1 ≤ p` and a positive measure `μ` on `𝔻` (finite on
compact subsets of `𝔻`), `μ*_λ ∈ L^p(𝔻)` iff `∑_k 2^{−2k} ∑_{j=1}^{2^k} μ(T_{kj})^p < ∞`. -/
theorem dyadic_iff {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∫⁻ z in disc, localMaximal disc lam μ z ^ p < ∞ ↔
      ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        ∑ j ∈ Finset.Icc 1 (2 ^ k), μ (dyadicRegion k j) ^ p < ∞

end BrOC
```

### `BrunaOrtegaCerda/Disc/Theorem44.lean`

```lean
open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-! ## §1 The two measures -/

/-- `ν_λ(z) = (1 − |z|)^{−2} ν(D(z, λ(1 − |z|)))`, the function of Theorem 4.4 (a). -/
def bergmanRatio (ν : Measure ℂ) (lam : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)

/-- `μ_ν = (1 − |z|²)^{−2} ν` on `𝔻`, so that `(1 − |z|²)² Δu = ν` reads `Δu = μ_ν`. -/
def weightedMeasure (ν : Measure ℂ) : Measure ℂ :=
  (ν.restrict disc).withDensity fun z ↦ (ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2))⁻¹

/-- (a) for one `λ` forces `ν` to be finite on compact subsets of `𝔻` (`ν_λ < ∞` a.e. and M13's
`measure_lt_top_of_ae_localMaximal_lt_top`, since `ν_λ(z) = μ*_λ(z)/(1 − |z|)²` for `μ = ν`). -/
theorem measure_lt_top_of_bergmanRatio {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ}
    (hp : 0 < p) {ν : Measure ℂ} (h : ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞

/-- `μ_ν` is finite on compact subsets of `𝔻` when `ν` is. -/
theorem weightedMeasure_lt_top {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → weightedMeasure ν K < ∞

/-- `μ_ν(D(z, λ(1 − |z|))) ≤ (1 − λ)^{−2} ν_λ(z)`. -/
theorem weightedMeasure_ball_le {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (ν : Measure ℂ) {z : ℂ}
    (hz : z ∈ disc) :
    weightedMeasure ν (ball z (lam * (1 - ‖z‖))) ≤
      ENNReal.ofReal ((1 - lam)⁻¹ ^ 2) * bergmanRatio ν lam z

/-- `(2(1 + λ))^{−2} ν_λ(z) ≤ μ_ν(D(z, λ(1 − |z|)))`. -/
theorem le_weightedMeasure_ball {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (ν : Measure ℂ) {z : ℂ}
    (hz : z ∈ disc) :
    ENNReal.ofReal ((2 * (1 + lam))⁻¹ ^ 2) * bergmanRatio ν lam z ≤
      weightedMeasure ν (ball z (lam * (1 - ‖z‖)))

/-- `(μ_ν)*_λ ∈ L^p(𝔻)` iff `ν_λ ∈ L^p(𝔻)`, for each `λ ∈ (0, 1)`. -/
theorem lintegral_localMaximal_weightedMeasure_lt_top_iff {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {p : ℝ} (hp : 0 ≤ p) (ν : Measure ℂ) :
    ∫⁻ z in disc, localMaximal disc lam (weightedMeasure ν) z ^ p < ∞ ↔
      ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞

/-! ## §2 (a) ⟺ (b) -/

/-- **Theorem 4.4, (a)∃λ ⟺ (a)∀λ ⟺ (b)**, `1 ≤ p < ∞` (Theorem 3.1 for the disc). -/
theorem theorem4_4_ab {p : ℝ} (hp : 1 ≤ p) {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) :
    List.TFAE
      [∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞,
       ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞,
       ∃ u : ℂ → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict disc) ∧
         IsWeakLaplacian disc u (weightedMeasure ν)]

/-! ## §3 (a) ⟺ (e) -/

/-- **(e) ⇒ (a), pointwise**: `ν_λ(z) ≤ 81 ν̃(z)` for `λ ≤ 1`. -/
theorem bergmanRatio_le_berezin {lam : ℝ} (hlam : lam ≤ 1) (ν : Measure ℂ) {z : ℂ}
    (hz : z ∈ disc) : bergmanRatio ν lam z ≤ 81 * berezin ν z

/-- **(e) ⇒ (a)** for every `p ≥ 0` (in particular `p = 1`, where (a) ⇏ (e)): integrate
`bergmanRatio_le_berezin`. -/
theorem theorem4_4_ea {p : ℝ} (hp : 0 ≤ p) {ν : Measure ℂ}
    (he : ∫⁻ z in disc, berezin ν z ^ p < ∞) :
    ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞

/-- **(a) ⇒ (e), pointwise**: `ν̃(z) ≤ 4 ∫_𝔻 (1 − |ζ|²)²/|1 − ζ̄ z|² dμ_ν(ζ)` (the `u₂` of
Theorem 4.2 for `μ_ν`). -/
theorem berezin_le_u2 (ν : Measure ℂ) {z : ℂ} (hz : z ∈ disc) :
    berezin ν z ≤ 4 * ∫⁻ ζ in disc,
      ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂(weightedMeasure ν)

/-- **Theorem 4.4, (a) ⟺ (e)**, `1 < p < ∞`. -/
theorem theorem4_4_ae {p : ℝ} (hp : 1 < p) {ν : Measure ℂ} :
    (∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞) ↔
      ∫⁻ z in disc, berezin ν z ^ p < ∞

/-! ## §4 (a) ⇒ (c) -/

/-- **Sub-mean value property** of `|f|` for `f` holomorphic on `𝔻`:
`π R² |f(w)| ≤ ∫_{D(w, R)} |f|` when `D(w, R) ⊆ 𝔻`. -/
theorem enorm_le_setLIntegral_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disc) {w : ℂ} {R : ℝ}
    (hR : 0 < R) (hball : ball w R ⊆ disc) :
    ENNReal.ofReal (Real.pi * R ^ 2) * ‖f w‖ₑ ≤ ∫⁻ z in ball w R, ‖f z‖ₑ

/-- **The Carleson step**: `∫_𝔻 |f| dν ≤ (1 + 2λ)²/(πλ²) ∫_𝔻 |f| ν_λ dA` for `f` holomorphic on
`𝔻`, `λ ∈ (0, 1)`. -/
theorem lintegral_enorm_le_bergmanRatio {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f disc) :
    ∫⁻ w in disc, ‖f w‖ₑ ∂ν ≤ ENNReal.ofReal ((1 + 2 * lam) ^ 2 / (Real.pi * lam ^ 2)) *
      ∫⁻ z in disc, ‖f z‖ₑ * bergmanRatio ν lam z

/-- `∫_𝔻 ν_λ dA ≤ π(1 + λ)²λ²/(1 − λ)² · ν(𝔻)`, `λ ∈ (0, 1)`: (a) holds for `p = 1` whenever
`ν(𝔻) < ∞`. -/
theorem lintegral_bergmanRatio_le {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (ν : Measure ℂ) :
    ∫⁻ z in disc, bergmanRatio ν lam z ≤
      ENNReal.ofReal (Real.pi * (1 + lam) ^ 2 * lam ^ 2 / (1 - lam) ^ 2) * ν disc

/-- (a) forces `ν(𝔻) < ∞`: `πλ²/(1 + 2λ)² ν(𝔻) ≤ ∫_𝔻 ν_λ dA` and Hölder. -/
theorem measure_disc_lt_top_of_bergmanRatio {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ}
    (hp : 1 ≤ p) {ν : Measure ℂ} (h : ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞) :
    ν disc < ∞

/-- **Theorem 4.4, (a) ⇒ (c)**, `1 ≤ p < ∞`, `q` the conjugate exponent (`q = ∞` for `p = 1`):
`ν` is a Carleson measure for the Bergman space `L^q_a(𝔻)`. -/
theorem theorem4_4_ac {p : ℝ} {ν : Measure ℂ} {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (ha : ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞) :
    ∃ C : ℝ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f disc →
      ∫⁻ z in disc, ‖f z‖ₑ ∂ν ≤ ENNReal.ofReal C * eLpNorm f q (volume.restrict disc)

/-! ## §5 (a) ⇏ (e) for `p = 1` -/

/-- The counterexample `ν = ∑_k 2^{−k} δ_{ρ_k}`, `ρ_k = 1 − e^{−2^k}/2`. -/
def berezinCounterexample : Measure ℂ :=
  Measure.sum fun k : ℕ ↦
    ((2 : ℝ≥0∞)⁻¹ ^ k) • Measure.dirac (((1 - Real.exp (-(2 : ℝ) ^ k) / 2 : ℝ)) : ℂ)

/-- `∫_𝔻 (1 − |z|²)²/|1 − zρ|⁴ dA(z) ≥ (2/81) log(1/(2(1 − ρ)))` for `ρ < 1`
(trivial for `ρ < 1/2`; otherwise integrate over `{x + iy : 1/2 < x < ρ, |y| < 1 − x}`). -/
theorem lintegral_berezinKernel_ge {ρ : ℝ} (hρ : ρ < 1) :
    ENNReal.ofReal (2 / 81 * Real.log (1 / (2 * (1 - ρ)))) ≤
      ∫⁻ z in disc, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2 / ‖1 - z * (ρ : ℂ)‖ ^ 4)

/-- The counterexample is a finite measure carried by `𝔻`. -/
theorem isFiniteMeasure_berezinCounterexample : IsFiniteMeasure berezinCounterexample

theorem berezinCounterexample_compl_disc : berezinCounterexample discᶜ = 0

/-- Its Berezin symbol is not integrable. -/
theorem lintegral_berezin_berezinCounterexample :
    ∫⁻ z in disc, berezin berezinCounterexample z = ∞

end Disc

/-- **(a) ⇏ (e) for `p = 1`** (README §1, `fixed/SOURCE_DIFFERENCES.md` E-02): there is a finite
measure `ν` on `𝔻` satisfying (a) for every `λ`, (b) and (c) with `p = 1` (`q = ∞`), whose
Berezin symbol `ν̃` is not in `L¹(𝔻)`. -/
theorem theorem4_4_e_one_counterexample :
    ∃ ν : Measure ℂ, IsFiniteMeasure ν ∧ ν discᶜ = 0 ∧
      (∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
          ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2) < ∞) ∧
      (∃ u : ℂ → ℝ, MemLp u 1 (volume.restrict disc) ∧
        IsWeakLaplacian disc u
          ((ν.restrict disc).withDensity fun z ↦ (ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2))⁻¹)) ∧
      (∃ C : ℝ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f disc →
        ∫⁻ z in disc, ‖f z‖ₑ ∂ν ≤ ENNReal.ofReal C * eLpNorm f ⊤ (volume.restrict disc)) ∧
      ∫⁻ z in disc, berezin ν z = ∞

/-- **Theorem 4.4** (p. 585), in the corrected form (README §1). Let `ν` be a positive measure on
`𝔻`, finite on compact subsets of `𝔻`, and `1 ≤ p < ∞`. Write
`(a_λ)`: `z ↦ (1 − |z|)^{−2} ν(D(z, λ(1 − |z|)))` belongs to `L^p(𝔻)`. Then
* `(a_λ)` for some `λ ∈ (0, 1)`, `(a_λ)` for all `λ ∈ (0, 1)`, and (b) "there is `u ∈ L^p(𝔻)`
  with `(1 − |z|²)² Δu = ν`" are equivalent;
* (e) `ν̃ ∈ L^p(𝔻)` implies them, and for `1 < p` they are equivalent to (e) (for `p = 1`,
  (a) ⇏ (e): `theorem4_4_e_one_counterexample`);
* they imply (c): `ν` is a Carleson measure for the Bergman space `L^q_a(𝔻)`,
  `1/p + 1/q = 1`. -/
theorem theorem4_4 {p : ℝ} (hp : 1 ≤ p) {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) :
    List.TFAE
        [∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
            (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞,
         ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
            (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞,
         ∃ u : ℂ → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict disc) ∧
           IsWeakLaplacian disc u
             ((ν.restrict disc).withDensity fun z ↦ (ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2))⁻¹)] ∧
      ((∫⁻ z in disc, berezin ν z ^ p < ∞) →
        ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
          (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞) ∧
      (1 < p →
        ((∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
            (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞) ↔
          ∫⁻ z in disc, berezin ν z ^ p < ∞)) ∧
      ∀ q : ℝ≥0∞, (ENNReal.ofReal p).HolderConjugate q →
        (∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
            (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞) →
          ∃ C : ℝ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f disc →
            ∫⁻ z in disc, ‖f z‖ₑ ∂ν ≤ ENNReal.ofReal C * eLpNorm f q (volume.restrict disc)

end BrOC
```


---

## 13. NOTEBOOK candidates

All checked against the PDF render of p. 585 (PDF p. 16) and the TeX (ll. 832–886).

- **N14-1 (E, = E-02). Theorem 4.4 is false as printed.** p. 585, ll. 854–866. (d) fails for `ν = dA|𝔻`
  (finite): (a), (b), (c), (e) hold for every `p` (`ν_λ ≡ πλ²`, `u = −¼ log(1 − |z|²)`, `ν̃` bounded), while
  `T_ν = π Id` on `L²_a` (`∫ w^n (1 − z w̄)^{−2} dA(w) = π z^n`) is not compact. (e) fails for `p = 1`:
  formalized counterexample `BrOC.theorem4_4_e_one_counterexample` with `ν = ∑ 2^{−k} δ_{1 − e^{−2^k}/2}`:
  (a) for all `λ`, (b), (c) hold, `∫_𝔻 ν̃ dA = ∞` (each atom contributes `≥ 2/81`, 10.1). Only (a) ⇒ (e) fails
  at `p = 1`; (e) ⇒ (a) holds for every `p` (N14-11). Correct statement: (a) ⟺ (b) for `1 ≤ p < ∞`;
  (a) ⟺ (e) for `1 < p < ∞`, and (e) ⇒ (a) for all `p ≥ 1`; (a) ⟺ (c) [Lue1]; (d) needs the invariant measure.
- **N14-2 (T, = E-03). Berezin symbol**, p. 585, l. 846: `(1 − |ζ|²)²` → `(1 − |z|²)²` (Defs' `berezin`).
- **N14-3 (S/D). Hypotheses on `ν`** (p. 585, l. 851; (b) ll. 856–857). The paper assumes `ν` finite and "in `𝔻`". Formalized: `ν` finite on
  compact subsets of `𝔻` (`hν`, used only for (b) ⇒ (a) and for Tonelli); `ν(𝔻ᶜ)` is irrelevant. Each of
  (a), (c), (e) implies `ν(𝔻) < ∞` (`measure_disc_lt_top_of_bergmanRatio`; `ν̃(z) ≥ (1−|z|²)²ν(𝔻)/16`;
  `f ≡ 1` in (c)). (b) "`(1 − |z|²)² Δu = ν`" is formalized as `Δu = (1 − |z|²)^{−2} ν|𝔻` (equivalent: the
  multiplier is smooth and positive on `𝔻`, so it maps test functions onto test functions).
- **N14-4 (G). "For `0 < λ < 1`" in (a)** (p. 585, ll. 854–855, the second line of (a)) is ambiguous (some/all); both readings are formalized and shown
  equivalent (through Theorem 3.1).
- **N14-5 (S). §4.4 "using the independence in `λ`"** (p. 585, ll. 881–882): not needed. For every fixed
  `λ ∈ (0, 1)`, `μ*_λ ∈ L^p ⟺ ∑ 2^{−2k}∑_j μ(T_{kj})^p < ∞`, with constants depending on `λ`, by packing
  (`≤ 3364/(1 − λ)²` regions meet `D(z, λ(1 − |z|))`), Tonelli and Hölder. The paper's appeal to the
  independence in `λ` suggests comparing `μ(D(z, λ(1−|z|)))` with a single `μ(T_{kj})`, which is impossible
  for `λ < 1` (`diam T_{kj} ≈ 2π·2^{−k}` exceeds `2λ(1 − |z|)`); neighbouring regions are needed.
- **N14-6 (G). §4.4: the origin and local finiteness** (p. 585, ll. 876–880). The regions `T_{kj}` cover `𝔻 ∖ {0}` only. The
  equivalence needs `μ` finite on compact subsets of `𝔻` (counterexample `μ = ∞·δ₀`: dyadic sum `0`,
  `μ*_λ = ∞` on `D(0, λ/(1+λ))`). Implicit in "positive measure" (Radon), so G-minor.
- **N14-7 (S). (a) ⟺ (e) for `1 < p` and (a) ⇒ (c)** (p. 585, ll. 869–871) are cited ([Lue2], [Zhu], [Lue1]); they are proved
  here from Lemma 4.1 (via `ν̃ ≤ 4∫(1 − |ζ|²)²|1 − ζ̄z|^{−2} dμ_ν`), the pointwise bound `ν_λ ≤ 81ν̃`, and the
  sub-mean value property, with explicit constants.
- **N14-8 (T, editorial, = SOURCE_DIFFERENCES §3).** p. 585, l. 865: the printed label "e)" lost its parenthesis.
- **N14-9 (S). (a) at `p = 1` ⟺ `ν(𝔻) < ∞`** (p. 585, ll. 854–856; claimed in E-02): `πλ²/(1+2λ)² ν(𝔻) ≤ ∫ν_λ ≤
  π(1+λ)²λ²/(1−λ)² ν(𝔻)` (9.3, 9.4).
- **N14-10 (T, harmless; rv7).** p. 585, l. 843: "`B(z, w) = (1 − z w̄)^{−2}` is the Bergman kernel for 𝔻".
  With the unnormalized area measure `dA` used throughout the paper, the Bergman kernel is
  `π^{−1}(1 − z w̄)^{−2}`; the printed `T_ν` is `π` times the usual Toeplitz operator (hence `T_{dA} = π·Id`
  in N14-1). It affects only (d), which is not formalized.
- **N14-11 (S; part of N14-1; rv7 F1).** p. 585, Theorem 4.4 (e) at `p = 1`: the half (e) ⇒ (a) is true for
  every `p ≥ 1` (indeed `p ≥ 0`), by the pointwise inequality `(1 − |z|)^{−2} ν(D(z, λ(1 − |z|))) ≤ 81 ν̃(z)`,
  `λ ≤ 1` (8.1); formalized as the second conjunct of `BrOC.theorem4_4` (`Disc.theorem4_4_ea`). Only
  (a) ⇒ (e) fails at `p = 1` (N14-1).

---

## 14. Requests

- **M09**: `theorem4_4_ab` is proved from the pinned `BrOC.theorem3_1` (local-finiteness form); its
  implementation must `import BrunaOrtegaCerda.Theorem31`. If M09 adds a disc corollary, any form giving the
  TFAE for `Ω = disc` suffices.
- **README** (coordinator): dependency graph `M14 ◄─ M00 M09 M12 M13 OC(Polar)` (unchanged); §1 scope and the
  main-results row of Theorem 4.4: "(a)⟺(b) for `1 ≤ p < ∞`, (e)⇒(a) for `1 ≤ p < ∞`, (a)⇒(e) for
  `1 < p < ∞`, (a)⇒(c)" (`BrOC.theorem4_4` has the new second conjunct (e) ⇒ (a)).
- **M15–M17**: the dyadic geometry of `Disc/Dyadic.lean` §§1–3 (partition of `𝔻 ∖ {0}`, areas, diameters)
  is available; M17 uses it (`arg02pi_mem_Ioc`, `norm_mul_exp_arg02pi_mul_I`,
  `one_sub_norm_mem_of_mem_dyadicAnnulus`, `dyadicRegion_subset_dyadicAnnulus`, `dyadicRegion_eq_empty`,
  `dyadicAnnulus_subset_disc`, `zero_notMem_dyadicAnnulus`, `exists_mem_dyadicAnnulus`,
  `dyadicAnnulus_eq_biUnion`).
