# M03 — Hardy–Littlewood maximal theorem, tents, Carleson embedding, the `A`–`C` estimate ([CMS, §6])

**Lean files** (all in the namespace `BrOC.Harmonic`; each imports the previous one):
- `BrunaOrtegaCerda/Harmonic/LayerCake.lean`: one-dimensional power integrals, the `ℝ≥0∞` layer-cake
  formula, `L^p` duality (§§1–3).
- `BrunaOrtegaCerda/Harmonic/Maximal.lean`: the uncentered maximal operator, weak `(1,1)`, strong `(q,q)`
  (§§4–5).
- `BrunaOrtegaCerda/Harmonic/Tent.lean`: cones, tents, `C(ν)`, `N F`, `A(ν)`, the tent estimate, the Carleson
  embedding, the `A`–`C` estimate (§§6–9).

`LayerCake.lean` imports `BrunaOrtegaCerda.Basic` (a `module`, which imports `Defs` and Mathlib): it needs M00's
shared `ennreal_rpow_le_rpow_of_nonpos` (rv6 F4), and importing a module avoids the warning a plain file gets when
it imports `Mathlib` directly ("imports `Mathlib` … consider adding `module`"). No definition of `Defs` is used.

**Paper.** The paper does not prove anything of this module: it cites [CMS, §6] (Coifman–Meyer–Stein, tent
spaces) on p. 574 ("By [CMS, §6], `A(μ̃)` belongs to `L^p(ℝⁿ)`, `1 < p`, simultaneously with the function
`C(μ̃)`…") and again on p. 575 (proof of Lemma 3.2). README §2.7 decides to prove the direction that is used,
`‖A(ν)‖_p ≲ ‖C(ν)‖_p` for positive `ν`, with Vitali, the tent estimate, the Carleson embedding and duality.
This module does that, in a form localized to a set `U` (§9), which lets M04 drop the paper's tail estimate in
the proof of Lemma 3.2.

**Depends on.**
- M00: nothing (only the import, see above).
- Mathlib (all names checked with `#check` in this Mathlib, v4.36.0; `mul_le_mul_left'`/`mul_le_mul_right'`
  no longer exist — use `gcongr`, `mul_le_mul'`, or the unprimed `mul_le_mul_left`/`mul_le_mul_right`):
  `Vitali.exists_disjoint_subfamily_covering_enlargement_ball`, `Set.PairwiseDisjoint.countable_of_isOpen`,
  `measure_biUnion_le`, `lintegral_biUnion`, `Monotone.measure_iUnion` (continuity from below for arbitrary
  sets), `Measure.addHaar_ball_of_pos`, `Metric.measure_ball_pos`, `measure_ball_lt_top`,
  `Metric.diam_ball_eq`, `Metric.diam_mono`, `Metric.diam_ball`, `Metric.isBounded_ball`,
  `IsOpen.lowerSemicontinuous_indicator`, `lowerSemicontinuous_iSup`, `LowerSemicontinuous.measurable`,
  `MeasureTheory.lintegral_eq_lintegral_measure_ofReal_le` (layer cake for `ℝ≥0∞`-valued functions, `≤`),
  `lintegral_withDensity_eq_lintegral_mul`, `withDensity_apply`, `lintegral_lintegral_swap`,
  `Measurable.lintegral_prod_right'`, `ENNReal.lintegral_mul_le_Lp_mul_Lq` (Hölder),
  `Real.HolderConjugate.conjExponent`, `Real.HolderConjugate.{symm, lt, sub_one_mul_conj, inv_add_inv_eq_one,
  sub_one_pos}`, `integral_rpow`, `integral_Ioi_rpow_of_lt`, `integrableOn_Ioi_rpow_of_lt`,
  `intervalIntegral.integrableOn_Ioo_rpow_iff`, `ofReal_integral_eq_lintegral_ofReal`,
  `hasFiniteIntegral_iff_ofReal`, `MeasureTheory.Ioo_ae_eq_Ioc`, `setLIntegral_congr`, `lintegral_indicator`,
  `lintegral_indicator_const`, `setLIntegral_const`, `setLIntegral_mono'`, `setLIntegral_le_lintegral`,
  `lintegral_mono_set`, `setLIntegral_eq_of_support_subset`, `lintegral_const_mul`, `lintegral_const_mul'`,
  `lintegral_mul_const`, `lintegral_add_left`, `lintegral_iSup`, `lintegral_congr_ae`, `spanningSets`,
  `monotone_spanningSets`, `iUnion_spanningSets`, `measure_spanningSets_lt_top`, `ENNReal.orderIsoRpow`,
  `OrderIso.map_iSup`, `ENNReal.rpow_neg`, `ENNReal.inv_le_inv`, `ENNReal.rpow_le_rpow`,
  `ENNReal.rpow_add`, `ENNReal.rpow_add_of_nonneg`, `ENNReal.rpow_mul`, `ENNReal.mul_rpow_of_nonneg`,
  `ENNReal.rpow_natCast`, `ENNReal.ofReal_rpow_of_pos`, `ENNReal.ofReal_rpow_of_nonneg`,
  `ENNReal.top_rpow_of_pos`, `ENNReal.zero_rpow_of_neg`, `ENNReal.ofReal_lt_iff_lt_toReal`,
  `ENNReal.ofReal_toReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_pow`, `ENNReal.ofReal_ofNat`,
  `ENNReal.lt_div_iff_mul_lt`, `ENNReal.le_div_iff_mul_le`, `ENNReal.div_le_of_le_mul`,
  `ENNReal.mul_le_mul_iff_left`, `ENNReal.mul_le_iff_le_inv`, `ENNReal.mul_div_cancel`, `ENNReal.add_div`,
  `ENNReal.sub_half`, `ENNReal.half_le_self`, `ENNReal.sub_lt_of_lt_add`, `ENNReal.ofReal_inv_of_pos`,
  `ENNReal.zero_div`, `ENNReal.tsum_mul_left`, `ENNReal.tsum_le_tsum`, `ENNReal.iSup_natCast`, `Real.rpow_add`,
  `Real.rpow_natCast`, `Real.mul_rpow`, `Real.zero_rpow`, `Real.rpow_nonneg`, `le_self_pow₀`, `lt_iSup_iff`,
  `iSup_pos`, `iSup_neg`, `Set.indicator_le_self`, `Set.indicator_mul_right`, `Set.support_indicator_subset`,
  `Metric.nonempty_ball`, `Metric.ball_eq_empty`, `Metric.ball_subset_ball`, `Metric.ball_subset_ball'`,
  `isOpen_lt`, `isClosed_le`, `isClosed_biInter`, `measurableSet_lt`, `measurableSet_le`, `exists_nat_ge`.

**Provides** (used by M04, and available to M06/M09 for any other maximal-function argument):
`BrOC.Harmonic.{lintegral_Ioo_rpow, lintegral_Ioi_rpow,
lintegral_Ioo_rpow_eq_top, rpow_eq_lintegral_indicator, lintegral_Ioi_indicator_rpow,
lintegral_rpow_eq_lintegral_meas_lt, lintegral_rpow_le_of_forall_lintegral_mul_le}` (LayerCake;
`lintegral_Ioo_rpow` and `lintegral_Ioi_rpow` were moved to M00's `Basic.lean` in the quality pass, so
that the module file `Foundations/Radial.lean` shares them);
`BrOC.Harmonic.{ballMaximal, hlMaximal, le_ballMaximal, lowerSemicontinuous_ballMaximal,
measurable_ballMaximal, measurable_hlMaximal, le_hlMaximal, hlMaximal_add_le, hlMaximal_le_of_le,
exists_disjoint_volume_biUnion_le, mul_volume_lt_hlMaximal_le, mul_volume_lt_hlMaximal_le_indicator, lintegral_hlMaximal_rpow_le}` (Maximal);
`BrOC.Harmonic.{cone, tent, nontangential, carlesonFn, ballAverage, coneIntegral, mem_cone_iff_mem_ball,
tent_subset_pos, tent_mono, lowerSemicontinuous_nontangential, measurableSet_cone, measurableSet_tent,
measurable_nontangential, tent_ball_subset, measurable_carlesonFn, measure_tent_ball_le,
measurable_ballAverage, nontangential_ballAverage_le, measurable_coneIntegral,
coneIntegral_prod_withDensity, measure_tent_five_le,
measure_tent_le_of_le, measure_tent_le, lintegral_le_carlesonFn_mul_nontangential,
lintegral_coneIntegral_mul, lintegral_coneIntegral_mul_le, lintegral_coneIntegral_rpow_le}` (Tent).

---

## 0. Overview, conventions, differences from the paper

**What is proved.** For `1 < p < ∞` there is `C = C(p, E)` such that for every s-finite measure `ν` on
`E × ℝ` and every `U ⊆ E` with `ν((tent U)ᶜ) = 0`,

  `∫_E A(ν)^p ≤ C ∫_U C(ν)^p`,  `A(ν)(x) = ∫_{|x−y|<t} t^{−n} dν(y,t)`,  `C(ν)(x) = sup_{B ∋ x} ν(T̂(B))/|B|`

(`lintegral_coneIntegral_rpow_le`). With `U = E` this is the direction of [CMS, §6] used in the proof of
Theorem 2.1; with `U = B(a, 3ε)` it gives Lemma 3.2 without the paper's tail estimate (M04).

**Route** (README §2.7): pair `A(ν)` with a test function `g ≥ 0` (Tonelli gives `∫ A(ν) g = ω ∫ avg g dν`),
Carleson embedding `∫ F dν ≤ 5ⁿ ∫ C(ν) N F` (layer cake + tent estimate `ν(T̂(O)) ≤ 5ⁿ ∫_O C(ν)` by Vitali),
`N(avg g) ≤ M g`, Hölder, the maximal theorem in `L^{p'}` (weak `(1,1)` by Vitali, strong `(q,q)` by the
layer cake formula), and duality.

**Conventions.**
- `E` is a finite-dimensional real inner product space with its Borel σ-algebra and `volume`;
  `n = finrank ℝ E`. `ω := volume (ball (0 : E) 1)`; `0 < ω` (`Metric.measure_ball_pos volume 0 one_pos`),
  `ω < ∞` (`measure_ball_lt_top`).
- For `r > 0`: `volume (ball c r) = ENNReal.ofReal (r ^ n) * ω` (`Measure.addHaar_ball_of_pos volume c hr`;
  this lemma needs no `Nontrivial E`). Hence `|B(c, 5r)| = 5ⁿ |B(c, r)|`: rewrite both sides with
  `addHaar_ball_of_pos`, `mul_pow`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_pow`, `ENNReal.ofReal_ofNat`.
- For `r ≤ 0`, `ball c r = ∅` (`Metric.ball_eq_empty`), so `volume = 0`, integrals over it are `0`.
- The upper half-space is `E × ℝ`; only points with `t > 0` matter (every cone and tent lies there).
- All maximal functions are `ℝ≥0∞`-valued; `⨆` over a false proposition is `0` (`iSup_neg`, `⊥ = 0`).
- **Section variables and the unused-instance linter.** Metric-only lemmas are in sections with fewer
  instances (`Tent.lean`: sections `Metric`, `Measurability`, and `tent_ball_subset` with its own binders).
  When a finished proof does not use an instance that the statement does not mention, add `omit […] in` (this
  only generalizes the statement; `omit` lines are outside the text compared by the statement freeze).

**Differences from the paper and from [CMS]** (NOTEBOOK D/S entries, see §11):
1. `C(ν)` is defined with the tent `T̂(B) = {(y,t) : B(y,t) ⊆ B}` instead of the Carleson window `Q(B)`; since
   `T̂(B) ⊆ Q(B)` our `C` is smaller, so the estimate `‖A‖_p ≲ ‖C‖_p` is stronger. (The paper already warns
   that its `A`, `C` are not those of [CMS].)
2. Only the direction `‖A(ν)‖_p ≲ ‖C(ν)‖_p` is proved (the only one used; for the measures of M04 the
   converse is the trivial pointwise bound `μ*_α ≤ T_α μ`).
3. The estimate is localized to `U` (new; it removes the tail estimate of Lemma 3.2).
4. The maximal function is the uncentered one (`sup` over all balls containing `x`): it is lower
   semicontinuous by definition and `N(avg g) ≤ M g` holds with constant `1`.

---

## 1. One-dimensional power integrals (`LayerCake.lean`)

### 1.1 `ennreal_rpow_le_rpow_of_nonpos` (moved to M00)
`x ≤ y`, `z ≤ 0` ⟹ `y ^ z ≤ x ^ z` in `ℝ≥0∞`. Mathlib has this only for `ℝ` and `ℝ≥0`
(`NNReal.rpow_le_rpow_of_nonpos`). The lemma is now `BrOC.ennreal_rpow_le_rpow_of_nonpos` in `Basic.lean` (M00
§4.4, proved there), shared with the module files of M07, M10, M11, which cannot import this plain file (rv4 F1,
rv6 F4). `LayerCake.lean` imports `BrunaOrtegaCerda.Basic` for it; inside `namespace BrOC.Harmonic` the bare name
`ennreal_rpow_le_rpow_of_nonpos` still resolves. The former `BrOC.Harmonic.ennreal_rpow_le_rpow_of_nonpos` is
deleted.

### 1.2 `lintegral_Ioo_rpow`: `∫⁻ t in Ioo 0 b, ofReal (t ^ s) = ofReal (b ^ (s+1) / (s+1))`, `0 ≤ b`, `-1 < s`.
- `b = 0`: `Ioo 0 0 = ∅`, left side `0`; right side `ofReal (0 ^ (s+1) / (s+1)) = 0` since `s + 1 > 0`
  (`Real.zero_rpow`).
- `b > 0`: `IntegrableOn (fun t ↦ t ^ s) (Ioo 0 b)` by `(intervalIntegral.integrableOn_Ioo_rpow_iff hb).2 hs`;
  nonnegative a.e. on `Ioo 0 b` (`Real.rpow_nonneg`, via `ae_restrict_of_forall_mem measurableSet_Ioo`).
  `ofReal_integral_eq_lintegral_ofReal` turns the left side into `ofReal (∫ t in Ioo 0 b, t ^ s)`.
  `∫ in Ioo 0 b = ∫ in Ioc 0 b` (`integral_Ioc_eq_integral_Ioo`) `= ∫ in 0..b` (`intervalIntegral.integral_of_le
  hb.le`) `= (b^(s+1) − 0^(s+1))/(s+1)` (`integral_rpow (Or.inl hs)`) `= b^(s+1)/(s+1)`.

### 1.3 `lintegral_Ioi_rpow`: `∫⁻ t in Ioi d, ofReal (t ^ s) = ofReal (d ^ (s+1) / -(s+1))`, `d > 0`, `s < -1`.
`integrableOn_Ioi_rpow_of_lt hs hd`, nonnegativity on `Ioi d`, `ofReal_integral_eq_lintegral_ofReal`,
`integral_Ioi_rpow_of_lt hs hd : ∫ t in Ioi d, t ^ s = -d ^ (s+1) / (s+1)`, and `-a/b = a/(-b)`
(`neg_div`, `div_neg`).

### 1.4 `lintegral_Ioo_rpow_eq_top`: `∫⁻ t in Ioo 0 b, ofReal (t ^ s) = ∞`, `b > 0`, `s ≤ -1`.
By contradiction: if the integral is `< ∞`, then `t ↦ t ^ s` is integrable on `Ioo 0 b`: it is measurable
(`measurable_id.pow_const s`, hence `AEStronglyMeasurable`), nonnegative a.e. on `Ioo 0 b`, and
`HasFiniteIntegral` by `hasFiniteIntegral_iff_ofReal`. This contradicts
`intervalIntegral.integrableOn_Ioo_rpow_iff hb` (which needs `-1 < s`).

## 2. Layer cake for `ℝ≥0∞`-valued functions (`LayerCake.lean`)

Mathlib's `lintegral_rpow_eq_lintegral_meas_lt_mul` is for real-valued `f`; our maximal functions take the
value `∞`. We prove the formula by the pointwise identity and Tonelli.

### 2.1 `rpow_eq_lintegral_indicator`
For `q > 0`, `a : ℝ≥0∞`: `a ^ q = ∫⁻ t in Ioi 0, {t | ofReal t < a}.indicator (fun t ↦ ofReal (q * t^(q-1))) t`.
Write `w t = ofReal (q * t ^ (q-1)) = ofReal q * ofReal (t ^ (q-1))` for `t > 0` (`ENNReal.ofReal_mul hq.le`).
The set `{t | ofReal t < a}` is measurable (`measurableSet_lt ENNReal.measurable_ofReal measurable_const`),
so by `lintegral_indicator` and `Measure.restrict_restrict` the right side is `∫⁻ t in {t | ofReal t < a} ∩ Ioi 0, w t`.
- `a < ∞`, `b := a.toReal ≥ 0`: for `t > 0`, `ofReal t < a ↔ t < b` (`ENNReal.ofReal_lt_iff_lt_toReal`), so
  the set is `Ioo 0 b`; `∫⁻ t in Ioo 0 b, w t = ofReal q * ofReal (b^q/q)` (`lintegral_const_mul'` with
  `ofReal q ≠ ∞`, §1.2 with `s = q - 1 > -1`) `= ofReal (b^q)` (`← ENNReal.ofReal_mul`, `mul_div_cancel₀`)
  `= ofReal b ^ q` (`ENNReal.ofReal_rpow_of_nonneg`) `= a ^ q` (`ENNReal.ofReal_toReal`).
- `a = ∞`: the set is `Ioi 0` and `a ^ q = ∞` (`ENNReal.top_rpow_of_pos hq`). For every `b > 0`,
  `∫⁻ t in Ioi 0, w ≥ ∫⁻ t in Ioo 0 b, w = ofReal (b ^ q)` (`lintegral_mono_set Ioo_subset_Ioi_self` and the
  previous case). `ofReal (b ^ q) → ∞` as `b → ∞` (take `b = k^{1/q}`, `k : ℕ`, then `ofReal (b^q) = k` and
  `ENNReal.iSup_natCast`), so the integral is `∞`.

### 2.2 `lintegral_rpow_eq_lintegral_meas_lt`
`[SFinite μ]`, `f` measurable, `q > 0`: `∫⁻ x, f x ^ q ∂μ = ∫⁻ t in Ioi 0, ofReal (q t^{q-1}) * μ {x | ofReal t < f x}`.
1. Rewrite `f x ^ q` by §2.1 (`lintegral_congr`).
2. Swap with `lintegral_lintegral_swap` (measures `μ` and `volume.restrict (Ioi 0)`, both s-finite). The
   uncurried integrand `(x, t) ↦ {t | ofReal t < f x}.indicator w t` equals
   `{z : α × ℝ | ofReal z.2 < f z.1}.indicator (w ∘ Prod.snd)`, measurable by
   `measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hf.comp measurable_fst)` and
   `Measurable.indicator` (`w` is measurable: `by fun_prop` / `Measurable.ennreal_ofReal`).
3. For fixed `t`: `∫⁻ x, {t | ofReal t < f x}.indicator w t ∂μ = ∫⁻ x, {x | ofReal t < f x}.indicator (fun _ ↦ w t) x ∂μ`
   (pointwise, `Set.indicator_apply`) `= w t * μ {x | ofReal t < f x}` (`lintegral_indicator_const`, the set
   being measurable by `measurableSet_lt measurable_const hf`).

### 2.3 `lintegral_Ioi_indicator_rpow` (`q > 0`, `b : ℝ≥0∞`)
`∫⁻ t in Ioi 0, 1_{ofReal t < b} ofReal (t^{q−1}) = ofReal q⁻¹ · b^q`. From §2.1:
`b^q = ∫⁻ t in Ioi 0, 1_{…} ofReal (q t^{q−1})`; pointwise `1_{…} ofReal (q t^{q−1}) = ofReal q · 1_{…} ofReal (t^{q−1})`
(`ENNReal.ofReal_mul hq.le`, `Set.indicator_const_mul`/`Set.indicator_apply`), so `b^q = ofReal q · I`
(`lintegral_const_mul'`, `ofReal q ≠ ∞`), hence `I = (ofReal q)⁻¹ b^q`: apply
`ENNReal.inv_mul_cancel_left (ha : a ≠ 0) (ha' : a ≠ ⊤) : a⁻¹ * (a * b) = b` with `a = ofReal q`, or
`ENNReal.eq_div_iff (ha : a ≠ 0) (ha' : a ≠ ⊤) : b = c / a ↔ a * b = c` (signatures checked; there is no
`ENNReal.eq_inv_mul_iff`, rv2 F4). Finally `(ofReal q)⁻¹ = ofReal q⁻¹` (`ENNReal.ofReal_inv_of_pos hq`).

## 3. `L^p` duality (`LayerCake.lean`)

### 3.1 `lintegral_rpow_le_of_forall_lintegral_mul_le`
Hypotheses: `[SigmaFinite μ]`, `p.HolderConjugate q`, `h` measurable, `K : ℝ≥0∞`, and `H`: for all measurable
`g` with `∫ g^q < ∞`, `∫ h g ≤ K (∫ g^q)^{1/q}`. Conclusion `(∫ h^p)^{1/p} ≤ K`.

Facts: `1 < p` (`hpq.lt`), `1 < q` (`hpq.symm.lt`), `(p-1) q = p` (`hpq.sub_one_mul_conj`),
`p⁻¹ + q⁻¹ = 1` (`hpq.inv_add_inv_eq_one`).

1. *Truncations.* `S k := spanningSets μ k` (measurable, monotone, `μ (S k) < ∞`, `⋃ k, S k = univ`).
   `h_k := (S k).indicator (fun x ↦ min (h x) k)` (with `(k : ℝ≥0∞)`). Measurable
   (`(hh.min measurable_const).indicator (measurableSet_spanningSets μ k)`), `h_k ≤ h`, monotone in `k`
   (`monotone_spanningSets`, `min_le_min_left`), and `⨆ k, h_k x = h x` (for `k ≥ k₀` with `x ∈ S k₀`,
   `h_k x = min (h x) k`; `⨆ k, min (h x) k = min (h x) (⨆ k, k) = h x` by `ENNReal.iSup_natCast`; a monotone
   sequence has the same `⨆` as its tail).
2. `a_k := ∫ h_k^p ≤ k^p μ(S k) < ∞` (`lintegral_mono` with `h_k^p ≤ (S k).indicator (k^p)`,
   `lintegral_indicator_const`).
3. *Test function.* `g_k := h_k ^ (p - 1)` (measurable, `Measurable.pow_const`). `g_k ^ q = h_k ^ ((p-1) q) = h_k ^ p`
   (`← ENNReal.rpow_mul`), so `∫ g_k^q = a_k < ∞`. Pointwise `h * g_k ≥ h_k * h_k^{p-1} = h_k^p`
   (`gcongr` with `h_k ≤ h`; `ENNReal.rpow_add_of_nonneg 1 (p-1)` and `ENNReal.rpow_one`).
   So `a_k ≤ ∫ h g_k ≤ K a_k^{1/q}` by `H`.
4. *Cancel.* If `a_k = 0`, `a_k^{1/p} = 0 ≤ K` (`ENNReal.zero_rpow_of_pos`). Otherwise `0 < a_k < ∞` and
   `a_k = a_k^{1/p} · a_k^{1/q}` (`← ENNReal.rpow_add _ _ ha0 hatop`, `1/p + 1/q = 1`, `rpow_one`); so
   `a_k^{1/p} · a_k^{1/q} ≤ K · a_k^{1/q}` and `ENNReal.mul_le_mul_iff_left` (with `a_k^{1/q} ≠ 0, ∞`:
   `ENNReal.rpow_pos`, `ENNReal.rpow_lt_top_of_nonneg`) gives `a_k^{1/p} ≤ K`.
5. *Limit.* `h^p = ⨆ k, h_k^p` pointwise (`(ENNReal.orderIsoRpow p hp0).map_iSup`, or monotonicity and
   continuity of `x ↦ x^p`), so `∫ h^p = ⨆ k, a_k` (`lintegral_iSup` with measurable monotone `h_k^p`), and
   `(⨆ a_k)^{1/p} = ⨆ a_k^{1/p} ≤ K` (`(ENNReal.orderIsoRpow (1/p) _).map_iSup`, `iSup_le`).

---

## 4. The uncentered maximal operator (`Maximal.lean`)

Definitions: `ballMaximal φ x = ⨆ (c : E) (r : ℝ) (_ : x ∈ ball c r), φ c r / volume (ball c r)`,
`hlMaximal g = ballMaximal (fun c r ↦ ∫⁻ y in ball c r, g y)`. If `x ∈ ball c r` then `r > 0`, so
`0 < volume (ball c r) < ∞`.

### 4.1 `le_ballMaximal`, `le_hlMaximal`
`le_iSup₂_of_le c r (le_iSup_of_le hx le_rfl)` (or `le_iSup_iff` three times). `le_hlMaximal` is the case
`φ c r = ∫⁻ y in ball c r, g y` (by `rfl`/`unfold hlMaximal`).

### 4.2 `lowerSemicontinuous_ballMaximal`, `measurable_ballMaximal`, `measurable_hlMaximal`
For fixed `c, r`, `x ↦ ⨆ (_ : x ∈ ball c r), a` (with `a = φ c r / |B(c,r)|`) is
`(ball c r).indicator (fun _ ↦ a)` (by cases: `iSup_pos`/`Set.indicator_of_mem`, `iSup_neg`/
`Set.indicator_of_notMem`), lower semicontinuous by `isOpen_ball.lowerSemicontinuous_indicator (zero_le _)`.
`lowerSemicontinuous_iSup` twice. Measurability: `LowerSemicontinuous.measurable`.

### 4.3 `hlMaximal_add_le` (`g₁` measurable)
For `x ∈ ball c r`: `∫_B (g₁ + g₂) = ∫_B g₁ + ∫_B g₂` (`lintegral_add_left hg₁`, on `volume.restrict B`), then
`ENNReal.add_div`, then `add_le_add (le_hlMaximal g₁ hx) (le_hlMaximal g₂ hx)`. Conclude with `iSup_le` three
times (`unfold hlMaximal ballMaximal`).

### 4.4 `hlMaximal_le_of_le` (`g ≤ s` everywhere)
For `x ∈ ball c r`: `∫_B g ≤ ∫_B s = s * |B|` (`lintegral_mono`, `setLIntegral_const`), so
`(∫_B g)/|B| ≤ s` (`ENNReal.div_le_of_le_mul`). `iSup_le` three times.

## 5. The maximal theorem (`Maximal.lean`)

### 5.0 `exists_disjoint_volume_biUnion_le` (Vitali, measure form; no `Nontrivial E` needed)
Family `(c i, r i)_{i ∈ t}` with `0 < r i ≤ R`. Conclusion: `∃ u ⊆ t` countable, with pairwise disjoint balls,
and `|⋃_{i∈t} B(c i, r i)| ≤ 5ⁿ ∑'_{i : u} |B(c i, r i)|`.
1. `Vitali.exists_disjoint_subfamily_covering_enlargement_ball t c r R hR 5 (by norm_num)` gives `u ⊆ t`, the
   disjointness, and `∀ a ∈ t, ∃ b ∈ u, ball (c a) (r a) ⊆ ball (c b) (5 * r b)`.
2. `u` is countable: `hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball) (fun i hi ↦ nonempty_ball.2 (hr i (hut hi)))`
   (`Set.PairwiseDisjoint.countable_of_isOpen`, `SeparableSpace E` is automatic).
3. `⋃_{i∈t} B_i ⊆ ⋃_{b∈u} B(c b, 5 r b)` (`Set.iUnion₂_subset`), so `|⋃ B_i| ≤ ∑'_{b : u} |B(c b, 5 r b)|`
   (`measure_mono`, `measure_biUnion_le volume hu`) `= ∑'_{b : u} 5ⁿ |B_b|` (§0, `r b > 0`)
   `= 5ⁿ ∑' |B_b|` (`ENNReal.tsum_mul_left`).

### 5.1 `mul_volume_lt_hlMaximal_le` (weak type (1,1); `[Nontrivial E]`; no measurability of `g`)
`s * volume {x | s < M g x} ≤ 5ⁿ ∫ g`, for every `s : ℝ≥0∞`.
1. Trivial cases. `s = 0`: left side `0`. `s = ∞`: the set is empty (`not_top_lt`), left side `∞ * 0 = 0`.
   `I := ∫⁻ g = ∞`: right side `5ⁿ * ∞ = ∞` (`ENNReal.mul_top`, `5ⁿ ≠ 0`). Assume `0 < s < ∞`, `I < ∞`.
2. Let `S = {x | s < M g x}`. For `x ∈ S`, `lt_iSup_iff` (three times, in `ballMaximal`) gives `c, r` with
   `x ∈ ball c r` and `s < (∫_{B(c,r)} g)/|B(c,r)|`. Choose them as functions `cc, rr : E → _` on `S` (`choose`
   on `∀ x, x ∈ S → ∃ c r, …`; outside `S` put anything). Then `rr x > 0` (`Metric.nonempty_ball` from
   `x ∈ ball`), and `s * |B_x| < ∫_{B_x} g ≤ I` (`ENNReal.lt_div_iff_mul_lt`, `setLIntegral_le_lintegral`),
   where `B_x := ball (cc x) (rr x)`.
3. *Radii are bounded.* `|B_x| = ofReal (rr x ^ n) * ω < I / s`, so `rr x ^ n < K₀ := (I/s).toReal / ω.toReal`
   (`ENNReal.toReal` conversions; `I/s < ∞`). If `rr x ≥ 1` then `rr x ≤ rr x ^ n` (`le_self_pow₀`, `n ≥ 1` by
   `Module.finrank_pos`). Hence `rr x ≤ R := max 1 K₀` for all `x ∈ S`.
4. *Vitali* (§5.0 with `t = S`, `c = cc`, `r = rr`): `u ⊆ S` countable, disjoint balls `B_b`, and
   `|⋃_{a∈S} B_a| ≤ 5ⁿ ∑'_{b : u} |B_b|`.
5. `S ⊆ ⋃_{a∈S} B_a` (each `a ∈ S` is in `B_a`). So `|S| ≤ 5ⁿ ∑'_{b : u} |B_b|`
   `≤ 5ⁿ ∑'_{b : u} s⁻¹ ∫_{B_b} g` (step 2: `s |B_b| ≤ ∫_{B_b} g`, i.e. `|B_b| ≤ s⁻¹ ∫_{B_b} g` by
   `ENNReal.mul_le_iff_le_inv`; `ENNReal.tsum_le_tsum`)
   `= 5ⁿ s⁻¹ ∫_{⋃_{b∈u} B_b} g` (`ENNReal.tsum_mul_left`, `lintegral_biUnion hu (fun _ _ ↦ measurableSet_ball) hdisj`)
   `≤ 5ⁿ s⁻¹ I` (`setLIntegral_le_lintegral`).
6. Multiply by `s` (`s * s⁻¹ = 1`, `ENNReal.mul_inv_cancel` with `s ≠ 0, ∞`).

### 5.2 `mul_volume_lt_hlMaximal_le_indicator` (`[Nontrivial E]`, `g` measurable, `s : ℝ`)
`ofReal s * |{ofReal s < M g}| ≤ 2 · 5ⁿ ∫ 1_{ofReal s < 2g} g`. If `s ≤ 0`, `ofReal s = 0`
(`ENNReal.ofReal_of_nonpos`) and the left side is `0`. Let `s > 0`, `σ = ofReal s ∈ (0, ∞)`, `A = {y | σ < 2 * g y}` (measurable: `measurableSet_lt measurable_const
(measurable_const.mul hg)`), `g₁ = A.indicator g`, `g₂ = Aᶜ.indicator g`.
1. `g = g₁ + g₂` (`Set.indicator_self_add_compl`), `g₁` measurable (`hg.indicator hA`).
2. `g₂ ≤ σ/2`: on `Aᶜ`, `2 g y ≤ σ`, so `g y ≤ σ/2` (`ENNReal.le_div_iff_mul_le`, `mul_comm`); off `Aᶜ` it is
   `0`. Hence `M g₂ ≤ σ/2` (§4.4) and `M g ≤ M g₁ + σ/2` (§4.3).
3. If `σ < M g x` then `σ/2 < M g₁ x`: from `σ < M g₁ x + σ/2`, `ENNReal.sub_lt_of_lt_add ENNReal.half_le_self` gives
   `σ − σ/2 < M g₁ x` and `σ − σ/2 = σ/2` (`ENNReal.sub_half`, `σ ≠ ∞`).
4. So `σ |{σ < M g}| ≤ σ |{σ/2 < M g₁}| = 2 · ((σ/2) |{σ/2 < M g₁}|) ≤ 2 · 5ⁿ ∫ g₁` (`measure_mono`;
   `2 * (σ/2) = σ` by `ENNReal.mul_div_cancel` (`2 ≠ 0, ∞`); §5.1 at level `σ/2`).

### 5.3 `lintegral_hlMaximal_rpow_le` (`[Nontrivial E]`, `1 < q`, `g` measurable)
`∫ (M g)^q ≤ ofReal (2^q 5ⁿ q/(q−1)) ∫ g^q`.
1. Layer cake (§2.2, `measurable_hlMaximal g`, `q > 0`):
   `∫ (Mg)^q = ∫⁻ t in Ioi 0, ofReal (q t^{q−1}) |{ofReal t < Mg}|`.
2. For `t > 0`: `ofReal (q t^{q−1}) = ofReal (q t^{q−2}) * ofReal t` (`Real.rpow_add`/`Real.rpow_sub_one`,
   `ENNReal.ofReal_mul`), so by §5.2 the integrand is `≤ ofReal (q t^{q−2}) · 2 · 5ⁿ ∫⁻ y, Φ(t, y)`, with
   `Φ(t, y) = {y | ofReal t < 2 g y}.indicator g y` (use `setLIntegral_mono'` on `Ioi 0`; the bound needs the
   measurability of the right-hand side only through `setLIntegral_mono'`, which needs none).
3. Pull out `2 · 5ⁿ` (`lintegral_const_mul'`, finite), move `ofReal (q t^{q−2})` inside the `y`-integral
   (`lintegral_const_mul` with `Φ(t, ·)` measurable), and swap (`lintegral_lintegral_swap`; the function
   `(t, y) ↦ ofReal (q t^{q−2}) * Φ(t, y)` is measurable on `ℝ × E`: `{(t, y) | ofReal t < 2 g y}` is measurable by
   `measurableSet_lt`, then `Measurable.indicator`, `Measurable.mul`).
4. For fixed `y`: `Φ(t, y) = g y * 1_{ofReal t < 2 g y}`; pull `g y` out (`lintegral_const_mul` with a measurable
   function of `t`) and compute with §2.3 at exponent `q − 1 > 0`:
   `∫⁻ t in Ioi 0, 1_{ofReal t < 2 g y} ofReal (q t^{q−2}) = ofReal q · ofReal (q−1)⁻¹ · (2 g y)^{q−1}`
   (`ofReal (q t^{q−2}) = ofReal q * ofReal (t^{(q−1)−1})`, `lintegral_const_mul'`, then
   `lintegral_Ioi_indicator_rpow (sub_pos.2 hq) (2 * g y)`; `(q − 1) − 1 = q − 2` by `ring`).
5. `g y · (2 g y)^{q−1} = 2^{q−1} g y^q` (`ENNReal.mul_rpow_of_nonneg _ _ (q−1 ≥ 0)`,
   `ENNReal.rpow_add_of_nonneg 1 (q−1)`, `ENNReal.rpow_one`, `1 + (q − 1) = q`).
6. Total constant: `2 · 5ⁿ · ofReal q · ofReal (q−1)⁻¹ · 2^{q−1} = ofReal (2^q 5ⁿ q/(q−1))`
   (`2 · 2^{q−1} = 2^q`: `ENNReal.rpow_add` or compute in `ℝ` and use `ENNReal.ofReal_mul`,
   `ENNReal.ofReal_rpow_of_pos`, `ENNReal.ofReal_pow`). Equality in steps 1–5, `≤` only in step 2.

---

## 6. Cones, tents, `C(ν)`, `N F`, `A(ν)` (`Tent.lean`)

Definitions (verbatim in §10): `cone x = {p | dist x p.1 < p.2}`, `tent U = {p | 0 < p.2 ∧ ball p.1 p.2 ⊆ U}`,
`nontangential F x = ⨆ p ∈ cone x, F p`, `carlesonFn ν = ballMaximal (fun c r ↦ ν (tent (ball c r)))`,
`ballAverage g p = (∫⁻ y in ball p.1 p.2, g y) / volume (ball p.1 p.2)`,
`coneIntegral ν x = ∫⁻ p in cone x, ofReal p.2 ^ (-(n : ℝ)) ∂ν`.

### 6.1 Elementary facts
- `mem_cone_iff_mem_ball`: both sides are `dist x p.1 < p.2` (`Metric.mem_ball`); `Iff.rfl` after unfolding
  `cone` and `mem_ball`.
- `tent_subset_pos`: first component of the defining conjunction. `tent_mono`: `Subset.trans`.
- `measurableSet_cone`: `cone x` is open (`isOpen_lt (continuous_const.dist continuous_fst) continuous_snd`),
  so measurable (`IsOpen.measurableSet`; `OpensMeasurableSpace (E × ℝ)` holds since `ℝ` is second countable, no
  `FiniteDimensional` needed — tested: `exact (isOpen_lt (continuous_const.dist continuous_fst)
  continuous_snd).measurableSet` compiles under the section binders).
- `measurableSet_tent`: `tent U = {p | 0 < p.2} ∩ ⋂ z ∈ Uᶜ, {p | p.2 ≤ dist z p.1}`. Indeed `ball p.1 p.2 ⊆ U`
  iff no `z ∉ U` has `dist z p.1 < p.2` (`Metric.mem_ball`, `not_lt`). The first set is open, the second closed
  (`isClosed_biInter fun z _ ↦ isClosed_le continuous_snd (continuous_const.dist continuous_fst)`); both are
  measurable (`IsOpen.measurableSet`, `IsClosed.measurableSet`). (Tested in a scratch file under the section
  binders: the set equality by `ext p; simp only [tent, mem_inter_iff, mem_iInter, mem_compl_iff]` and two
  `by_contra` arguments, then `(isOpen_lt continuous_const continuous_snd).measurableSet.inter …`.)
- `tent_ball_subset` (`[Nontrivial E]`): for `p ∈ tent (ball c r)`: `p.1 ∈ ball p.1 p.2 ⊆ ball c r`
  (`mem_ball_self`), and `2 p.2 = diam (ball p.1 p.2) ≤ diam (ball c r) ≤ 2 r` (`Metric.diam_ball_eq`,
  `Metric.diam_mono _ isBounded_ball`, `Metric.diam_ball`; for `r < 0` the inclusion `ball p.1 p.2 ⊆ ball c r = ∅`
  is impossible since `p.2 > 0`). So `p ∈ ball c r ×ˢ Ioc 0 r`.
- `lowerSemicontinuous_nontangential`: `nontangential F x = ⨆ p, (ball p.1 p.2).indicator (fun _ ↦ F p) x`
  (`mem_cone_iff_mem_ball`, `iSup_pos`/`iSup_neg`), then as in §4.2. `measurable_nontangential` from it.
- `measurable_carlesonFn`: `measurable_ballMaximal`.
- `measure_tent_ball_le`: `le_ballMaximal` gives `ν(T̂(B))/|B| ≤ C(ν)(x)`; multiply by `|B|` (`0 < |B| < ∞`,
  `ENNReal.div_le_iff_le_mul` or `ENNReal.mul_div_cancel'`), commute.
- `measurable_ballAverage`: numerator `p ↦ ∫⁻ y, (ball p.1 p.2).indicator g y`
  (`lintegral_indicator measurableSet_ball`) is `Measurable.lintegral_prod_right'` of
  `(p, y) ↦ {z : (E × ℝ) × E | dist z.2 z.1.1 < z.1.2}.indicator (g ∘ Prod.snd) (p, y)` (an open set:
  `isOpen_lt`; `OpensMeasurableSpace ((E × ℝ) × E)` from second countability of `E`); denominator
  `p ↦ volume (ball p.1 p.2)` is the same with `g = 1` (`setLIntegral_one`). Quotient: `Measurable.div`.
- `nontangential_ballAverage_le`: for `p ∈ cone x`, `x ∈ ball p.1 p.2` (`mem_cone_iff_mem_ball`), so
  `ballAverage g p ≤ hlMaximal g x` (`le_hlMaximal`); `iSup₂_le`.
- `measurable_coneIntegral` (`[SFinite ν]`): `coneIntegral ν x = ∫⁻ p, f (x, p) ∂ν` with
  `f (x, p) = {z : E × (E × ℝ) | dist z.1 z.2.1 < z.2.2}.indicator (fun z ↦ ofReal z.2.2 ^ (-n)) (x, p)`
  (`lintegral_indicator (measurableSet_cone x)`); `f` is measurable (open set; the weight is
  `ENNReal.measurable_ofReal.comp … |>.pow_const _`); `Measurable.lintegral_prod_right'`.

## 7. The tent estimate (`Tent.lean`)

### 7.1 `measure_tent_five_le`: `ν(T̂(B(c, 5r))) ≤ 5ⁿ ∫_{B(c,r)} C(ν)`.
If `r ≤ 0`: `ball c (5r) = ∅` and `tent ∅ = ∅` (a ball of positive radius is nonempty), so the left side is `0`.
Let `r > 0`. For `x ∈ ball c r ⊆ ball c (5r)`: `ν(T̂(5B)) ≤ |5B| C(ν)(x) = 5ⁿ |B| C(ν)(x)` (`measure_tent_ball_le`, §0).
Integrate over `B = ball c r`: `ν(T̂(5B)) * |B| = ∫⁻ x in B, ν(T̂(5B))` (`setLIntegral_const`)
`≤ ∫⁻ x in B, 5ⁿ |B| C(ν) x` (`setLIntegral_mono' measurableSet_ball`) `= (5ⁿ ∫_B C(ν)) * |B|`
(`lintegral_const_mul'`, `5ⁿ |B| ≠ ∞`; commute). Cancel `|B| ∈ (0, ∞)` with `ENNReal.mul_le_mul_iff_left`.

### 7.2 `measure_tent_le_of_le`: `ν {p ∈ T̂(U) | p.2 ≤ R} ≤ 5ⁿ ∫_U C(ν)`.
Let `t = {p | p ∈ tent U ∧ p.2 ≤ R}` (index set `ι = E × ℝ`, centres `Prod.fst`, radii `Prod.snd`, bounded by `R`).
1. `Vitali.exists_disjoint_subfamily_covering_enlargement_ball t Prod.fst Prod.snd R (fun a ha ↦ ha.2) 5
   (by norm_num)` gives `u ⊆ t`, pairwise disjoint balls `B_b = ball b.1 b.2` (`b ∈ u`), and for every `a ∈ t`
   some `b ∈ u` with `ball a.1 a.2 ⊆ ball b.1 (5 * b.2)`.
2. `u` is countable (`countable_of_isOpen`, balls nonempty as `b.2 > 0`).
3. `t ⊆ ⋃ b ∈ u, tent (ball b.1 (5 * b.2))` (`a.2 > 0` and the inclusion of balls).
4. `ν t ≤ ∑' b : u, ν(T̂(ball b.1 (5 b.2)))` (`measure_mono`, `measure_biUnion_le ν hu`)
   `≤ ∑' b : u, 5ⁿ ∫_{B_b} C(ν)` (§7.1, `ENNReal.tsum_le_tsum`) `= 5ⁿ ∫_{⋃_{b∈u} B_b} C(ν)`
   (`ENNReal.tsum_mul_left`, `lintegral_biUnion hu (fun _ _ ↦ measurableSet_ball) hdisj`)
   `≤ 5ⁿ ∫_U C(ν)` (`lintegral_mono_set`: `B_b ⊆ U` because `b ∈ u ⊆ t ⊆ tent U`).
No measurability of `C(ν)` is needed (`lintegral_biUnion` holds for any `f`).

### 7.3 `measure_tent_le`: `ν(T̂(U)) ≤ 5ⁿ ∫_U C(ν)`, every `U ⊆ E`.
`tent U = ⋃ k : ℕ, {p ∈ tent U | p.2 ≤ k}` (`exists_nat_ge p.2`), a monotone union; `Monotone.measure_iUnion`
(no measurability needed) gives `ν(tent U) = ⨆ k, ν(…) ≤ 5ⁿ ∫_U C(ν)` (§7.2, `iSup_le`).

## 8. The Carleson embedding (`Tent.lean`)

### 8.1 `lintegral_le_carlesonFn_mul_nontangential` (`F` measurable; no hypothesis on `ν`)
`∫⁻ p in {0 < p.2}, F p ∂ν ≤ 5ⁿ ∫⁻ x, C(ν)(x) * N F(x)`. Write `ν₊ = ν.restrict {p | 0 < p.2}`, `N = N F`,
`Cν = carlesonFn ν`.
1. `∫⁻ F ∂ν₊ = ∫⁻ s in Ioi 0, ν₊ {p | ofReal s ≤ F p}` (`lintegral_eq_lintegral_measure_ofReal_le ν₊ hF.aemeasurable`).
2. For every `s`: `ν₊ {ofReal s ≤ F} = ν ({ofReal s ≤ F} ∩ {0 < p.2})` (`Measure.restrict_apply`, the set being
   measurable by `measurableSet_le measurable_const hF`) `≤ ν(T̂({x | ofReal s ≤ N x}))`: if `ofReal s ≤ F p`,
   `0 < p.2` and `z ∈ ball p.1 p.2`, then `p ∈ cone z` and `F p ≤ N z` (`le_iSup₂ (f := fun p _ ↦ F p) p _`).
3. `ν(T̂({ofReal s ≤ N})) ≤ 5ⁿ ∫⁻ x in {ofReal s ≤ N}, Cν x` (§7.3)
   `= 5ⁿ (volume.withDensity Cν) {ofReal s ≤ N}` (`withDensity_apply _ (measurableSet_le measurable_const
   (measurable_nontangential F))`).
4. Integrate in `s` (`lintegral_mono`), pull out `5ⁿ` (`lintegral_const_mul'`, `5ⁿ ≠ ∞`) and use the layer
   cake again backwards: `∫⁻ s in Ioi 0, (volume.withDensity Cν) {ofReal s ≤ N} = ∫⁻ N ∂(volume.withDensity Cν)`
   (`lintegral_eq_lintegral_measure_ofReal_le`, `N` measurable) `= ∫⁻ x, Cν x * N x`
   (`lintegral_withDensity_eq_lintegral_mul volume (measurable_carlesonFn ν) (measurable_nontangential F)`).

## 9. The `A`–`C` estimate (`Tent.lean`)

### 9.0 `coneIntegral_prod_withDensity` (`w` measurable; no s-finiteness of `μ`, no measurability of `s`)
`A(μ ⊗ (w · volume|_s))(x) = ∫⁻ y, ∫⁻ t in Ioi (dist x y) ∩ s, w t · ofReal t^{−n} ∂μ`. Used by M04 for both
lifts. Tested proof (compiles in a scratch file):
```lean
  have hm : Measurable fun p : E × ℝ ↦ ENNReal.ofReal p.2 ^ (-(finrank ℝ E : ℝ)) :=
    (ENNReal.measurable_ofReal.comp measurable_snd).pow_const _
  unfold coneIntegral
  rw [← lintegral_indicator (measurableSet_cone x),
    lintegral_prod _ ((hm.indicator (measurableSet_cone x)).aemeasurable)]
  congr 1
  ext y
  have hm2 : Measurable fun t : ℝ ↦ (Ioi (dist x y)).indicator
      (fun t ↦ ENNReal.ofReal t ^ (-(finrank ℝ E : ℝ))) t :=
    ((ENNReal.measurable_ofReal).pow_const _).indicator measurableSet_Ioi
  have : (fun t : ℝ ↦ (cone x).indicator
      (fun p : E × ℝ ↦ ENNReal.ofReal p.2 ^ (-(finrank ℝ E : ℝ))) (y, t)) =
      fun t ↦ (Ioi (dist x y)).indicator (fun t ↦ ENNReal.ofReal t ^ (-(finrank ℝ E : ℝ))) t := by
    ext t
    simp only [indicator, cone, mem_setOf_eq, mem_Ioi]
  rw [this, lintegral_withDensity_eq_lintegral_mul _ hw hm2]
  simp only [Pi.mul_apply]
  rw [← Measure.restrict_restrict measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  congr 1
  ext t
  simp only [indicator]
  split_ifs <;> simp
```
(`mem_setOf_eq` is deprecated in favour of `mem_ofPred_eq`: replace it to avoid the deprecation warning.)

### 9.1 `lintegral_coneIntegral_mul` (`[SFinite ν]`, `g` measurable): `∫ A(ν) g = ω ∫ avg g dν`.
Let `w p = ofReal p.2 ^ (-n)`.
1. `A(ν)(x) = ∫⁻ p, (ball p.1 p.2).indicator (fun _ ↦ w p) x ∂ν` (`lintegral_indicator (measurableSet_cone x)`,
   then `mem_cone_iff_mem_ball` pointwise).
2. `∫⁻ x, (∫⁻ p, f x p ∂ν) * g x = ∫⁻ x, ∫⁻ p, f x p * g x ∂ν` (`lintegral_mul_const` with `f x ·` measurable).
3. Swap (`lintegral_lintegral_swap`, `volume` and `ν` s-finite; joint measurability as in §6.1).
4. For fixed `p`: `∫⁻ x, (ball p.1 p.2).indicator (fun _ ↦ w p) x * g x = w p * ∫⁻ x in ball p.1 p.2, g x`
   (`Set.indicator_mul_left`-type rewriting, `lintegral_indicator measurableSet_ball`, `lintegral_const_mul _ hg`;
   **not** `lintegral_const_mul'`, since `w p = ∞` when `p.2 ≤ 0`).
5. Pointwise `w p * ∫_{B(p)} g = ω * ballAverage g p`. If `p.2 ≤ 0`: the ball is empty, both sides are `0`
   (`Measure.restrict_empty`, `lintegral_zero_measure`, `mul_zero`, `ENNReal.zero_div`). If `p.2 > 0`:
   `|B(p)| = ofReal (p.2 ^ n) ω`, `w p = (ofReal (p.2 ^ n))⁻¹` (`ENNReal.rpow_neg`, `ENNReal.rpow_natCast`,
   `ENNReal.ofReal_pow`), and `ω * (G / (ofReal (p.2^n) * ω)) = G / ofReal (p.2^n)` (cancel `ω ∈ (0, ∞)`:
   `ENNReal.div_eq_inv_mul`, `ENNReal.mul_inv` with the side conditions, `ENNReal.mul_inv_cancel`).
6. `∫⁻ p, ω * avg ∂ν = ω ∫⁻ avg ∂ν` (`lintegral_const_mul'`, `ω ≠ ∞`).

### 9.2 `lintegral_coneIntegral_mul_le` (`[SFinite ν]`, `ν(T̂(U)ᶜ) = 0`, `g` measurable)
`∫ A(ν) g ≤ ω 5ⁿ ∫_U C(ν) · M g`. Let `F' = (tent U).indicator (ballAverage g)` (measurable:
`(measurable_ballAverage hg).indicator (measurableSet_tent U)`).
1. `∫ avg dν = ∫ F' dν`: `ν`-a.e. `p ∈ tent U` (`ae_iff`, the exceptional set is `(tent U)ᶜ`), so
   `lintegral_congr_ae` with `Set.indicator_of_mem`.
2. `∫ F' dν = ∫_{0 < p.2} F' dν`: `(setLIntegral_eq_of_support_subset _).symm`, since
   `support F' ⊆ tent U ⊆ {0 < p.2}` (`Set.support_indicator_subset`, `tent_subset_pos`).
3. Carleson embedding (§8.1): `≤ 5ⁿ ∫ C(ν) · N F'`.
4. Pointwise `N F' x ≤ U.indicator (hlMaximal g) x`. If `x ∈ U`: `F' ≤ ballAverage g` (`Set.indicator_le_self`),
   so `N F' x ≤ N (ballAverage g) x ≤ M g x` (`iSup₂_mono`, `nontangential_ballAverage_le`). If `x ∉ U`: every
   `p ∈ cone x` has `p ∉ tent U` (else `x ∈ ball p.1 p.2 ⊆ U`), so `F' p = 0` and `N F' x = 0`.
5. `∫ C(ν) · U.indicator (M g) = ∫ U.indicator (C(ν) · M g)` (`Set.indicator_mul_right`)
   `= ∫⁻ x in U, U.indicator (C(ν) · M g) x` (`setLIntegral_eq_of_support_subset`, support in `U`)
   `≤ ∫⁻ x in U, C(ν) x * M g x` (`lintegral_mono`, `Set.indicator_le_self`). No measurability of `U` needed.
6. Combine with §9.1 and reassociate (`mul_assoc`, `gcongr`).

### 9.3 `lintegral_coneIntegral_rpow_le` (`[Nontrivial E]`, `1 < p`)
Let `q = p.conjExponent` (`hpq := Real.HolderConjugate.conjExponent hp`; `1 < q` by `hpq.symm.lt`,
`q/(q−1) = p`), `A_q := 2^q 5ⁿ q/(q−1)` (real, `> 0`), and

  **`C := (ω.toReal · 5ⁿ)^p · A_q^{p/q}`** (`> 0`; note `p/q = p − 1`).

Given `ν` (s-finite), `U`, `hU`, put `I := ∫⁻ x in U, C(ν)^p`. For every measurable `g` (the finiteness of
`∫ g^q` is not even needed):
`∫ A(ν) g ≤ ω 5ⁿ ∫_U C(ν) · Mg` (§9.2)
`≤ ω 5ⁿ (∫_U C(ν)^p)^{1/p} (∫_U (Mg)^q)^{1/q}` (`ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict U) hpq`,
with `(measurable_carlesonFn ν).aemeasurable`, `(measurable_hlMaximal g).aemeasurable`)
`≤ ω 5ⁿ I^{1/p} (∫ (Mg)^q)^{1/q}` (`setLIntegral_le_lintegral`, `ENNReal.rpow_le_rpow`, `1/q ≥ 0`)
`≤ ω 5ⁿ I^{1/p} (ofReal A_q ∫ g^q)^{1/q}` (§5.3 with `q`)
`= K (∫ g^q)^{1/q}`, `K := ω 5ⁿ ofReal(A_q)^{1/q} I^{1/p}` (`ENNReal.mul_rpow_of_nonneg`).
Duality (§3.1 with `μ = volume`, `h = coneIntegral ν`, measurable by `measurable_coneIntegral`) gives
`(∫ A(ν)^p)^{1/p} ≤ K`. Raise to the power `p` (`ENNReal.rpow_le_rpow`, `p ≥ 0`; `((x)^{1/p})^p = x` by
`one_div`, `ENNReal.rpow_inv_rpow`): `∫ A(ν)^p ≤ K^p = (ω 5ⁿ)^p ofReal(A_q)^{p/q} I`
(`ENNReal.mul_rpow_of_nonneg`, `← ENNReal.rpow_mul`, `(1/q) p = p/q`, `(1/p) p = 1`). Finally
`(ω 5ⁿ)^p ofReal(A_q)^{p/q} = ofReal C` (`ω = ofReal ω.toReal` by `ENNReal.ofReal_toReal`, `ENNReal.ofReal_mul`,
`ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.ofReal_pow`/`ofReal_natCast`).

---

## 10. Lean statements (verbatim copies of the scaffold files)

<!-- BEGIN LEAN -->
### `BrunaOrtegaCerda/Harmonic/LayerCake.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Basic

/-!
# M03 (part 1): one-dimensional power integrals, layer cake, `L^p` duality

Blueprint: `blueprint/M03_Maximal.md`, §§1–3.

* `ENNReal`-valued integrals of `t ^ s` over `(0, b)` and `(d, ∞)` (`lintegral_Ioo_rpow`,
  `lintegral_Ioi_rpow`, `lintegral_Ioo_rpow_eq_top`).  The antitonicity of `x ↦ x ^ z` on `ℝ≥0∞`
  for `z ≤ 0` is `BrOC.ennreal_rpow_le_rpow_of_nonpos` (M00, `Basic.lean`, shared with the module
  files of M07, M10, M11).
* The layer cake formula `∫ f^q = ∫₀^∞ q t^{q-1} μ{f > t} dt` for `ℝ≥0∞`-valued `f` (Mathlib has it
  only for real-valued `f`): `rpow_eq_lintegral_indicator`, `lintegral_rpow_eq_lintegral_meas_lt`.
* `L^p` duality for `ℝ≥0∞`-valued functions, in the form "a bound on all pairings bounds the norm"
  (`lintegral_rpow_le_of_forall_lintegral_mul_le`).

All names live in the namespace `BrOC.Harmonic`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace BrOC.Harmonic

/-! ## §1. `ENNReal` powers and one-dimensional power integrals -/

/-- `∫_0^b t^s dt = b^{s+1}/(s+1)` for `s > -1`, as a lower integral. -/
theorem lintegral_Ioo_rpow {b s : ℝ} (hb : 0 ≤ b) (hs : -1 < s) :
    ∫⁻ t in Ioo 0 b, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (b ^ (s + 1) / (s + 1)) := by
  sorry

/-- `∫_d^∞ t^s dt = d^{s+1}/(-(s+1))` for `d > 0` and `s < -1`, as a lower integral. -/
theorem lintegral_Ioi_rpow {d s : ℝ} (hd : 0 < d) (hs : s < -1) :
    ∫⁻ t in Ioi d, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (d ^ (s + 1) / -(s + 1)) := by
  sorry

/-- `∫_0^b t^s dt = ∞` for `b > 0` and `s ≤ -1`.  (M10 has the same fact with the integrand
`ENNReal.ofReal t ^ s`: `BrOC.lintegral_Ioo_zero_ofReal_rpow_eq_top`, `Ball/Green.lean`.) -/
theorem lintegral_Ioo_rpow_eq_top {b s : ℝ} (hb : 0 < b) (hs : s ≤ -1) :
    ∫⁻ t in Ioo 0 b, ENNReal.ofReal (t ^ s) = ∞ := by
  sorry

/-! ## §2. Layer cake for `ℝ≥0∞`-valued functions -/

/-- The pointwise layer cake identity: `a ^ q = ∫_0^∞ q t^{q-1} 1_{t < a} dt` for `a : ℝ≥0∞`,
`q > 0` (both sides are `∞` when `a = ∞`). -/
theorem rpow_eq_lintegral_indicator {q : ℝ} (hq : 0 < q) (a : ℝ≥0∞) :
    a ^ q = ∫⁻ t in Ioi 0,
      {t : ℝ | ENNReal.ofReal t < a}.indicator (fun t ↦ ENNReal.ofReal (q * t ^ (q - 1))) t := by
  sorry

/-- The truncated power integral `∫_0^∞ t^{q-1} 1_{t < b} dt = b^q / q` for `b : ℝ≥0∞`, `q > 0`
(a restatement of `rpow_eq_lintegral_indicator` with the constant `q` pulled out). -/
theorem lintegral_Ioi_indicator_rpow {q : ℝ} (hq : 0 < q) (b : ℝ≥0∞) :
    ∫⁻ t in Ioi 0,
        {t : ℝ | ENNReal.ofReal t < b}.indicator (fun t ↦ ENNReal.ofReal (t ^ (q - 1))) t =
      ENNReal.ofReal q⁻¹ * b ^ q := by
  sorry

/-- The layer cake formula for an `ℝ≥0∞`-valued measurable function and the power `q > 0`:
`∫ f^q dμ = ∫_0^∞ q t^{q-1} μ{f > t} dt`. -/
theorem lintegral_rpow_eq_lintegral_meas_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {f : α → ℝ≥0∞} (hf : Measurable f) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x, f x ^ q ∂μ =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (q * t ^ (q - 1)) * μ {x | ENNReal.ofReal t < f x} := by
  sorry

/-! ## §3. `L^p` duality for `ℝ≥0∞`-valued functions -/

/-- `L^p` duality, the direction needed: if `∫ h g ≤ K ‖g‖_q` for every measurable `g ≥ 0` with
`‖g‖_q < ∞`, then `‖h‖_p ≤ K` (`1/p + 1/q = 1`).  No finiteness of `‖h‖_p` is assumed: the proof
tests against truncations of `h ^ (p - 1)`. -/
theorem lintegral_rpow_le_of_forall_lintegral_mul_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {p q : ℝ} (hpq : p.HolderConjugate q) {h : α → ℝ≥0∞}
    (hh : Measurable h) {K : ℝ≥0∞}
    (H : ∀ g : α → ℝ≥0∞, Measurable g → ∫⁻ x, g x ^ q ∂μ < ∞ →
      ∫⁻ x, h x * g x ∂μ ≤ K * (∫⁻ x, g x ^ q ∂μ) ^ (1 / q)) :
    (∫⁻ x, h x ^ p ∂μ) ^ (1 / p) ≤ K := by
  sorry

end BrOC.Harmonic
```

### `BrunaOrtegaCerda/Harmonic/Maximal.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Harmonic.LayerCake

/-!
# M03 (part 2): the uncentered Hardy–Littlewood maximal theorem on `E`

Blueprint: `blueprint/M03_Maximal.md`, §§4–5.

* `ballMaximal φ x = sup_{B(c, r) ∋ x} φ(c, r) / |B(c, r)|`, the uncentered maximal operator of a
  ball function; it is lower semicontinuous, hence measurable.
* `hlMaximal g = ballMaximal (∫_{B(c,r)} g)`, the uncentered Hardy–Littlewood maximal function of
  `g : E → ℝ≥0∞`.
* Weak type `(1, 1)` with constant `5ⁿ` (Vitali covering lemma, no measurability of `g` needed):
  `mul_volume_lt_hlMaximal_le`.
* Strong type `(q, q)`, `1 < q < ∞`, with constant `2^q 5ⁿ q / (q - 1)`, by the layer cake formula
  (no interpolation theorem): `lintegral_hlMaximal_rpow_le`.

All names live in the namespace `BrOC.Harmonic`.
-/

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

noncomputable section

namespace BrOC.Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## §4. The uncentered maximal operator of a ball function -/

/-- The uncentered maximal operator of a ball function `φ`:
`ballMaximal φ x = sup { φ(c, r) / |B(c, r)| : x ∈ B(c, r) }`. -/
def ballMaximal (φ : E → ℝ → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ⨆ (c : E) (r : ℝ) (_ : x ∈ ball c r), φ c r / volume (ball c r)

/-- The uncentered Hardy–Littlewood maximal function of `g : E → ℝ≥0∞`:
`M g(x) = sup_{B ∋ x} |B|⁻¹ ∫_B g`. -/
def hlMaximal (g : E → ℝ≥0∞) : E → ℝ≥0∞ :=
  ballMaximal fun c r ↦ ∫⁻ y in ball c r, g y

/-- Each ball containing `x` gives a lower bound for `ballMaximal φ x`. -/
theorem le_ballMaximal (φ : E → ℝ → ℝ≥0∞) {x c : E} {r : ℝ} (hx : x ∈ ball c r) :
    φ c r / volume (ball c r) ≤ ballMaximal φ x := by
  sorry

/-- `ballMaximal φ` is lower semicontinuous: it is a supremum of the lower semicontinuous
functions `(ball c r).indicator (fun _ ↦ φ c r / |B(c, r)|)`. -/
theorem lowerSemicontinuous_ballMaximal (φ : E → ℝ → ℝ≥0∞) :
    LowerSemicontinuous (ballMaximal φ) := by
  sorry

theorem measurable_ballMaximal (φ : E → ℝ → ℝ≥0∞) : Measurable (ballMaximal φ) := by
  sorry

theorem measurable_hlMaximal (g : E → ℝ≥0∞) : Measurable (hlMaximal g) := by
  sorry

/-- The average of `g` over a ball containing `x` is at most `M g(x)`. -/
theorem le_hlMaximal (g : E → ℝ≥0∞) {x c : E} {r : ℝ} (hx : x ∈ ball c r) :
    (∫⁻ y in ball c r, g y) / volume (ball c r) ≤ hlMaximal g x := by
  sorry

/-- Subadditivity: `M (g₁ + g₂) ≤ M g₁ + M g₂`. -/
theorem hlMaximal_add_le {g₁ : E → ℝ≥0∞} (hg₁ : Measurable g₁) (g₂ : E → ℝ≥0∞) (x : E) :
    hlMaximal (g₁ + g₂) x ≤ hlMaximal g₁ x + hlMaximal g₂ x := by
  sorry

/-- A pointwise bound passes to the maximal function: `g ≤ s` implies `M g ≤ s`. -/
theorem hlMaximal_le_of_le {g : E → ℝ≥0∞} {s : ℝ≥0∞} (hg : ∀ y, g y ≤ s) (x : E) :
    hlMaximal g x ≤ s := by
  sorry

/-! ## §5. The maximal theorem -/

/-- The Vitali covering lemma in measure form: a family of balls with bounded radii has a countable
disjoint subfamily whose total volume is at least `5⁻ⁿ` times the volume of the union. -/
theorem exists_disjoint_volume_biUnion_le {ι : Type*} (t : Set ι) (c : ι → E) (r : ι → ℝ)
    (R : ℝ) (hr : ∀ i ∈ t, 0 < r i) (hR : ∀ i ∈ t, r i ≤ R) :
    ∃ u ⊆ t, u.Countable ∧ u.PairwiseDisjoint (fun i ↦ ball (c i) (r i)) ∧
      volume (⋃ i ∈ t, ball (c i) (r i)) ≤
        5 ^ finrank ℝ E * ∑' i : u, volume (ball (c i) (r i)) := by
  sorry

/-- **Weak type `(1, 1)`** of the uncentered maximal function, by the Vitali covering lemma:
`s · |{M g > s}| ≤ 5ⁿ ∫ g`. -/
theorem mul_volume_lt_hlMaximal_le [Nontrivial E] (g : E → ℝ≥0∞) (s : ℝ≥0∞) :
    s * volume {x | s < hlMaximal g x} ≤ 5 ^ finrank ℝ E * ∫⁻ y, g y := by
  sorry

/-- The splitting step of the Marcinkiewicz argument: the level set `{M g > s}` is controlled by
the part of `g` above `s / 2`. -/
theorem mul_volume_lt_hlMaximal_le_indicator [Nontrivial E] {g : E → ℝ≥0∞} (hg : Measurable g)
    (s : ℝ) :
    ENNReal.ofReal s * volume {x | ENNReal.ofReal s < hlMaximal g x} ≤
      2 * 5 ^ finrank ℝ E * ∫⁻ y, {y | ENNReal.ofReal s < 2 * g y}.indicator g y := by
  sorry

/-- **The Hardy–Littlewood maximal theorem** in `L^q(E)`, `1 < q < ∞`:
`∫ (M g)^q ≤ 2^q 5ⁿ q/(q - 1) ∫ g^q`. -/
theorem lintegral_hlMaximal_rpow_le [Nontrivial E] {q : ℝ} (hq : 1 < q) {g : E → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, hlMaximal g x ^ q ≤
      ENNReal.ofReal (2 ^ q * 5 ^ finrank ℝ E * q / (q - 1)) * ∫⁻ x, g x ^ q := by
  sorry

end BrOC.Harmonic
```

### `BrunaOrtegaCerda/Harmonic/Tent.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Harmonic.Maximal

/-!
# M03 (part 3): tents, Carleson function, Carleson embedding, the `A`–`C` estimate of [CMS, §6]

Blueprint: `blueprint/M03_Maximal.md`, §§6–9.

The upper half-space `ℝⁿ⁺¹₊` is modelled by `E × ℝ` (points `(y, t)`; only `t > 0` matters).

* `cone x = {(y, t) : |x − y| < t}`, `tent U = {(y, t) : t > 0, B(y, t) ⊆ U}`.
* `carlesonFn ν x = sup_{B ∋ x} ν(tent B) / |B|` (the function `C(ν̃)` of the paper, with the tent
  over `B` in place of the Carleson window `Q(B)`).
* `nontangential F x = sup_{(y,t) ∈ cone x} F(y, t)`; `ballAverage g (y, t) = avg_{B(y,t)} g`.
* `coneIntegral ν x = ∫_{cone x} t^{-n} dν(y, t)` (the function `A(ν̃)` of the paper).
* Tent estimate `ν(tent U) ≤ 5ⁿ ∫_U C(ν)` (`measure_tent_le`, Vitali), Carleson embedding
  `∫_{t>0} F dν ≤ 5ⁿ ∫ C(ν) · N F` (`lintegral_le_carlesonFn_mul_nontangential`).
* **The `A`–`C` estimate** (the direction of [CMS, §6] used in Theorem 2.1 and Lemma 3.2),
  localized: if `ν` lives on `tent U`, then `‖A(ν)‖_{L^p(E)} ≲ ‖C(ν)‖_{L^p(U)}`, `1 < p < ∞`
  (`lintegral_coneIntegral_rpow_le`).

All names live in the namespace `BrOC.Harmonic`.
-/

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

noncomputable section

namespace BrOC.Harmonic

/-! ## §6. Cones, tents and the associated maximal functions -/

section Metric

variable {E : Type*} [NormedAddCommGroup E]

/-- The cone `Γ(x) = {(y, t) : |x − y| < t}` with vertex `x`. -/
def cone (x : E) : Set (E × ℝ) :=
  {p | dist x p.1 < p.2}

/-- The tent `T̂(U) = {(y, t) : t > 0, B(y, t) ⊆ U}` over `U ⊆ E`. -/
def tent (U : Set E) : Set (E × ℝ) :=
  {p | 0 < p.2 ∧ ball p.1 p.2 ⊆ U}

/-- The nontangential maximal function `N F(x) = sup_{(y,t) ∈ Γ(x)} F(y, t)`. -/
def nontangential (F : E × ℝ → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ⨆ (p : E × ℝ) (_ : p ∈ cone x), F p

theorem mem_cone_iff_mem_ball {x : E} {p : E × ℝ} : p ∈ cone x ↔ x ∈ ball p.1 p.2 := by
  sorry

theorem tent_subset_pos (U : Set E) : tent U ⊆ {p : E × ℝ | 0 < p.2} := by
  sorry

theorem tent_mono {U V : Set E} (h : U ⊆ V) : tent U ⊆ tent V := by
  sorry

/-- `N F` is lower semicontinuous: it is the supremum over `p` of the indicators of the open balls
`B(p.1, p.2)` times the constants `F p`. -/
theorem lowerSemicontinuous_nontangential (F : E × ℝ → ℝ≥0∞) :
    LowerSemicontinuous (nontangential F) := by
  sorry

end Metric

section Measurability

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

theorem measurableSet_cone (x : E) : MeasurableSet (cone x) := by
  sorry

/-- Every tent is measurable: `tent U = {t > 0} ∩ ⋂_{z ∉ U} {t ≤ |z − y|}`, and the intersection is
closed. -/
theorem measurableSet_tent (U : Set E) : MeasurableSet (tent U) := by
  sorry

theorem measurable_nontangential (F : E × ℝ → ℝ≥0∞) : Measurable (nontangential F) := by
  sorry

end Measurability

/-- The tent over a ball lies in the Carleson window: `T̂(B(c, r)) ⊆ B(c, r) × (0, r]`
(`2t = diam B(y, t) ≤ diam B(c, r) ≤ 2r`). -/
theorem tent_ball_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    (c : E) (r : ℝ) : tent (ball c r) ⊆ ball c r ×ˢ Ioc 0 r := by
  sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Carleson function `C(ν)(x) = sup_{B ∋ x} ν(T̂(B)) / |B|` (balls `B` of `E`). -/
def carlesonFn (ν : Measure (E × ℝ)) : E → ℝ≥0∞ :=
  ballMaximal fun c r ↦ ν (tent (ball c r))

/-- The average of `g` over the ball `B(y, t)`, as a function of `(y, t)`
(it is `0` for `t ≤ 0`, where the ball is empty). -/
def ballAverage (g : E → ℝ≥0∞) (p : E × ℝ) : ℝ≥0∞ :=
  (∫⁻ y in ball p.1 p.2, g y) / volume (ball p.1 p.2)

/-- The cone integral `A(ν)(x) = ∫_{Γ(x)} t^{-n} dν(y, t)`. -/
def coneIntegral (ν : Measure (E × ℝ)) (x : E) : ℝ≥0∞ :=
  ∫⁻ p in cone x, ENNReal.ofReal p.2 ^ (-(finrank ℝ E : ℝ)) ∂ν

theorem measurable_carlesonFn (ν : Measure (E × ℝ)) : Measurable (carlesonFn ν) := by
  sorry

/-- A ball `B ∋ x` gives `ν(T̂(B)) ≤ |B| · C(ν)(x)`. -/
theorem measure_tent_ball_le (ν : Measure (E × ℝ)) {x c : E} {r : ℝ} (hx : x ∈ ball c r) :
    ν (tent (ball c r)) ≤ volume (ball c r) * carlesonFn ν x := by
  sorry

theorem measurable_ballAverage {g : E → ℝ≥0∞} (hg : Measurable g) :
    Measurable (ballAverage g) := by
  sorry

/-- The nontangential maximal function of the ball averages is at most the (uncentered)
Hardy–Littlewood maximal function: `(y, t) ∈ Γ(x)` means `x ∈ B(y, t)`. -/
theorem nontangential_ballAverage_le (g : E → ℝ≥0∞) (x : E) :
    nontangential (ballAverage g) x ≤ hlMaximal g x := by
  sorry

theorem measurable_coneIntegral (ν : Measure (E × ℝ)) [SFinite ν] :
    Measurable (coneIntegral ν) := by
  sorry

omit [FiniteDimensional ℝ E] in
/-- The cone integral of a product measure `μ ⊗ w(t) dt|_s`: for each `y`, the `t`-integral runs
over `{t ∈ s : t > |x − y|}`. -/
theorem coneIntegral_prod_withDensity (μ : Measure E) (s : Set ℝ) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) (x : E) :
    coneIntegral (μ.prod ((volume.restrict s).withDensity w)) x =
      ∫⁻ y, (∫⁻ t in Ioi (dist x y) ∩ s, w t * ENNReal.ofReal t ^ (-(finrank ℝ E : ℝ))) ∂μ := by
  sorry

/-! ## §7. The tent estimate -/

/-- One ball: `ν(T̂(5B)) ≤ 5ⁿ ∫_B C(ν)` (both sides vanish if `r ≤ 0`). -/
theorem measure_tent_five_le (ν : Measure (E × ℝ)) (c : E) (r : ℝ) :
    ν (tent (ball c (5 * r))) ≤ 5 ^ finrank ℝ E * ∫⁻ x in ball c r, carlesonFn ν x := by
  sorry

/-- The tent estimate for the points of bounded height (Vitali covering lemma). -/
theorem measure_tent_le_of_le (ν : Measure (E × ℝ)) (U : Set E) (R : ℝ) :
    ν {p | p ∈ tent U ∧ p.2 ≤ R} ≤ 5 ^ finrank ℝ E * ∫⁻ x in U, carlesonFn ν x := by
  sorry

/-- **The tent estimate**: `ν(T̂(U)) ≤ 5ⁿ ∫_U C(ν)` for every `U ⊆ E` (no openness, boundedness or
measurability of `U` is needed). -/
theorem measure_tent_le (ν : Measure (E × ℝ)) (U : Set E) :
    ν (tent U) ≤ 5 ^ finrank ℝ E * ∫⁻ x in U, carlesonFn ν x := by
  sorry

/-! ## §8. The Carleson embedding -/

/-- **Carleson embedding**: `∫_{t > 0} F dν ≤ 5ⁿ ∫ C(ν) · N F` for measurable `F ≥ 0`
(layer cake and `{F ≥ s} ∩ {t > 0} ⊆ T̂({N F ≥ s})`). -/
theorem lintegral_le_carlesonFn_mul_nontangential (ν : Measure (E × ℝ)) {F : E × ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ p in {p : E × ℝ | 0 < p.2}, F p ∂ν ≤
      5 ^ finrank ℝ E * ∫⁻ x, carlesonFn ν x * nontangential F x := by
  sorry

/-! ## §9. The `A`–`C` estimate -/

/-- Pairing the cone integral with `g` (Tonelli): `∫ A(ν) g = |B(0,1)| ∫ avg_{B(y,t)} g dν(y,t)`. -/
theorem lintegral_coneIntegral_mul (ν : Measure (E × ℝ)) [SFinite ν] {g : E → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, coneIntegral ν x * g x = volume (ball (0 : E) 1) * ∫⁻ p, ballAverage g p ∂ν := by
  sorry

/-- The pairing bound behind the `A`–`C` estimate: if `ν` lives on the tent over `U`, then
`∫ A(ν) g ≤ |B(0,1)| 5ⁿ ∫_U C(ν) · M g`. -/
theorem lintegral_coneIntegral_mul_le (ν : Measure (E × ℝ)) [SFinite ν] {U : Set E}
    (hU : ν (tent U)ᶜ = 0) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, coneIntegral ν x * g x ≤
      volume (ball (0 : E) 1) * 5 ^ finrank ℝ E *
        ∫⁻ x in U, carlesonFn ν x * hlMaximal g x := by
  sorry

/-- **The `A`–`C` estimate** ([CMS, §6], the direction used in the paper, localized to `U`): for
`1 < p < ∞` there is `C` such that for every s-finite `ν` on `E × ℝ` living on the tent over `U`,
`∫_E A(ν)^p ≤ C ∫_U C(ν)^p`. -/
theorem lintegral_coneIntegral_rpow_le [Nontrivial E] {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure (E × ℝ)) [SFinite ν] (U : Set E), ν (tent U)ᶜ = 0 →
      ∫⁻ x, coneIntegral ν x ^ p ≤ ENNReal.ofReal C * ∫⁻ x in U, carlesonFn ν x ^ p := by
  sorry

end BrOC.Harmonic
```
<!-- END LEAN -->

---

## 11. NOTEBOOK candidates

All concern p. 574 (TeX l. 171–181) and p. 575 (TeX l. 265–267), where [CMS, §6] is cited.

- **D (route).** p. 574, l. 171–173 (and p. 575, l. 265–267): "By [CMS, §6], `A(μ̃)` belongs to `L^p(ℝⁿ)`, `1 < p`, simultaneously with
  `C(μ̃)`." The cited result is not in Mathlib; we prove the direction `∫ A(ν)^p ≤ C ∫ C(ν)^p` for every
  s-finite positive `ν` on `ℝⁿ × (0, ∞)`, `1 < p < ∞` (`lintegral_coneIntegral_rpow_le`), by Vitali, the tent
  estimate `ν(T̂(O)) ≤ 5ⁿ ∫_O C(ν)`, the Carleson embedding, the Hardy–Littlewood maximal theorem in `L^{p'}` and
  duality. The converse direction is not needed (for the measures `μ̃` of the paper it is the trivial bound
  `μ*_α ≤ T_α μ`).
- **D (definition).** p. 574, l. 175–179: `C(μ̃)(x) = sup{μ̃(Q(B))/|B| : x ∈ B}` with `Q(B)` the Carleson window.
  We use the tent `T̂(B) = {(y,t) : B(y,t) ⊆ B}` (`carlesonFn`); `T̂(B(c,r)) ⊆ B(c,r) × (0, r] = Q(B)`
  (`tent_ball_subset`), so our `C` is pointwise smaller and the inequality we prove is stronger. The paper
  itself notes that its `A`, `C` differ from those of [CMS].
- **S (localization).** New: if `ν` lives on the tent over `U`, then `‖A(ν)‖_{L^p(ℝⁿ)} ≲ ‖C(ν)‖_{L^p(U)}`
  (`N(F 1_{T̂(U)})` vanishes off `U`). Used in M04 to remove the tail estimate in the proof of Lemma 3.2.
- **T.** p. 590 (reference list): "[CMS] R. R. Coiffman" should be "Coifman" (already E-24 in
  `fixed/SOURCE_DIFFERENCES.md`; listed here because this module replaces that citation).

## 12. Requests

- None to other modules. M04 (same author) uses everything listed under *Provides*.
- For M01 (merge later, optional): this module needs no polar-coordinate integral; the only ball-volume fact
  used is Mathlib's `Measure.addHaar_ball_of_pos`.
