# M06 — §3.2: (b) ⇒ (c), the case `p = 1`, and (c) ⇒ (b) via Lemma 3.2 and Besicovitch

**Lean file** (namespace `BrOC`): `BrunaOrtegaCerda/Section32.lean`. It is a **plain file** (no `module`)
because it imports the plain file `BrunaOrtegaCerda/Lemma32.lean`; README §2.9 says a module can only import
modules. Imports:
- `BrunaOrtegaCerda.Basic` (module, M00);
- `BrunaOrtegaCerda.Foundations.Radial` (module, M01);
- `BrunaOrtegaCerda.Lemma32` (plain, M04; brings in M03);
- `BrunaOrtegaCerda.Domain.Covering` (module, M05; brings in `Domain/Distance.lean`).

**Paper.** §3.2, journal pp. 575–576 (PDF pages 6–7). TeX l. 226–239 is the `p = 1` paragraph and the
announcement of Lemma 3.2; l. 284–309 is the covering argument after Lemma 3.2. Theorem 3.1 is on p. 574,
TeX l. 208–224. Every formula was checked against the render of the printed PDF.

**Depends on.**
- M00:
  - `Defs.lean`: `localMaximal`, `localPotential`, `bdist`.
  - `Basic.lean`: `sigmaFinite_restrict` (moved there from this module, rv6 F4) and
    `ennreal_rpow_le_rpow_of_nonpos` (moved there from M03, rv6 F4), which says `x ≤ y → z ≤ 0 → y ^ z ≤ x ^ z`
    in `ℝ≥0∞`.
- M01 (`Foundations/Radial.lean`): `sphereArea`, `sphereArea_pos`, and `lintegral_ball_edist_rpow`, which is
  `∫_{B(x,r)} |x−y|^{−s} dy = σ_n r^{n−s}/(n−s)` for `s < n`.
- M04: `lemma3_2`, `truncMaximal`, `localMaximal_eq_truncMaximal` (proved by `rfl`).
- M05:
  - `Domain/Distance.lean`: `bdist_nonneg`, `bdist_le_bdist_add_dist`, `bdist_eq_zero_of_notMem`,
    `bdist_comparable`, `ball_subset_of_le_one`, `setOf_dist_lt_subset_ball`, `measurable_bdist`.
  - `Domain/Covering.lean`: `exists_besicovitchFamilies`, `BesicovitchFamilies.lintegral_le_of_forall_ball`.
- Mathlib (names checked with `grep`):
  - Lebesgue integrals: `lintegral_lintegral_swap`, `lintegral_indicator`, `lintegral_congr`,
    `lintegral_mono`, `lintegral_mono_set`, `setLIntegral_mono'`, `setLIntegral_const`,
    `setLIntegral_congr_fun`, `lintegral_const_mul'`, `lintegral_zero_measure`.
  - Measures: `Measure.restrict_restrict`, `Measure.restrict_apply`, `Measure.restrict_apply'`,
    `Measure.restrict_apply_le`, `Measure.restrict_empty`, `Measure.addHaar_ball_of_pos`, `measure_ball_pos`,
    `measure_ball_lt_top`, `measure_empty`.
  - Measurability: `measurableSet_lt`, `measurableSet_ball`, `Measurable.dist`, `measurable_edist`,
    `Measurable.pow_const`, `Measurable.const_mul`, `Measurable.ennreal_ofReal`, `Measurable.indicator`,
    `measurable_fst`, `measurable_snd`.
  - Sets and suprema: `Set.indicator_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`,
    `Set.inter_eq_left`, `Set.compl_inter_self`, `le_iSup₂`, `iSup₂_le`, `biSup_mono`, `iSup_congr`.
  - Metric: `Metric.ball_eq_empty`, `Metric.ball_subset_ball`, `Metric.ball_subset_closedBall`,
    `Metric.mem_ball`, `edist_dist`, `edist_comm`, `dist_comm`, `dist_nonneg`.
  - Miscellaneous: `Module.nontrivial_of_finrank_pos`.
  - `ENNReal`: `ENNReal.rpow_le_rpow`, `ENNReal.rpow_one`, `ENNReal.ofReal_rpow_of_pos`, `ENNReal.ofReal_mul`,
    `ENNReal.ofReal_mul'`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_ne_top`,
    `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_natCast`, `ENNReal.toReal_pos`,
    `ENNReal.mul_lt_top`, `ENNReal.lt_top_of_mul_ne_top_right`.
  - `Real`: `Real.rpow_natCast`, `Real.rpow_add`, `Real.rpow_two`, `Real.mul_rpow`, `Real.rpow_pos_of_pos`,
    `Real.rpow_nonneg`.

**Provides** (for M09, which assembles `theorem3_1` and `theorem3_1_one`; README §5):
- **(b) ⇒ (c), same `λ`:** `lintegral_localMaximal_rpow_lt_top`. It comes from the pointwise
  `localMaximal_le_localPotential` and the integrated `lintegral_localMaximal_rpow_le_localPotential`.
- **(c) ⇒ (b) for every `1 ≤ p`:** `lintegral_localPotential_rpow_lt_top_of_localMaximal`. If
  `μ*_λ ∈ L^p(Ω)` with `λ ∈ (0,1)`, then `T_{λ/16} μ ∈ L^p(Ω)`. The hypotheses are the local finiteness `hμ`,
  `Ω` open and `Ω` bounded. The quantitative form for `p > 1` is `lintegral_localPotential_rpow_le`.
- **`p = 1`:** `section32_one`. For every `λ ∈ (0,1)`, `T_λ μ ∈ L¹ ⟺ (d) ⟺ μ*_λ ∈ L¹`, assuming `Ω` open and
  `hμ`. The quantitative pieces, stated for s-finite `μ`, are `lintegral_localPotential_le`,
  `le_lintegral_localPotential` and `le_lintegral_localMaximal`.
- **Monotonicity in `λ`:** `localMaximal_mono`, `localPotential_mono`, `lintegral_localMaximal_rpow_mono`,
  `lintegral_localPotential_rpow_mono`, `truncMaximal_mono`.
- **Restriction to `Ω`:** `sigmaFinite_restrict` (M00, `Basic.lean`), `localPotential_restrict`, `localMaximal_restrict`,
  `lintegral_bdist_sq_restrict`.
- **Usable elsewhere** (M07, and M09 for §3.5):
  - `lintegral_lintegral_ball_swap` (Tonelli on `{|x − y| < λδ(x)}`);
  - `ball_subset_setOf_dist_lt`, `setOf_dist_lt_subset`, `measurableSet_dist_lt_bdist`;
  - `measure_ball_mul_le_localMaximal`;
  - `lintegral_ball_edist_rpow_two_sub`, which is `∫_{B(y,R)} |x−y|^{2−n} dx = (σ_n/2)R²`.
- **Internal:** `localPotential_le_lintegral_closedBall`, `truncMaximal_le_localMaximal`,
  `lintegral_ball_localPotential_rpow_le`.

**Notation.**

| Symbol | Meaning |
|---|---|
| `n` | `finrank ℝ E`, a real number when it appears in an exponent |
| `δ` | `bdist Ω` |
| `μ*_λ` | `localMaximal Ω λ μ` |
| `T_λ μ` | `localPotential Ω λ μ` |
| `B(x,r)` | `ball x r` (open) |
| `B̄(x,r)` | `closedBall x r` |
| `ω` | `volume (ball (0 : E) 1) ∈ (0, ∞)` |
| `ωr` | `ω.toReal > 0` |
| `σ_n` | `sphereArea E > 0` |
| `R_y` | `{x | dist x y < λ * δ x}`, the section of the region `{(x,y) : y ∈ B(x, λδ(x))}` |
| `μ|_Ω` | `μ.restrict Ω` |
| `hμ` | `∀ K, IsCompact K → K ⊆ Ω → μ K < ∞` (README §2.4, convention of 2026-11-26) |

"(b)", "(c)" and "(d)" refer to Theorem 3.1 (p. 574):
- (b) is `∫_Ω (T_λ μ)^p < ∞`;
- (c) is `∫_Ω (μ*_λ)^p < ∞`;
- (d) is `∫ δ² dμ < ∞`, written `∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞`, exactly as in the pinned
  `theorem3_1_one`.

---

## 0. Overview and differences from the paper

§3.2 proves three things.

### 0.1 (b) ⇒ (c)

The paper says this holds "because `μ*_λ ≤ T_λ μ`". It is formalized pointwise for `n ≥ 2`: for
`0 < r ≤ λδ(x)` and `|x − y| < r`, `|x − y|^{2−n} ≥ r^{2−n}`. There is no hypothesis on `Ω`, `μ` or `λ`.

### 0.2 `p = 1`: (b) ⟺ (c) ⟺ (d)

By Tonelli, `∫_Ω T_λ μ = ∫ I_λ(y) dμ(y)`, where `I_λ(y) = ∫_{R_y} |x − y|^{2−n} dx`. The paper's
"`δ(x) ≃ δ(y)` whenever `|x − y| ≤ λδ(x)`" becomes the inclusions
`B(y, aδ(y)) ⊆ R_y ⊆ B(y, bδ(y))`, with `a = λ/(1+λ)` and `b = λ/(1−λ)`.

M01's exact polar integral `∫_{B(y,R)} |x−y|^{2−n} dx = (σ_n/2)R²` treats `n = 2` (kernel `≡ 1`) and
`n ≥ 3` (unbounded kernel) uniformly. It gives
`(σ_n/2)a² ∫δ² dμ ≤ ∫_Ω T_λ μ ≤ (σ_n/2)b² ∫δ² dμ`.

For `μ*_λ`: `μ*_λ(x) ≥ μ(B(x, λδ(x))) (λδ(x))^{2−n}`, and Tonelli gives `c ∫δ² dμ ≤ ∫_Ω μ*_λ`.

Tonelli needs `μ` to be s-finite, so the quantitative lemmas take `[SFinite μ]`. `section32_one` assumes only
what README §2.4 allows: `μ` is finite on the compact subsets of the open set `Ω`. It applies the
quantitative lemmas to `μ|_Ω`, which is σ-finite (`sigmaFinite_restrict`). Passing to `μ|_Ω` changes none of
the three quantities:
- `T_λ μ` and `μ*_λ` are unchanged for `λ ≤ 1`, because every ball involved lies in `Ω`;
- `∫δ² dμ` is unchanged, because `δ = 0` off `Ω`.

### 0.3 (c) ⇒ (b) for `p > 1`

**The paper's argument.** Cover `Ω` by Besicovitch families of balls `B_x = B(x, τδ(x))`. Apply Lemma 3.2 on
each `B_x` with `ε = τδ(x)`. Then use the bounded overlap of `B'_x = B(x, 3τδ(x))`.

**The problem.** As printed, the radii do not match (`SOURCE_DIFFERENCES` E-21; NOTEBOOK item 1 below):
- At `x' ∈ B_x`, the inner integral of Lemma 3.2 is over `|x' − y| ≤ τδ(x)`. But `T_τ μ(x')` integrates over
  `|x' − y| < τδ(x')`, and `δ(x')` can be as large as `(1+τ)δ(x)`.
- At `x' ∈ B'_x`, `sup_{r ≤ 5τδ(x)}` is not bounded by `μ*_{5τ}(x')` when `δ(x') < δ(x)`.

**The formalization.** It uses two parameters: a covering parameter `σ` and a potential parameter `τ`.
- `τ(1 + σ) ≤ σ` gives `B(x', τδ(x')) ⊆ B̄(x', σδ(x₀))` for `x' ∈ B(x₀, σδ(x₀))`.
- `5σ ≤ λ(1 − 3σ)` gives `5σδ(x₀) ≤ λδ(x')` for `x' ∈ B(x₀, 3σδ(x₀))`.
- The choice `σ = λ/8`, `τ = λ/16` works for every `0 < λ ≤ 1`.

The result is `∫_Ω (T_{λ/16} μ)^p ≤ C(Ω, p, λ) ∫_Ω (μ*_λ)^p` (`lintegral_localPotential_rpow_le`). It uses
M05's bounded overlap with `κ = 3`, which applies because `3σ = 3λ/8 < 1`.

**Details.**
- Lemma 3.2 (M04) has no support hypothesis, so the paper's restriction "`μ` on `B(0, 8ε)`" is not needed.
  That restriction is where `τ < 1/8` comes from, since it requires `B(x, 8τδ(x)) ⊆ Ω`.
- The inner integral of Lemma 3.2 is over the closed ball `B̄(x, ε)`. `T_τ μ` integrates over an open ball
  contained in it (`lintegral_mono_set`).
- M05's `BesicovitchFamilies.lintegral_le_of_forall_ball` needs no measurability of `F`, `G` (rv2 F2: its proof
  uses only the superadditivity `∫⁻ f + ∫⁻ g ≤ ∫⁻ (f + g)` and `lintegral_const_mul'` with a finite constant).
  In any case `μ*_λ` is lower semicontinuous, hence measurable, for every Borel measure (M00's
  `measurable_localMaximal`). The paper does not mention measurability (NOTEBOOK item 6).

### 0.4 (c) ⇒ (b) for `p = 1`

For `p = 1`, (c) ⇒ (b) goes through (d). `lintegral_localPotential_rpow_lt_top_of_localMaximal` combines both
cases: the conclusion `T_{λ/16} μ ∈ L^p(Ω)` holds for every `1 ≤ p`.

### 0.5 Independence of `λ`

Theorem 3.1 (p. 574) adds: "In particular, conditions (b), (c) do not depend on `λ`". §3.2 alone does not
prove this.
- **`p = 1`:** independence *is* proved here. (b)_λ ⟺ (d) ⟺ (c)_λ holds for every `λ ∈ (0,1)`
  (`section32_one`).
- **`p > 1`:** §3.2 gives only:
  - (b)_λ ⇒ (c)_λ;
  - (c)_λ ⇒ (b)_{λ/16};
  - monotonicity, where smaller `λ` is easier: (b)_{λ'} ⇒ (b)_λ and (c)_{λ'} ⇒ (c)_λ for `λ ≤ λ'`.

For `p > 1`, independence needs the full cycle. It is assembled in M09 (`theorem3_1`):

| Step | Where |
|---|---|
| (a) ⇒ (b) for all λ | §3.3, M07 |
| (b) for all λ ⇒ (c) for all λ | here |
| (c) for all λ ⇒ (c) for some λ | trivial |
| (c) for some λ ⇒ (b) for some τ | here |
| (b) ⇒ (a) | §3.5, M09 |

### 0.6 Hypotheses

Each statement carries only what its proof uses:
- `hn : 2 ≤ finrank ℝ E`, where the proof needs `2 − n ≤ 0` or `Nontrivial E`;
- `IsOpen Ω` and `Bornology.IsBounded Ω`, for the Besicovitch covering (`exists_besicovitchFamilies`);
- `IsOpen Ω`, also for the restriction to `Ω` (σ-finiteness of `μ|_Ω`, measurability of `Ω`);
- `[SFinite μ]`, in the quantitative Tonelli lemmas;
- `hμ`, in the two statements M09 applies directly (`section32_one`,
  `lintegral_localPotential_rpow_lt_top_of_localMaximal`).

`μ Ωᶜ = 0` is never assumed. M09 gets `IsOpen` and `IsBounded` from `IsC2Domain Ω` (`IsC2Domain.isOpen`,
`IsC2Domain.isBounded`).

---

## 1. Restriction of `μ` to `Ω`

### 1.1 `sigmaFinite_restrict` (`hΩo : IsOpen Ω`, `hμ`) — moved to M00

`BrOC.sigmaFinite_restrict` now lives in `Basic.lean` (M00 §4.4; rv6 F4: one copy shared by M06, M09, M10,
instead of this module's and M10's `sigmaFinite_restrict_of_isOpen`). Same statement, for any proper space with
`OpensMeasurableSpace` (here `E` is finite-dimensional, hence proper, and Borel). Proof (M00 §4.4): first
`IsRadonOn Ω (μ.restrict Ω)` (`μ.restrict Ω Ωᶜ = μ (Ωᶜ ∩ Ω) = 0` by
`Measure.restrict_apply' hΩo.measurableSet`, `Set.compl_inter_self`; `μ.restrict Ω K ≤ μ K < ∞` by
`Measure.restrict_apply_le` and `hμ`), then `IsRadonOn.sigmaFinite this hΩo`.

### 1.2 `localPotential_restrict` (`λ ≤ 1`)

Let `B := ball x (λδ(x))`.
1. `B ⊆ Ω`, by M05's `ball_subset_of_le_one hlam x`.
2. After unfolding, the left side is `∫⁻ y in B, f y ∂(μ.restrict Ω)`.
3. `(μ.restrict Ω).restrict B = μ.restrict (B ∩ Ω)`, by `Measure.restrict_restrict measurableSet_ball`.
4. `B ∩ Ω = B`, by `Set.inter_eq_left.2`.

### 1.3 `localMaximal_restrict` (`λ ≤ 1`)

Unfold and use `iSup_congr fun r ↦ iSup_congr fun hr ↦ _`. For `r ∈ Ioc 0 (λδ(x))`:
1. `ball x r ⊆ ball x (λδ(x)) ⊆ Ω`, by `Metric.ball_subset_ball hr.2` and `ball_subset_of_le_one hlam x`.
2. So `μ.restrict Ω (ball x r) = μ (ball x r ∩ Ω) = μ (ball x r)`, by
   `Measure.restrict_apply measurableSet_ball` and `Set.inter_eq_left.2`.

### 1.4 `lintegral_bdist_sq_restrict` (`hΩ : MeasurableSet Ω`)

Let `f x = ofReal (δ(x)²)`.
1. `∫⁻ f ∂(μ.restrict Ω) = ∫⁻ x, Ω.indicator f x ∂μ`, by `(lintegral_indicator hΩ f).symm`.
2. `Ω.indicator f = f` pointwise (`lintegral_congr`):
   - for `x ∈ Ω`, by `Set.indicator_of_mem`;
   - for `x ∉ Ω`, by `Set.indicator_of_notMem`, and `f x = ofReal (0 ^ 2) = 0` by `bdist_eq_zero_of_notMem`.

---

## 2. Monotonicity in `λ`; `μ*_λ ≤ T_λ μ`

### 2.1 `truncMaximal_mono` (`R ≤ R'`)

Unfold `truncMaximal` and use `biSup_mono fun r hr ↦ ⟨hr.1, hr.2.trans h⟩`, since `Ioc 0 R ⊆ Ioc 0 R'`.

### 2.2 `localMaximal_mono`, `localPotential_mono` (`λ ≤ λ'`)

First, `λδ(x) ≤ λ'δ(x)` by `mul_le_mul_of_nonneg_right h (bdist_nonneg Ω x)`.
- `localMaximal`: rewrite both sides with `localMaximal_eq_truncMaximal` (`rfl`), then apply §2.1.
- `localPotential`: `lintegral_mono_set (Metric.ball_subset_ball this)`. No measurability is needed.

### 2.3 `lintegral_localMaximal_rpow_mono`, `lintegral_localPotential_rpow_mono` (`0 ≤ p`, `λ ≤ λ'`)

`lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (§2.2 …) hp`.

### 2.4 `localMaximal_le_localPotential` (`hn : 2 ≤ n`)

Let `e = 2 − n ≤ 0`; here `(2 : ℝ) ≤ n` comes from `exact_mod_cast hn`. Unfold `localMaximal`, apply
`iSup₂_le`, and fix `r ∈ Ioc 0 (λδ(x))`.
1. `μ(B(x,r)) * ofReal r ^ e = ∫⁻ y in ball x r, ofReal r ^ e ∂μ`, by `setLIntegral_const` and `mul_comm`.
2. For `y ∈ ball x r`:
   - `edist x y = ofReal (dist x y) ≤ ofReal r`, by `edist_dist`, `dist_comm`, `Metric.mem_ball` and
     `ENNReal.ofReal_le_ofReal`;
   - hence `ofReal r ^ e ≤ edist x y ^ e`, by `ennreal_rpow_le_rpow_of_nonpos _ he` (M00);
   - so the integral of step 1 is `≤ ∫⁻ y in ball x r, edist x y ^ e ∂μ`, by
     `setLIntegral_mono' measurableSet_ball`.
3. That is `≤ ∫⁻ y in ball x (λδ(x)), edist x y ^ e ∂μ = T_λ μ(x)`, by
   `lintegral_mono_set (Metric.ball_subset_ball hr.2)`.

For `n = 2`, `e = 0` and every power is `1` (`ENNReal.rpow_zero`), which is consistent.

### 2.5 `lintegral_localMaximal_rpow_le_localPotential` (`0 ≤ p`) and `lintegral_localMaximal_rpow_lt_top`

`lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (§2.4) hp`, then `(…).trans_lt h`.

### 2.6 `measure_ball_mul_le_localMaximal` (no hypothesis)

The claim is `μ(B(x, λδ(x))) · ofReal(λδ(x))^{2−n} ≤ μ*_λ(x)`.
- If `0 < λδ(x)`: `le_iSup₂ (f := fun r _ ↦ μ (ball x r) * ofReal r ^ (2 − n)) (λδ(x)) ⟨h, le_rfl⟩`.
- Otherwise:
  - `ball x (λδ(x)) = ∅`, by `Metric.ball_eq_empty.2 (not_lt.1 h)`;
  - so the left side is `0 * _ = 0`, by `measure_empty` and `zero_mul`. Note that `ofReal 0 ^ (2 − n)` may be
    `∞`, but `0 * ∞ = 0` in `ℝ≥0∞`;
  - conclude with `zero_le _`.

---

## 3. The Newtonian kernel on balls

### 3.1 `lintegral_ball_edist_rpow_two_sub` (`hn`, `0 ≤ R`)

The claim is `∫⁻ x in ball y R, edist x y ^ (2 − n) = ofReal (σ_n/2 · R²)`.
1. `haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega)`.
2. Rewrite the integrand on the ball, using `setLIntegral_congr_fun measurableSet_ball` or `simp_rw`:
   - `edist x y = edist y x`, by `edist_comm`;
   - `2 − n = −(n − 2)`, by `neg_sub`.
3. M01's `lintegral_ball_edist_rpow y hR (s := (n:ℝ) − 2) (by linarith)` gives
   `ofReal (σ_n / (n − (n − 2)) · R ^ (n − (n − 2)))`.
4. Simplify `(n:ℝ) − (n − 2) = 2` (`ring`) and use `Real.rpow_two`.

This exact value gives both the lower bound (§5.2) and the upper bound (§5.1). For `n = 2`, `σ_2/2 · R² = πR²`
is `|B(y,R)|`.

---

## 4. Tonelli on the region `{(x, y) : |x − y| < λδ(x)}`

### 4.1 `measurableSet_dist_lt_bdist`

`measurableSet_lt (measurable_snd.dist measurable_fst) (((measurable_bdist Ω).comp measurable_fst).const_mul lam)`.
The product `E × E` is Borel because `E` is second countable.

### 4.2 `setOf_dist_lt_subset`

Suppose `dist x y < λδ(x)` and `x ∉ Ω`. Then `δ(x) = 0` (`bdist_eq_zero_of_notMem`), so `dist x y < 0`, which
contradicts `dist_nonneg`.

### 4.3 `ball_subset_setOf_dist_lt` (`0 < λ`)

Let `a = λ/(1+λ)`, take `x ∈ ball y (aδ(y))`, and write `d = dist x y < aδ(y)`.
1. Multiply by `1 + λ > 0`: `(1 + λ) d < λδ(y)`, since `a(1+λ) = λ` (`div_mul_cancel₀`).
2. `bdist_le_bdist_add_dist Ω x y` gives `δ(y) ≤ δ(x) + d`.
3. So `λδ(y) ≤ λδ(x) + λd`, by `mul_le_mul_of_nonneg_left` with `λ ≥ 0`.
4. Hence `d < λδ(y) − λd ≤ λδ(x)` (`linarith`).

### 4.4 `lintegral_lintegral_ball_swap` (`[SFinite μ]`, `hK : Measurable (uncurry K)`)

The claim is `∫⁻ x in Ω, ∫⁻ y in B(x, λδ(x)), K x y ∂μ = ∫⁻ y, (∫⁻ x in R_y, K x y) ∂μ`.

Let `S := {q : E × E | dist q.2 q.1 < λ δ(q.1)}` (§4.1) and `f x y := S.indicator (uncurry K) (x, y)`. Then
`Function.uncurry f = S.indicator (uncurry K)` (`funext`, `Prod.mk.eta`), which is measurable by
`hK.indicator hS`.
1. **Inner integral as a full integral.** For each `x`:
   - `∫⁻ y in ball x (λδ(x)), K x y ∂μ = ∫⁻ y, (ball x (λδ(x))).indicator (K x) y ∂μ`, by
     `(lintegral_indicator measurableSet_ball _).symm`;
   - this equals `∫⁻ y, f x y ∂μ` by `lintegral_congr`: both integrands are
     `if dist y x < λδ(x) then K x y else 0` (`Set.indicator_apply`, `Metric.mem_ball`, `Set.mem_setOf_eq`).
2. **Swap.** `lintegral_lintegral_swap (μ := volume.restrict Ω) (ν := μ) (hK.indicator hS).aemeasurable` gives
   `∫⁻ x in Ω, ∫⁻ y, f x y ∂μ = ∫⁻ y, ∫⁻ x in Ω, f x y ∂μ`. Here `volume.restrict Ω` is σ-finite
   (`Restrict.sigmaFinite`).
3. **Identify the new inner integral.** For each `y`:
   - `f x y = R_y.indicator (fun x ↦ K x y) x`, using `dist y x = dist x y` (`dist_comm`);
   - `R_y` is measurable: `measurableSet_lt (measurable_id.dist measurable_const)
     ((measurable_bdist Ω).const_mul lam)`;
   - so `∫⁻ x in Ω, f x y = ∫⁻ x in R_y, K x y ∂(volume.restrict Ω)` (`lintegral_indicator hR`);
   - this is `∫⁻ x in R_y ∩ Ω, K x y` (`Measure.restrict_restrict hR`);
   - and `R_y ∩ Ω = R_y` (`Set.inter_eq_left.2 (setOf_dist_lt_subset Ω lam y)`).

Combine steps 1–3 with `lintegral_congr`.

---

## 5. `p = 1`: (b) ⟺ (c) ⟺ (d) (p. 575, TeX l. 227–236)

Throughout:
- `D := ∫⁻ x, ofReal (δ(x)²) ∂μ`;
- `K₀ x y := edist x y ^ (2 − n)`, with `hK₀ : Measurable (uncurry K₀) := measurable_edist.pow_const _`.

Unfolding `localPotential`, `∫⁻ x in Ω, T_λ μ x = ∫⁻ x in Ω, ∫⁻ y in ball x (λδ(x)), K₀ x y ∂μ`. So §4.4 gives

  **(T)** `∫⁻ x in Ω, T_λ μ x = ∫⁻ y, (∫⁻ x in R_y, K₀ x y) ∂μ`.

### 5.1 `lintegral_localPotential_le` (`hn`, `λ < 1`)

The claim is `∃ C, ∀ Ω μ [SFinite μ], ∫_Ω T_λ μ ≤ ofReal C · D`.

**Case `λ ≤ 0`.** Every `ball x (λδ(x))` is empty (`Metric.ball_eq_empty`), so `T_λ μ ≡ 0` and the left side
is `0`. Take `C = 0`.

**Case `0 < λ < 1`.** Let `b := λ/(1 − λ) > 0` and `C := σ_n/2 · b²`. Fix `Ω` and `μ`. By (T), it suffices
(by `lintegral_mono`, then `lintegral_const_mul' _ _ ENNReal.ofReal_ne_top`) to show, for each `y`,

  `∫⁻ x in R_y, K₀ x y ≤ ofReal C · ofReal (δ(y)²)`.

1. `∫⁻ x in R_y, K₀ x y ≤ ∫⁻ x in ball y (bδ(y)), K₀ x y`, by
   `lintegral_mono_set (setOf_dist_lt_subset_ball hlam y)`. M05's statement has exactly the set
   `{x | dist x y < λ * bdist Ω x}` and the ball `ball y (λ / (1 − λ) * bdist Ω y)`.
2. That integral equals `ofReal (σ_n/2 · (bδ(y))²)`, by §3.1 with `bδ(y) ≥ 0`.
3. This is `ofReal (C · δ(y)²) = ofReal C · ofReal (δ(y)²)`, by `mul_pow`, `ring` and
   `ENNReal.ofReal_mul' (sq_nonneg _)`.

### 5.2 `le_lintegral_localPotential` (`hn`, `0 < λ`)

The claim is `∃ c > 0, ∀ Ω μ [SFinite μ], ofReal c · D ≤ ∫_Ω T_λ μ`.
1. Let `a := λ/(1+λ) > 0` and `c := σ_n/2 · a² > 0` (`sphereArea_pos`).
2. Fix `Ω` and `μ`. Then `ofReal c · D = ∫⁻ y, ofReal c · ofReal (δ(y)²) ∂μ`, by
   `(lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm`.
3. For each `y`:
   - `ofReal c · ofReal (δ(y)²) = ofReal (σ_n/2 · (aδ(y))²)`, by `← ENNReal.ofReal_mul hc.le`, `mul_pow` and
     `ring_nf`;
   - this equals `∫⁻ x in ball y (aδ(y)), K₀ x y`, by §3.1 with `R = aδ(y) ≥ 0`;
   - that is `≤ ∫⁻ x in R_y, K₀ x y`, by `lintegral_mono_set (ball_subset_setOf_dist_lt hlam Ω y)`.
4. Conclude with `lintegral_mono` and (T).

No upper restriction on `λ` is needed.

### 5.3 `le_lintegral_localMaximal` (`hn`, `0 < λ`)

The claim is `∃ c > 0, ∀ Ω μ [SFinite μ], ofReal c · D ≤ ∫_Ω μ*_λ`.

1. **Constants.** Let `a := λ/(1+λ) > 0`, `β := λ(1 + a) > 0`, and `c := β^{(2:ℝ)−n} · aⁿ · ωr > 0`
   (`Real.rpow_pos_of_pos`, `pow_pos`). Here `ωr > 0` by
   `ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne`.

2. **Reduction to the region.** Fix `Ω` and `μ`. Let `K₁ x y := ofReal (λδ(x)) ^ (2 − n)`, which does not
   depend on `y`; it is measurable by
   `((((measurable_bdist Ω).comp measurable_fst).const_mul lam).ennreal_ofReal).pow_const _`. Then:
   - `∫_Ω μ*_λ ≥ ∫⁻ x in Ω, μ(B(x, λδ(x))) · ofReal(λδ(x))^{2−n}`, by `lintegral_mono` and §2.6;
   - `= ∫⁻ x in Ω, ∫⁻ y in ball x (λδ(x)), K₁ x y ∂μ`, by `setLIntegral_const` and `mul_comm`;
   - `= ∫⁻ y, (∫⁻ x in R_y, K₁ x y) ∂μ`, by §4.4.

3. **Pointwise bound.** For each `y`, with `d := δ(y) ≥ 0`, show `ofReal c · ofReal (d²) ≤ ∫⁻ x in R_y, K₁ x y`.
   - **Case `d = 0`.** The left side is `ofReal c · ofReal 0 = 0`.
   - **Case `d > 0`.**
     1. Shrink the domain: `∫⁻ x in R_y, K₁ x y ≥ ∫⁻ x in ball y (ad), K₁ x y`, by
        `lintegral_mono_set (ball_subset_setOf_dist_lt hlam Ω y)`.
     2. Bound the integrand: `∫⁻ x in ball y (ad), K₁ x y ≥ ∫⁻ x in ball y (ad), ofReal (βd) ^ (2−n)`, by
        `setLIntegral_mono' measurableSet_ball`. For `x ∈ ball y (ad)`:
        - `dist y x ≤ aδ(y)`, by `Metric.mem_ball`, `dist_comm` and `le_of_lt`;
        - so `δ(x) ≤ (1 + a)δ(y)`, by `(bdist_comparable this).2` centred at `y`;
        - hence `λδ(x) ≤ βd`, by `mul_le_mul_of_nonneg_left _ hlam.le` and `mul_assoc`;
        - therefore `ofReal (βd) ^ (2−n) ≤ ofReal (λδ(x)) ^ (2−n)`, by
          `ennreal_rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal _) _` (M00).
     3. Evaluate: the constant integral is `ofReal (βd) ^ (2−n) · volume (ball y (ad))`
        (`setLIntegral_const`), which equals `ofReal ((βd)^{2−n}) · ofReal ((ad)ⁿ) · ω`
        (`ENNReal.ofReal_rpow_of_pos`, `Measure.addHaar_ball_of_pos`).
     4. Identify: this is `ofReal c · ofReal (d²)`. The real identity is `(βd)^{2−n} (ad)ⁿ ωr = c d²`, from
        `Real.mul_rpow hβ.le hd.le`, `mul_pow`, and `d^{2−n} dⁿ = d^{(2−n)+n} = d²` (`← Real.rpow_natCast`,
        `← Real.rpow_add hd`, `Real.rpow_two`). Assemble with `← ENNReal.ofReal_mul` (all factors are `≥ 0`)
        and `ENNReal.ofReal_toReal measure_ball_lt_top.ne`.

4. **Conclusion.** `ofReal c · D = ∫⁻ y, ofReal c · ofReal (δ(y)²) ∂μ ≤ ∫⁻ y, ∫⁻ x in R_y, K₁ x y ∂μ ≤ ∫_Ω μ*_λ`.

On `B(y, aδ(y))`, `δ(x) ≤ (1+a)δ(y)` follows directly from `bdist_comparable` at `y`. So, unlike §5.1, this
does not need `λ < 1`.

### 5.4 `section32_one` (`hn`, `hΩo : IsOpen Ω`, `hμ`, `λ ∈ Ioo 0 1`)

1. **Pass to `μ|_Ω`.** Let `μ' := μ.restrict Ω` and `haveI := sigmaFinite_restrict hΩo hμ`. Rewrite the three
   quantities for `μ'`:
   - `T_λ μ' = T_λ μ`, by `localPotential_restrict Ω hlam.2.le μ` (pointwise, `lintegral_congr`);
   - `μ*_λ μ' = μ*_λ μ`, by `localMaximal_restrict Ω hlam.2.le μ`;
   - `D' = D`, by `lintegral_bdist_sq_restrict hΩo.measurableSet μ`.

   It therefore suffices to prove the claim for `μ'`, which is s-finite.

2. **Constants.** Take `C` from 5.1 (using `hlam.2`), `⟨c, hc, -⟩` from 5.2 (using `hlam.1`) and
   `⟨c', hc', -⟩` from 5.3 (using `hlam.1`), all specialised to `Ω` and `μ'`.

3. **The four implications.**
   - `∫_Ω T_λ < ∞ → D < ∞`: `ofReal c · D ≤ ∫_Ω T_λ < ∞`, so `ofReal c · D ≠ ∞`. Conclude with
     `ENNReal.lt_top_of_mul_ne_top_right this (ENNReal.ofReal_pos.2 hc).ne'`.
   - `D < ∞ → ∫_Ω T_λ < ∞`: `(5.1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD)`.
   - `∫_Ω μ*_λ < ∞ → D < ∞`: as the first item, using 5.3.
   - `D < ∞ → ∫_Ω μ*_λ < ∞`: `∫_Ω μ*_λ ≤ ∫_Ω T_λ` (`lintegral_mono`, §2.4), which is `< ∞` by the second item.

For M09: with `p = 1`, `x ^ (1 : ℝ) = x` (`ENNReal.rpow_one`) turns the `^ p` forms of (b) and (c) into these.

---

## 6. `p > 1`: (c) ⇒ (b) (p. 576, TeX l. 284–309)

### 6.1 `localPotential_le_lintegral_closedBall` (`0 ≤ τ`, `τ(1+σ) ≤ σ`, `x ∈ B(x₀, σδ(x₀))`)

1. `dist x₀ x < σδ(x₀)`, by `Metric.mem_ball` and `dist_comm`.
2. `δ(x) ≤ δ(x₀) + dist x₀ x ≤ (1 + σ)δ(x₀)`, by `bdist_le_bdist_add_dist Ω x₀ x`.
3. Hence `τδ(x) ≤ τ(1+σ)δ(x₀) ≤ σδ(x₀)`, by `mul_le_mul_of_nonneg_left _ hτ`, then
   `mul_le_mul_of_nonneg_right hτσ (bdist_nonneg Ω x₀)`, and `mul_assoc`.
4. So `ball x (τδ(x)) ⊆ ball x (σδ(x₀)) ⊆ closedBall x (σδ(x₀))`, by `Metric.ball_subset_ball` and
   `Metric.ball_subset_closedBall`.
5. `T_τ μ(x) ≤ …` by `lintegral_mono_set`.

### 6.2 `truncMaximal_le_localMaximal` (`0 ≤ λ`, `5σ ≤ λ(1 − 3σ)`, `x ∈ B(x₀, 3(σδ(x₀)))`)

1. `dist x₀ x ≤ (3σ)δ(x₀)`, by `Metric.mem_ball`, `dist_comm`, `mul_assoc` and `le_of_lt`.
2. So `(1 − 3σ)δ(x₀) ≤ δ(x)`, by `(bdist_comparable this).1`.
3. Then `5(σδ(x₀)) = (5σ)δ(x₀) ≤ λ(1 − 3σ)δ(x₀) ≤ λδ(x)`, by
   `mul_le_mul_of_nonneg_right h5 (bdist_nonneg _ _)`, `mul_le_mul_of_nonneg_left _ hlam` and `mul_assoc`.
4. Conclude with `truncMaximal_mono μ this x` and `localMaximal_eq_truncMaximal` (`rfl`).

The hypothesis `0 ≤ λ` is genuinely needed and must not be removed in review: `σ = 1`, `λ = −3` satisfy
`5σ ≤ λ(1 − 3σ)` (`5 ≤ 6`), but `μ*_{−3} ≡ 0` while `truncMaximal μ (5δ(x₀)) x > 0` for, e.g., `μ` a Dirac mass
near `x`.

### 6.3 `lintegral_ball_localPotential_rpow_le` (`1 < p`)

The claim is: `∃ C, ∀ Ω μ σ τ λ, 0 ≤ τ → τ(1+σ) ≤ σ → 0 ≤ λ → 5σ ≤ λ(1 − 3σ) → ∀ x₀,
∫_{B(x₀, σδ(x₀))} (T_τ μ)^p ≤ ofReal C ∫_{B(x₀, 3σδ(x₀))} (μ*_λ)^p`.

1. `obtain ⟨C, hC⟩ := lemma3_2 (E := E) hp` and use this `C`. It depends only on `p` and `E`.
2. Fix the data and let `ε := σ * bdist Ω x₀`.
3. `∫⁻ x in ball x₀ ε, T_τ μ(x)^p ≤ ∫⁻ x in ball x₀ ε, (∫⁻ y in closedBall x ε, edist x y ^ (2 − n) ∂μ)^p`,
   by `setLIntegral_mono' measurableSet_ball fun x hx ↦ ENNReal.rpow_le_rpow (§6.1 …) (by linarith)`.
4. That is `≤ ofReal C · ∫⁻ x in ball x₀ (3 * ε), truncMaximal μ (5 * ε) x ^ p`, by `hC x₀ ε μ`. The inner
   supremum of `lemma3_2` is `truncMaximal μ (5 * ε) x` by definition (`show`/`rfl`).
5. `∫⁻ x in ball x₀ (3 * ε), truncMaximal μ (5ε) x ^ p ≤ ∫⁻ x in ball x₀ (3 * ε), μ*_λ(x) ^ p`, by
   `setLIntegral_mono' measurableSet_ball`, §6.2 and `ENNReal.rpow_le_rpow`. Multiply by `ofReal C`
   (`gcongr`; in this Mathlib `mul_le_mul_right h a : a * b ≤ a * c`, the primed names are gone).
6. Rewrite `3 * (σ * δ(x₀)) = 3 * σ * δ(x₀)` (`mul_assoc`) to match the statement, which is M05's `hloc` form
   with `κ = 3`.

No condition on `x₀ ∈ Ω`, `σ > 0` or `μ` is needed: if `σδ(x₀) ≤ 0`, the left ball is empty.

### 6.4 `lintegral_localPotential_rpow_le` (`hn`, `IsOpen Ω`, bounded, `1 < p`, `0 < λ ≤ 1`)

The claim is `∃ C, ∀ μ, ∫_Ω (T_{λ/16} μ)^p ≤ ofReal C ∫_Ω (μ*_λ)^p`.
1. `haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega)`.
2. **Parameters.** Let `σ := λ/8`. Then `hσ : 0 < σ` and `h3σ : 3 * σ < 1` (because `3λ/8 ≤ 3/8`). The
   hypotheses of §6.3 with `τ = λ/16` hold:
   - `0 ≤ λ/16`;
   - `λ/16 · (1 + λ/8) ≤ λ/8`, which is `λ²/128 ≤ λ/16`, i.e. `λ ≤ 8` (`nlinarith`);
   - `0 ≤ λ`;
   - `5(λ/8) ≤ λ(1 − 3λ/8)`, which is `3λ²/8 ≤ 3λ/8`, i.e. `λ ≤ 1` for `λ > 0` (`nlinarith`).
3. **Covering.** `obtain ⟨B⟩ := exists_besicovitchFamilies hΩo hΩb hσ`. This is a `BesicovitchFamilies Ω σ`,
   chosen once and independent of `μ`.
4. **Local estimate.** `obtain ⟨C₁, hC₁⟩ := lintegral_ball_localPotential_rpow_le (E := E) hp`.
5. **Constant.** Let `N₃ := ((3 + 1) * (1 + 3 * σ) / (1 − 3 * σ)) ^ finrank ℝ E ≥ 0` (`1 − 3σ > 0`,
   `positivity`). This is exactly M05's overlap constant with `κ = 3`, `τ = σ`, and it is `≤ (44/5)ⁿ` since
   `σ < 1/8`. Let `C := (B.N : ℝ) * C₁ * N₃`. Then `ofReal C = (B.N : ℝ≥0∞) * ofReal C₁ * ofReal N₃`, by
   `ENNReal.ofReal_mul' hN₃`, `ENNReal.ofReal_mul (Nat.cast_nonneg _)` and `ENNReal.ofReal_natCast`. This also
   holds if `C₁ < 0`.
6. **Apply the covering lemma.** Given `μ`, use `B.lintegral_le_of_forall_ball (κ := 3) hσ (by linarith) hloc`
   (no measurability argument since rv2 F2) with:
   - `F x := T_{λ/16} μ(x)^p` and `G x := μ*_λ(x)^p`;
   - `C := ofReal C₁`;
   - `hloc x _ := hC₁ Ω μ σ (λ/16) λ … x`, with the four inequalities of step 2.

   The conclusion `∫_Ω F ≤ B.N * ofReal C₁ * ofReal N₃ * ∫_Ω G` is the claim after step 5.

### 6.5 `lintegral_localPotential_rpow_lt_top_of_localMaximal` (`hn`, open, bounded, `hμ`, `1 ≤ p`, `λ ∈ Ioo 0 1`)

Split with `rcases hp.lt_or_eq with hp1 | rfl`.
- **`1 < p`.** `obtain ⟨C, hC⟩ := lintegral_localPotential_rpow_le hn hΩo hΩb hp1 hlam.1 hlam.2.le`, then
  `(hC μ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)`.
- **`p = 1`.** `simp only [ENNReal.rpow_one] at h ⊢`. Then `(section32_one hn hΩo hμ (lam := λ) hlam).2.1 h`
  gives `D < ∞`. Apply `(section32_one hn hΩo hμ (lam := λ/16) ⟨by positivity, by linarith [hlam.2]⟩).1.2` to it.

The hypothesis `hμ` is used only in the case `p = 1`.

---

## 7. Lean statements (verbatim copy of the scaffold file)

<!-- BEGIN LEAN -->
### `BrunaOrtegaCerda/Section32.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Basic
import BrunaOrtegaCerda.Foundations.Radial
import BrunaOrtegaCerda.Lemma32
import BrunaOrtegaCerda.Domain.Covering

/-!
# M06: §3.2 of the paper (the parts of Theorem 3.1 proved there)

Blueprint: `blueprint/M06_Section32.md`.  Paper: pp. 575–576 (TeX l. 226–309).

Notation: `n = finrank ℝ E ≥ 2`, `δ = bdist Ω`, `μ*_λ = localMaximal Ω λ μ`,
`T_λ μ = localPotential Ω λ μ`, `ω = |B(0, 1)|`.

* **(b) ⇒ (c)**: `μ*_λ ≤ T_λ μ` pointwise (`localMaximal_le_localPotential`), hence
  `lintegral_localMaximal_rpow_lt_top`.  Both functions are monotone in `λ`
  (`localMaximal_mono`, `localPotential_mono` and the integrated forms).
* **`p = 1`** (`section32_one`): for every `λ ∈ (0, 1)`, `T_λ μ ∈ L¹(Ω) ⟺ μ*_λ ∈ L¹(Ω) ⟺
  ∫ δ² dμ < ∞`.  By Tonelli on `{(x, y) : |x − y| < λδ(x)}` (`lintegral_lintegral_ball_swap`),
  `B(y, λ/(1+λ) δ(y)) ⊆ {x : |x − y| < λδ(x)} ⊆ B(y, λ/(1−λ) δ(y))`, and
  `∫_{B(y,R)} |x − y|^{2−n} dx = (σ_n/2) R²` (`lintegral_ball_edist_rpow_two_sub`, from M01).
  The measure only matters on `Ω`: the qualitative statements assume local finiteness on `Ω`
  (README §2.4) and pass to `μ|_Ω`, which is σ-finite (`sigmaFinite_restrict`).
* **(c) ⇒ (b) for `p > 1`** (`lintegral_localPotential_rpow_le`):
  `∫_Ω (T_{λ/16} μ)^p ≤ C ∫_Ω (μ*_λ)^p` for `0 < λ ≤ 1`, by Lemma 3.2 on the balls `B(x, σδ(x))`,
  `σ = λ/8`, of Besicovitch families, and the bounded overlap of `B(x, 3σδ(x))` (M05).  The radii
  of the paper are adjusted (`SOURCE_DIFFERENCES` E-21): Lemma 3.2 is applied with `ε = σδ(x₀)`, the
  potential has parameter `σ/2`, and `5σ ≤ λ(1 − 3σ)` makes `sup_{r ≤ 5ε}` at points of
  `B(x₀, 3ε)` smaller than `μ*_λ` there.

This file is a plain (non-`module`) file because it imports the plain file
`BrunaOrtegaCerda.Lemma32`.
-/

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal Topology

noncomputable section

namespace BrOC

open Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Restriction of `μ` to `Ω` -/

/-- If `μ` is finite on the compact subsets of the open set `Ω`, then `μ|_Ω` is σ-finite. -/
theorem sigmaFinite_restrict {Ω : Set E} {μ : Measure E} (hΩo : IsOpen Ω)
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) : SigmaFinite (μ.restrict Ω) := by
  sorry

omit [FiniteDimensional ℝ E] in
/-- `T_λ μ = T_λ (μ|_Ω)` for `λ ≤ 1` (`B(x, λδ(x)) ⊆ Ω`). -/
theorem localPotential_restrict (Ω : Set E) {lam : ℝ} (hlam : lam ≤ 1) (μ : Measure E) (x : E) :
    localPotential Ω lam (μ.restrict Ω) x = localPotential Ω lam μ x := by
  sorry

omit [FiniteDimensional ℝ E] in
/-- `μ*_λ = (μ|_Ω)*_λ` for `λ ≤ 1` (`B(x, r) ⊆ Ω` for `r ≤ λδ(x)`). -/
theorem localMaximal_restrict (Ω : Set E) {lam : ℝ} (hlam : lam ≤ 1) (μ : Measure E) (x : E) :
    localMaximal Ω lam (μ.restrict Ω) x = localMaximal Ω lam μ x := by
  sorry

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `∫ δ² d(μ|_Ω) = ∫ δ² dμ` (`δ = 0` off `Ω`). -/
theorem lintegral_bdist_sq_restrict {Ω : Set E} (hΩ : MeasurableSet Ω) (μ : Measure E) :
    ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂(μ.restrict Ω) =
      ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ := by
  sorry

/-! ### Monotonicity in `λ` and the pointwise inequality `μ*_λ ≤ T_λ μ` -/

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `truncMaximal μ R x` is monotone in `R`. -/
theorem truncMaximal_mono (μ : Measure E) {R R' : ℝ} (h : R ≤ R') (x : E) :
    truncMaximal μ R x ≤ truncMaximal μ R' x := by
  sorry

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `μ*_λ(x)` is monotone in `λ` (since `δ(x) ≥ 0`). -/
theorem localMaximal_mono (Ω : Set E) (μ : Measure E) (x : E) {lam lam' : ℝ} (h : lam ≤ lam') :
    localMaximal Ω lam μ x ≤ localMaximal Ω lam' μ x := by
  sorry

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `T_λ μ(x)` is monotone in `λ` (since `δ(x) ≥ 0`). -/
theorem localPotential_mono (Ω : Set E) (μ : Measure E) (x : E) {lam lam' : ℝ} (h : lam ≤ lam') :
    localPotential Ω lam μ x ≤ localPotential Ω lam' μ x := by
  sorry

/-- Integrated monotonicity of `μ*_λ` in `λ`: `∫_Ω (μ*_λ)^p ≤ ∫_Ω (μ*_{λ'})^p` for `λ ≤ λ'`. -/
theorem lintegral_localMaximal_rpow_mono (Ω : Set E) (μ : Measure E) {p : ℝ} (hp : 0 ≤ p)
    {lam lam' : ℝ} (h : lam ≤ lam') :
    ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p ≤ ∫⁻ x in Ω, localMaximal Ω lam' μ x ^ p := by
  sorry

/-- Integrated monotonicity of `T_λ μ` in `λ`: `∫_Ω (T_λ μ)^p ≤ ∫_Ω (T_{λ'} μ)^p` for `λ ≤ λ'`. -/
theorem lintegral_localPotential_rpow_mono (Ω : Set E) (μ : Measure E) {p : ℝ} (hp : 0 ≤ p)
    {lam lam' : ℝ} (h : lam ≤ lam') :
    ∫⁻ x in Ω, localPotential Ω lam μ x ^ p ≤ ∫⁻ x in Ω, localPotential Ω lam' μ x ^ p := by
  sorry

omit [FiniteDimensional ℝ E] in
/-- **(b) ⇒ (c), pointwise** (p. 575: "`μ*_λ ≤ T_λ μ`"), for `n ≥ 2`. -/
theorem localMaximal_le_localPotential (hn : 2 ≤ finrank ℝ E) (Ω : Set E) (lam : ℝ)
    (μ : Measure E) (x : E) : localMaximal Ω lam μ x ≤ localPotential Ω lam μ x := by
  sorry

/-- Integrated form of `μ*_λ ≤ T_λ μ`. -/
theorem lintegral_localMaximal_rpow_le_localPotential (hn : 2 ≤ finrank ℝ E) (Ω : Set E)
    (lam : ℝ) (μ : Measure E) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p ≤ ∫⁻ x in Ω, localPotential Ω lam μ x ^ p := by
  sorry

/-- **(b) ⇒ (c)** of Theorem 3.1, with the same `λ` (p. 575). -/
theorem lintegral_localMaximal_rpow_lt_top (hn : 2 ≤ finrank ℝ E) {Ω : Set E} {lam : ℝ}
    {μ : Measure E} {p : ℝ} (hp : 0 ≤ p) (h : ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞) :
    ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞ := by
  sorry

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The term `r = λδ(x)` of the supremum defining `μ*_λ(x)` (p. 575: "obviously
`μ*_λ(x) ≳ μ(B(x, λδ(x))) δ(x)^{2−n}`").  No hypothesis: if `λδ(x) ≤ 0` the ball is empty. -/
theorem measure_ball_mul_le_localMaximal (Ω : Set E) (lam : ℝ) (μ : Measure E) (x : E) :
    μ (ball x (lam * bdist Ω x)) * ENNReal.ofReal (lam * bdist Ω x) ^ (2 - (finrank ℝ E : ℝ)) ≤
      localMaximal Ω lam μ x := by
  sorry

/-! ### The Newtonian kernel on balls -/

/-- `∫_{B(y,R)} |x − y|^{2−n} dx = (σ_n / 2) R²` for `n ≥ 2`, `R ≥ 0` (M01's
`lintegral_ball_edist_rpow` with `s = n − 2`; for `n = 2` the kernel is `1` and this is
`|B(y,R)|`). -/
theorem lintegral_ball_edist_rpow_two_sub (hn : 2 ≤ finrank ℝ E) (y : E) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ x in ball y R, edist x y ^ (2 - (finrank ℝ E : ℝ)) =
      ENNReal.ofReal (sphereArea E / 2 * R ^ 2) := by
  sorry

/-! ### Tonelli on the region `{(x, y) : |x − y| < λδ(x)}` -/

/-- The region `{(x, y) : |x − y| < λδ(x)}` is measurable (it is open). -/
theorem measurableSet_dist_lt_bdist (Ω : Set E) (lam : ℝ) :
    MeasurableSet {q : E × E | dist q.2 q.1 < lam * bdist Ω q.1} := by
  sorry

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The section `{x : |x − y| < λδ(x)}` lies in `Ω` (off `Ω`, `δ = 0`). -/
theorem setOf_dist_lt_subset (Ω : Set E) (lam : ℝ) (y : E) :
    {x | dist x y < lam * bdist Ω x} ⊆ Ω := by
  sorry

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `B(y, λ/(1+λ) · δ(y)) ⊆ {x : |x − y| < λδ(x)}` for `λ > 0` (p. 575: "`δ(x) ≃ δ(y)`"). -/
theorem ball_subset_setOf_dist_lt {lam : ℝ} (hlam : 0 < lam) (Ω : Set E) (y : E) :
    ball y (lam / (1 + lam) * bdist Ω y) ⊆ {x | dist x y < lam * bdist Ω x} := by
  sorry

/-- **Tonelli** for the region `{(x, y) : |x − y| < λδ(x)}` (p. 575, "an application of Fubini's
theorem"): `∫_Ω ∫_{B(x, λδ(x))} K(x, y) dμ(y) dx = ∫ ∫_{|x − y| < λδ(x)} K(x, y) dx dμ(y)`. -/
theorem lintegral_lintegral_ball_swap (Ω : Set E) (lam : ℝ) (μ : Measure E) [SFinite μ]
    {K : E → E → ℝ≥0∞} (hK : Measurable (Function.uncurry K)) :
    ∫⁻ x in Ω, ∫⁻ y in ball x (lam * bdist Ω x), K x y ∂μ =
      ∫⁻ y, (∫⁻ x in {x | dist x y < lam * bdist Ω x}, K x y) ∂μ := by
  sorry

/-! ### `p = 1`: (b) ⟺ (c) ⟺ (d) -/

/-- **`‖T_λ μ‖_{L¹(Ω)} ≲ ∫ δ² dμ`** for `λ < 1` (p. 575). -/
theorem lintegral_localPotential_le (hn : 2 ≤ finrank ℝ E) {lam : ℝ} (hlam : lam < 1) :
    ∃ C : ℝ, ∀ (Ω : Set E) (μ : Measure E) [SFinite μ],
      ∫⁻ x in Ω, localPotential Ω lam μ x ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ := by
  sorry

/-- **`∫ δ² dμ ≲ ‖T_λ μ‖_{L¹(Ω)}`** for `λ > 0` (p. 575). -/
theorem le_lintegral_localPotential (hn : 2 ≤ finrank ℝ E) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Set E) (μ : Measure E) [SFinite μ],
      ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ ≤
        ∫⁻ x in Ω, localPotential Ω lam μ x := by
  sorry

/-- **`∫ δ² dμ ≲ ‖μ*_λ‖_{L¹(Ω)}`** for `λ > 0` (p. 575: "`μ*_λ ∈ L¹(Ω)` implies again by Fubini's
theorem that (d) holds"). -/
theorem le_lintegral_localMaximal (hn : 2 ≤ finrank ℝ E) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Set E) (μ : Measure E) [SFinite μ],
      ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ ≤
        ∫⁻ x in Ω, localMaximal Ω lam μ x := by
  sorry

/-- **Theorem 3.1 for `p = 1`, the part proved in §3.2** (p. 575): for every `λ ∈ (0, 1)`,
`T_λ μ ∈ L¹(Ω) ⟺ ∫ δ² dμ < ∞` and `μ*_λ ∈ L¹(Ω) ⟺ ∫ δ² dμ < ∞` (`μ` finite on compact subsets of
the open set `Ω`). -/
theorem section32_one (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩo : IsOpen Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ x in Ω, localPotential Ω lam μ x < ∞ ↔ ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞) ∧
      (∫⁻ x in Ω, localMaximal Ω lam μ x < ∞ ↔
        ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞) := by
  sorry

/-! ### `p > 1`: (c) ⇒ (b) via Lemma 3.2 and Besicovitch -/

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- On `B(x₀, σδ(x₀))`, the potential `T_τ μ` (with `τ(1 + σ) ≤ σ`) is bounded by the inner
integral of Lemma 3.2 with `ε = σδ(x₀)`: `B(x, τδ(x)) ⊆ B̄(x, σδ(x₀))` as `δ(x) ≤ (1 + σ)δ(x₀)`. -/
theorem localPotential_le_lintegral_closedBall (Ω : Set E) (μ : Measure E) {σ τ : ℝ}
    (hτ : 0 ≤ τ) (hτσ : τ * (1 + σ) ≤ σ) {x₀ x : E} (hx : x ∈ ball x₀ (σ * bdist Ω x₀)) :
    localPotential Ω τ μ x ≤
      ∫⁻ y in closedBall x (σ * bdist Ω x₀), edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ := by
  sorry

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- On `B(x₀, 3σδ(x₀))`, the right-hand side integrand of Lemma 3.2 with `ε = σδ(x₀)` is bounded
by `μ*_λ` as soon as `5σ ≤ λ(1 − 3σ)`: there `δ(x) ≥ (1 − 3σ)δ(x₀)`, so `5ε ≤ λδ(x)`. -/
theorem truncMaximal_le_localMaximal (Ω : Set E) (μ : Measure E) {σ lam : ℝ} (hlam : 0 ≤ lam)
    (h5 : 5 * σ ≤ lam * (1 - 3 * σ)) {x₀ x : E} (hx : x ∈ ball x₀ (3 * (σ * bdist Ω x₀))) :
    truncMaximal μ (5 * (σ * bdist Ω x₀)) x ≤ localMaximal Ω lam μ x := by
  sorry

/-- **Lemma 3.2 on the ball `B(x₀, σδ(x₀))`** (p. 576, "which by Lemma 3.2 is dominated by"),
with the radii corrected (E-21): for `0 ≤ τ`, `τ(1 + σ) ≤ σ`, `0 ≤ λ`, `5σ ≤ λ(1 − 3σ)`,
`∫_{B(x₀, σδ(x₀))} (T_τ μ)^p ≤ C_p ∫_{B(x₀, 3σδ(x₀))} (μ*_λ)^p`. -/
theorem lintegral_ball_localPotential_rpow_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, ∀ (Ω : Set E) (μ : Measure E) (σ τ lam : ℝ), 0 ≤ τ → τ * (1 + σ) ≤ σ → 0 ≤ lam →
      5 * σ ≤ lam * (1 - 3 * σ) → ∀ x₀ : E,
        ∫⁻ x in ball x₀ (σ * bdist Ω x₀), localPotential Ω τ μ x ^ p ≤
          ENNReal.ofReal C * ∫⁻ x in ball x₀ (3 * σ * bdist Ω x₀), localMaximal Ω lam μ x ^ p := by
  sorry

/-- **(c) ⇒ (b) for `1 < p`, quantitative** (p. 576): for `0 < λ ≤ 1`,
`∫_Ω (T_{λ/16} μ)^p ≤ C ∫_Ω (μ*_λ)^p`, with `C` depending on `Ω`, `p`, `λ` only. -/
theorem lintegral_localPotential_rpow_le (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {p : ℝ} (hp : 1 < p) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) :
    ∃ C : ℝ, ∀ μ : Measure E,
      ∫⁻ x in Ω, localPotential Ω (lam / 16) μ x ^ p ≤
        ENNReal.ofReal C * ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p := by
  sorry

/-- **(c) ⇒ (b)** of Theorem 3.1 for every `1 ≤ p` (p. 576 for `p > 1`, `section32_one` for
`p = 1`): if `μ*_λ ∈ L^p(Ω)` for some `λ ∈ (0, 1)`, then `T_{λ/16} μ ∈ L^p(Ω)` (`μ` finite on
compact subsets of `Ω`; only used for `p = 1`). -/
theorem lintegral_localPotential_rpow_lt_top_of_localMaximal (hn : 2 ≤ finrank ℝ E)
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (h : ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞) :
    ∫⁻ x in Ω, localPotential Ω (lam / 16) μ x ^ p < ∞ := by
  sorry

end BrOC
```
<!-- END LEAN -->

---

## 8. NOTEBOOK candidates

All items were checked against the render of the printed PDF (pages 5–7) and against the TeX.

### 8.1 G — the radii in the covering argument

This refines E-21 of `SOURCE_DIFFERENCES.md`. p. 576, TeX l. 288–297.

**Printed:** "writing `B_x` for `B(x, τδ(x))`, `B'_x` for `B(x, 3τδ(x))`,
`∫_Ω T^p_τ μ ≤ Σ_i Σ_{B_x ∈ B_i} ∫_{B_x} T^p_τ μ`, which by Lemma 3.2 is dominated by
`Σ_i Σ_{B_x ∈ B_i} ∫_{B'_x} μ*^p_{5τ}`."

**The gap.** Lemma 3.2 with centre `x` and `ε = τδ(x)` does not give this term by term:
- For `x' ∈ B_x`, `T_τ μ(x')` integrates over `|x' − y| < τδ(x')`, and `δ(x')` can be as large as
  `(1 + τ)δ(x)`. The inner integral of (1) is only over `|x' − y| ≤ τδ(x)`.
- For `x' ∈ B'_x`, the right side of (1) has `sup_{r ≤ 5τδ(x)}`. But `μ*_{5τ}(x')` is `sup_{r ≤ 5τδ(x')}`, and
  only `δ(x') ≥ (1 − 3τ)δ(x)` is known.

This is a gap in the derivation. No counterexample to the displayed inequality is claimed.

**Correction used.** A covering parameter `σ` and a potential parameter `τ`, with:
- `τ(1 + σ) ≤ σ`, which fixes the first point: `B(x', τδ(x')) ⊆ B̄(x', σδ(x))`;
- `5σ ≤ λ(1 − 3σ)`, which fixes the second point: `5σδ(x) ≤ λδ(x')` on `B(x, 3σδ(x))`.

For example `σ = λ/8`, `τ = λ/16`. The result is `∫_Ω (T_{λ/16}μ)^p ≤ C ∫_Ω (μ*_λ)^p`
(`lintegral_localPotential_rpow_le`). The paper's conclusion is unaffected: "`μ*_λ ∈ L^p` implies
`T_τ μ ∈ L^p` for `τ` small enough".

**Notation (T, same spot, rv2).** In `∫_Ω T^p_τ μ(x) dA(x) ≤ Σ_i Σ_{B_x ∈ B_i} ∫_{B_x} T^p_τ μ(x) dA(x)`
(TeX l. 288–291) `x` is both the centre of `B_x` and the integration variable; this is part of why the radii
mismatch is easy to miss. To be mentioned inside the E-21 entry, not as an entry of its own.

**Status.** rv2 recommends upgrading E-21 of `SOURCE_DIFFERENCES.md` from "Suspected" to "Certain (gap in the
derivation; conclusion true)".

### 8.2 G (minor) — "depending only on `n`" (one entry with M05 §7 item 3, rv2 F8)

p. 576, TeX l. 298–303. **Merged entry** (cited from M05 §7 item 3 and from here): the printed claim is correct;
the printed justification gives only a `τ`-dependent bound; fixed with the ball `B(y, 4τmδ(y))` and the count
`(4(1+3τ)/(1−3τ))ⁿ ≤ (44/5)ⁿ`. Details:

**Printed:** "the balls `B'_x` cover each point of `Ω` at most a finite number (depending only on `n`) of
times. Indeed, if `y ∈ B'_x` then `m⁻¹δ(y) ≤ δ(x) ≤ mδ(y)` …, whence the balls `B_x ∈ B_i`, such that
`y ∈ B'_x` have volume `≃ δ(y)ⁿ`, are disjoint and are all of them in the ball `B(y, (3τ + m)δ(y))`".

**Assessment.** The facts are correct: `m = (1 − 3τ)⁻¹`, and
`B_x ⊆ B(y, 4τδ(x)) ⊆ B(y, 4τmδ(y)) ⊆ B(y, (3τ + m)δ(y))` for `τ < 1/4`. But the count they give is
`≤ ((3τ + m)δ(y) / (τδ(y)/m))ⁿ = (m(3τ + m)/τ)ⁿ`. This is unbounded as `τ → 0`: the printed containing ball
is too large by a factor of about `1/(4τ)`.

**Fix.** With the ball `B(y, 4τmδ(y))` the count is `(4(1 + 3τ)/(1 − 3τ))ⁿ ≤ (44/5)ⁿ` for `τ < 1/8`, which
depends only on `n` (M05's `tsum_indicator_ball_le` with `κ = 3`).

**Status.** Harmless, since the final constant is `C(p, τ)` anyway. This refines M05 §7 item 3, which checked
the inclusions and found the claim correct. The claim is correct; the printed justification only gives a
`τ`-dependent bound.

### 8.3 G (clarification) — where `τ < 1/8` comes from

p. 576, TeX l. 284, together with the hypothesis of Lemma 3.2 "`μ` on `B(0, 8ε)`" (TeX l. 242).

**Explanation.** Applying Lemma 3.2 on `B_x` with `ε = τδ(x)` requires `μ` to be supported in `B(x, 8τδ(x))`.
That ball lies in `Ω` iff `8τ ≤ 1`. One replaces `μ` by `μ|_{B(x, 8τδ(x))}`:
- the left side of (1) does not change, since it only sees `B(x, 2ε)`;
- the right side decreases.

The paper does not say this.

**In the formalization.** Lemma 3.2 has no support hypothesis (M04, S-entry), so no restriction is needed.
`3σ < 1` is still needed for `B'_x ⊆ Ω` (bounded overlap).

### 8.4 S — `p = 1` with explicit constants

p. 575, TeX l. 227–236: "An application of Fubini's theorem shows that up to constants the integral in (d) is
the `L¹`-norm of `T_λ μ` …".

**Formalized as:**
- `(σ_n/2)(λ/(1+λ))² ∫δ² dμ ≤ ∫_Ω T_λ μ ≤ (σ_n/2)(λ/(1−λ))² ∫δ² dμ`;
- `(λ(1+2λ)/(1+λ))^{2−n} (λ/(1+λ))ⁿ ω ∫δ² dμ ≤ ∫_Ω μ*_λ`.

These follow from `B(y, λ/(1+λ)·δ(y)) ⊆ {x : |x − y| < λδ(x)} ⊆ B(y, λ/(1−λ)·δ(y))` and
`∫_{B(y,R)}|x−y|^{2−n}dx = (σ_n/2)R²`.

**Role of `λ < 1`.** Only the upper bound uses it (through the constant `λ/(1−λ)` of
`setOf_dist_lt_subset_ball`). (rv2 F1: the earlier justification "the region contains a cone of size `≃ 1`" was
wrong and must not go into NOTEBOOK.md. In the half-space model `δ(x) = x_n`, `y = (0, η)`, the region
`{|x − y| < δ(x)}` is the paraboloid `{|x'|² < 2ηx_n − η²}`, whose part with `x_n ≤ 1` has volume
`≍ η^{(n−1)/2} → 0`; and `∫_{R_y} |x − y|^{2−n} dx ≍ η^{(n−1)/2}` for `n ≤ 4`, `≍ η² log(1/η)` for `n = 5`,
`≍ η²` for `n ≥ 6`. So for `n = 2` the upper bound does fail at `λ = 1` (area `≍ η^{1/2} ≫ η²`), but for
`n ≥ 6` it holds at a flat piece; the claim is not used anywhere.)

**Route.** Tonelli on the region (`lintegral_lintegral_ball_swap`).

### 8.5 T (wording) — "Obviously `μ*_λ(x) ≳ μ(B(x, λδ(x))) δ(x)^{2−n}`"

p. 575, TeX l. 233–234. The exact form is
`μ*_λ(x) ≥ μ(B(x, λδ(x))) (λδ(x))^{2−n} ≥ μ(B(x, λδ(x))) δ(x)^{2−n}`, because `λ^{2−n} ≥ 1` for `λ < 1`,
`n ≥ 2`. So the constant is `1`. The parenthesis typo is E-23. No entry is needed beyond E-23.

### 8.6 D (formalization detail) — measurability, and mass outside `Ω`

- **Measurability.** The paper integrates `μ*_λ` and `T_λ μ` without comment.
  - `T_λ μ` appears only inside Tonelli and `lintegral_mono` arguments, which need no measurability.
  - The bounded-overlap step needs no measurability since rv2 F2 (M05 §5.4); `μ*_λ` is measurable anyway,
    being lower semicontinuous for every Borel measure (M00's `lowerSemicontinuous_localMaximal`,
    `measurable_localMaximal`).
- **Mass outside `Ω`.** `μ` may charge `Ωᶜ`, following README §2.4. For `λ ≤ 1` this is invisible to `T_λ μ`
  and `μ*_λ`, and always to `∫ δ² dμ`. The proofs pass to `μ|_Ω`, which is σ-finite when `μ` is finite on the
  compact subsets of the open set `Ω`.

### 8.7 Clarification, no entry — independence of `λ`

p. 574, TeX l. 223: "In particular, conditions (b), (c) do not depend on `λ`."
- **`p = 1`:** this follows from §3.2 alone, since each condition is equivalent to (d) for every `λ ∈ (0,1)`.
- **`p > 1`:** it follows only from the full cycle: (a) ⇒ (b) for all `λ` (§3.3) ⇒ (c) ⇒ (b) for small `τ`
  (§3.2) ⇒ (a) (§3.5).

The paper's "In particular" is correct, since it comes after the theorem. Assembled in M09.

---

## 9. Requests

1. **README §3 / root file.** `Section32.lean` is a **plain** file because it imports the plain
   `Lemma32.lean`. The task's "it may be a module" therefore does not apply. The plain root
   `BrunaOrtegaCerda.lean` can import it. Root owner: please add `import BrunaOrtegaCerda.Section32`.
2. **M13.** `BrOC.Disc.localMaximal_mono` (`Disc/Theorem42.lean`) is the case `Ω = disc` of
   `BrOC.localMaximal_mono`. There is no name clash, because the namespaces differ. M13 may derive its lemma
   from M06's, or keep it.
3. **M05.** Done (rv2 F2): `hF`/`hG` were dropped from `tsum_lintegral_ball_le` (now with `F` explicit) and
   `BesicovitchFamilies.lintegral_le_of_forall_ball`; the measurability-free proof is M05 §5.4. §6.4 step 6
   passes no measurability argument.
4. **M09 (how to use).**
   - `theorem3_1`:
     - (b)∃/∀ ⇒ (c)∃/∀: `lintegral_localMaximal_rpow_lt_top`.
     - (c)∃λ ⇒ (b)∃τ: `lintegral_localPotential_rpow_lt_top_of_localMaximal hn hΩ.isOpen hΩ.isBounded hμ`,
       with `τ = λ/16 ∈ Ioo 0 1`.
   - `theorem3_1_one`: (b) ⟺ (d) is `(section32_one hn hΩ.isOpen hμ hlam).1`, together with `ENNReal.rpow_one`.
   - §3.5 ("`0 < τ < λ`"): use the monotonicity lemmas.
   - For s-finite measures, `lintegral_lintegral_ball_swap` is available.
5. **README dependency graph.** Done (`M06 ◄─ M00 M01 M04 M05`). M06 imports `Basic.lean` (M00:
   `sigmaFinite_restrict`, `ennreal_rpow_le_rpow_of_nonpos`) and `Foundations/Radial.lean`
   (M01: `lintegral_ball_edist_rpow`, `sphereArea_pos`). The task's "keep your own minimal polar versions"
   was superseded once M01 was merged: only the wrapper `lintegral_ball_edist_rpow_two_sub` remains.
6. **`Defs.lean`.** No change requested.
