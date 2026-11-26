# M07 — §3.3: (a) ⇒ (b) of Theorem 3.1

**Paper pages.** §3.3, journal pp. 576–577 (PDF pp. 7–8), TeX l. 311–355.
The paper proves: if `u ∈ L^p(Ω)` is subharmonic with `Δu = μ`, then `T_λ μ ∈ L^p(Ω)` for every `λ < 1`.

**Lean file.** `BrunaOrtegaCerda/Section33.lean`. It is a `module`: `public import BrunaOrtegaCerda.MeanValue`,
`public import BrunaOrtegaCerda.Domain.Distance`, `@[expose] public noncomputable section`.

**Depends on.**
- M00 (`Defs.lean`): `bdist`, `localPotential`, `IsWeakLaplacian`. (`Basic.lean`): `closedBall_subset_of_lt_bdist`,
  `ennreal_rpow_le_rpow_of_nonpos` (the shared `ℝ≥0∞` antitonicity for exponents `≤ 0`, rv6 F1/F4).
- M01 (`Foundations/Mollifier.lean`): `mollify`, `mollifierMass`, `mollifierMass_pos`, `enorm_mollify_le`.
- M02 (`MeanValue.lean`): `exists_ae_lintegral_edist_rpow_le` (mean-value inequality, §3.3 form).
- M05 (`Domain/Distance.lean`): `bdist_nonneg`, `bdist_eq_zero_of_notMem`, `continuous_bdist`, `measurable_bdist`,
  `ball_subset_of_le_one`, `bdist_comparable`, `setOf_dist_lt_subset_ball`.
- Mathlib:
  - `ENNReal.lintegral_mul_norm_pow_le` (Hölder with exponents `a + b = 1`, covers `p = 1`; namespace `ENNReal`,
    not opened in `Section33.lean`);
  - `Measure.addHaar_ball_of_pos`, `measure_ball_lt_top`;
  - `lintegral_lintegral_swap`, `AEMeasurable.comp_snd`, `AEMeasurable.mul`, `Measurable.indicator`;
  - `lintegral_mono`, `lintegral_mono_ae`, `lintegral_add_right'`, `lintegral_const_mul'`, `lintegral_mul_const`,
    `lintegral_indicator_const`, `setLIntegral_indicator`, `setLIntegral_le_lintegral`, `lintegral_indicator`;
  - `ae_restrict_of_ae`, `Measure.restrict_mono`, `AEStronglyMeasurable.mono_measure`, `AEStronglyMeasurable.eNorm`,
    `AEMeasurable.pow_const`;
  - `ENNReal.rpow_add_le_mul_rpow_add_rpow` (`(a + b)^p ≤ 2^{p−1}(a^p + b^p)`, `1 ≤ p`), `ENNReal.rpow_le_rpow`,
    `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_mul`, `ENNReal.rpow_add`, `ENNReal.rpow_neg`,
    `ENNReal.rpow_natCast`, `ENNReal.inv_rpow`, `ENNReal.zero_rpow_of_pos`, `ENNReal.ofReal_rpow_of_pos`, `ENNReal.ofReal_mul`,
    `ENNReal.ofReal_pow`, `ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_add`, `ENNReal.ofReal_toReal`, `ENNReal.mul_lt_top`;
  - `Real.eNorm_eq_ofReal_abs`. Mathlib renamed `enorm_*` to `eNorm_*` on 2026-11-06 (the old names are deprecated
    aliases). The notation `‖·‖ₑ` is unchanged.
  - `lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top`, `MemLp.eLpNorm_lt_top`, `LocallyIntegrableOn.aestronglyMeasurable`;
  - `Real.sqrt_pos`, `Real.sqrt_lt'`, `Real.mul_self_sqrt`, `Module.nontrivial_of_finrank_pos`.

**Provides.**

| Lean name | content | used by |
|---|---|---|
| `section33` | (a) ⇒ (b) of Theorem 3.1, every `λ ∈ (0,1)` | M09 (`theorem3_1`) |
| `exists_lintegral_localPotential_rpow_le` | `∫_Ω (T_λμ)^p ≤ C ∫_Ω \|u\|^p`, `C = C(n, p, λ)` | M09, M14 if a norm bound is needed |
| `exists_ae_localPotential_le` | `c T_λμ(x) ≤ \|u*η_R(x)\| + \|u(x)\|` a.e., `R = √λ δ(x)` | — |
| `lintegral_rpow_le_measure_mul` | `(∫_S f)^p ≤ ν(S)^{p−1} ∫_S f^p` (moved to M00's `Basic.lean` in the quality pass) | anyone (generic) |
| `enorm_mollify_rpow_le` | `\|u*η_R(x)\|^p ≤ c_E^p \|B₁\|^{p−1} R^{−n} ∫_{B(x,R)} \|u\|^p` | — |
| `lintegral_indicator_bdist_rpow_le`, `lintegral_bdist_rpow_mul_lintegral_ball_le` | Tonelli with `δ(x) ≃ δ(y)` | M09 (same Fubini pattern in §3.5) |

Notation: `n = finrank ℝ E`, `δ = bdist Ω`, `c_E = (mollifierMass E)⁻¹` (the height of `η_1`), `V₁ = volume (ball (0:E) 1)`
(`0 < V₁ < ∞`), `τ = √λ`, `R(x) = τ δ(x)`.

---

## 0. Overview and differences from the paper

**The paper (p. 576–577).**
1. It writes the Green decomposition of `u` in `B(x, r)`, multiplies by `n r^{n−1}`, integrates in `r ∈ (0, R)` and
   divides by `Rⁿ`. This gives an explicit formula for `(1/|B(x,R)|) ∫_{B(x,R)} u − u(x)` as an integral of a positive
   kernel against `μ`.
2. The kernel is `≳ |x − y|^{2−n}` on `|x − y| ≤ τR` (`τ < 1`). Hence
   `(1/|B(x,R)|) ∫_{B(x,R)} u − u(x) ≥ c(τ) ∫_{|x−y|≤τR} |x − y|^{2−n} dμ(y)`.
3. It takes `R = √λ δ(x)` and `τ = √λ`, so `τR = λδ(x)`. Then `T_λμ(x) ≲ |avg_{B(x,R)} u| + |u(x)|`.
4. Hölder's inequality gives `|avg u|^p ≲ δ(x)^{−n} ∫_{B_x} |u|^p`.
5. `δ(x) ≃ δ(y)` for `y ∈ B_x`, and Fubini finishes.

**The formalization** follows the same five steps with two changes.
- **Step 1–2 (NOTEBOOK N7-1, D).** The ball averages and the Green functions of balls are replaced by the smooth
  radial average `u * η_R` (M01) and by M02's mean-value inequality `exists_ae_lintegral_edist_rpow_le`. That lemma
  holds for a.e. `x` (Lebesgue points of `u`), which is all an `L^p` statement needs. The paper's kernel claims are
  checked in M01 N1-4 and are not needed here.
- **No hypothesis on `Ω`.** The pinned statement had `hΩ : IsOpen Ω`. No step uses it:
  - M02's inequality is stated for an arbitrary set `Ω` (it uses `closedBall x R ⊆ Ω`);
  - points with `δ(x) = 0` have `T_λμ(x) = 0`, because `B(x, λ·0) = ∅`;
  - the Tonelli step only needs balls to be measurable.

  So `hΩ` is **dropped** (README §5 allows dropping hypotheses). `hn : 2 ≤ n` is kept: the proof uses it to get
  `Nontrivial E`, which M01/M02 need. (In dimension 0 the statement is trivially true as well, but we follow the
  paper's setting.)

All constants are explicit. The final constant is
`C = c^{−p} 2^{p−1} (c_E^p V₁^p ((1+τ)/(1−τ))ⁿ + 1)`, where `c = c(τ, n)` is M02's constant.

---

## 1. `lintegral_rpow_le_measure_mul` (power-mean inequality)

Statement: for any measure `ν`, any set `S`, `f` a.e.-measurable for `ν.restrict S`, `1 ≤ p`:
`(∫⁻ x in S, f x ∂ν) ^ p ≤ ν S ^ (p − 1) * ∫⁻ x in S, f x ^ p ∂ν`.

Proof. Write `ν_S = ν.restrict S`, so `ν_S univ = ν S` (`Measure.restrict_apply_univ`). Let `a = 1/p ∈ (0, 1]` and
`b = 1 − 1/p ∈ [0, 1)`, so `a + b = 1`.
1. Apply `ENNReal.lintegral_mul_norm_pow_le` with `f := f^p`, `g := 1` and exponents `a`, `b`.
   - Side conditions: `hf.pow_const p`, `aemeasurable_const`, `0 ≤ a`, `0 ≤ b`.
   - It gives `∫⁻ (f^p)^a · 1^b dν_S ≤ (∫⁻ f^p dν_S)^a (∫⁻ 1 dν_S)^b`.
2. Simplify:
   - `(f^p)^a = f^{p·(1/p)} = f`, by `← ENNReal.rpow_mul`, `mul_one_div_cancel`, `ENNReal.rpow_one`;
   - `1^b = 1`, by `ENNReal.one_rpow`;
   - `∫⁻ 1 dν_S = ν S`, by `lintegral_one` and `Measure.restrict_apply_univ`.

   So `∫⁻_S f ≤ (∫⁻_S f^p)^{1/p} · (ν S)^{1−1/p}`.
3. Raise to the power `p ≥ 0` (`ENNReal.rpow_le_rpow`). Then `ENNReal.mul_rpow_of_nonneg` (`p ≥ 0`) and
   `← ENNReal.rpow_mul` give `(1/p)·p = 1` and `(1 − 1/p)·p = p − 1` (`field_simp`).
4. Commute the product (`mul_comm`).

No case distinction is needed. For `p = 1` the exponent `b` is `0`, and `ENNReal.lintegral_mul_norm_pow_le` handles
`q = 0`.
The values `ν S = 0` and `ν S = ∞` are allowed.

## 2. `enorm_mollify_rpow_le`

Statement (`R > 0`, `u` a.e.-strongly measurable on `B(x,R)`, `1 ≤ p`):
`‖u * η_R(x)‖ₑ^p ≤ ofReal(c_E)^p · V₁^{p−1} · (ofReal(R)^{−n} · ∫⁻_{B(x,R)} ‖u‖ₑ^p)`.

Proof.
1. `enorm_mollify_le hR u x` (M01): `‖u * η_R(x)‖ₑ ≤ ofReal(c_E (R^n)⁻¹) · I`, where `I = ∫⁻_{B(x,R)} ‖u‖ₑ`.
2. Raise to `p` (`ENNReal.rpow_le_rpow`, `p ≥ 0`) and split the product (`ENNReal.mul_rpow_of_nonneg`).
3. `I^p ≤ vol(B(x,R))^{p−1} ∫⁻_{B(x,R)} ‖u‖ₑ^p`, by §1 with `ν = volume`, `S = ball x R` and
   `f = ‖u ·‖ₑ` (`hu.eNorm.aemeasurable`, or `hu.aemeasurable.eNorm`).
4. `vol(B(x,R)) = ofReal(Rⁿ) · V₁` (`Measure.addHaar_ball_of_pos volume x hR`).
5. Algebra in `ℝ≥0∞`, with `ρ := ofReal R ∈ (0, ∞)`:
   - `ofReal(c_E (Rⁿ)⁻¹) = ofReal(c_E) · ρ^{−n}`, by `ENNReal.ofReal_mul` (`c_E ≥ 0`), `ENNReal.ofReal_inv_of_pos`,
     `ENNReal.ofReal_pow`, `ENNReal.rpow_natCast`, `ENNReal.rpow_neg`;
   - `(ρ^{−n})^p · (ρⁿ)^{p−1} = ρ^{−np + n(p−1)} = ρ^{−n}`, by `← ENNReal.rpow_mul` and `← ENNReal.rpow_add` (`ρ ≠ 0`,
     `ρ ≠ ⊤`);
   - `(ofReal(Rⁿ) V₁)^{p−1} = (ρⁿ)^{p−1} V₁^{p−1}` (`ENNReal.mul_rpow_of_nonneg`, `p − 1 ≥ 0`).
6. Reassociate (`ring_nf` or `mul_comm`/`mul_assoc`).

## 3. `lintegral_indicator_bdist_rpow_le` (the Tonelli kernel)

Statement (any `Ω`, `0 < τ < 1`, any `y`; no `Nontrivial` needed): with `S_y = {x | dist x y < τδ(x)}` and
`f(x) = ofReal(τδ(x))^{−n}`, `∫⁻ x, S_y.indicator f x ≤ V₁ · ofReal(((1+τ)/(1−τ))ⁿ)`.

Proof. Two facts about `x ∈ S_y`, both from `bdist_comparable (le_of_lt hx)`:
- (i) `(1 − τ) δ(x) ≤ δ(y)`;
- (ii) `δ(y) ≤ (1 + τ) δ(x)`.

Also `δ(x) > 0`, since `0 ≤ dist x y < τ δ(x)`.

*Case `δ(y) = 0`.* By (i), `δ(x) ≤ 0` for `x ∈ S_y` (since `1 − τ > 0`), contradicting `δ(x) > 0`. So `S_y = ∅`, the
indicator is `0` (`Set.indicator_empty`) and the integral is `0`.

*Case `δ(y) > 0`.* Put `a := τδ(y)/(1+τ) > 0` and `ρ := τ/(1 − τ) · δ(y) > 0`.
1. For `x ∈ S_y`, (ii) gives `τ δ(x) ≥ a`. Hence `f(x) ≤ ofReal(a)^{−n}` by `ennreal_rpow_le_rpow_of_nonpos` (M00;
   `ENNReal.rpow_le_rpow_of_nonpos` does not exist, rv6 F1)
   (`0 < ofReal a ≤ ofReal(τδ(x))`, exponent `−n ≤ 0`).
2. `S_y ⊆ ball y ρ`, by `setOf_dist_lt_subset_ball hτ1 y` (M05).
3. Therefore `S_y.indicator f ≤ (ball y ρ).indicator (fun _ ↦ ofReal(a)^{−n})` pointwise. Check it by cases `x ∈ S_y`,
   using `Set.indicator_of_mem`, `Set.indicator_of_notMem` and `zero_le`. Then use `lintegral_mono`; no measurability
   of `f` is needed.
4. `∫⁻ (ball y ρ).indicator (const) = ofReal(a)^{−n} · vol(ball y ρ)` (`lintegral_indicator_const measurableSet_ball`),
   and `vol(ball y ρ) = ofReal(ρⁿ) V₁` (`Measure.addHaar_ball_of_pos`).
5. `ofReal(a)^{−n} · ofReal(ρⁿ) = ofReal((ρ/a)ⁿ)`, by `ENNReal.rpow_neg`, `ENNReal.rpow_natCast`, `← ENNReal.ofReal_pow`,
   `← ENNReal.ofReal_inv_of_pos`, `← ENNReal.ofReal_mul`. Finally `ρ/a = (1+τ)/(1−τ)` (`field_simp`; `δ(y) ≠ 0`,
   `τ ≠ 0`, `1 − τ ≠ 0`, `1 + τ ≠ 0`).

## 4. `lintegral_bdist_rpow_mul_lintegral_ball_le` (the Tonelli step)

Statement (any `Ω`, `0 < τ < 1`, `g` a.e.-measurable on `Ω`):
`∫⁻ x in Ω, ofReal(τδ(x))^{−n} · ∫⁻ y in ball x (τδ(x)), g y ≤ K_τ · ∫⁻ y in Ω, g y`,
where `K_τ := V₁ · ofReal(((1+τ)/(1−τ))ⁿ)`.

Let `D := {q : E × E | dist q.2 q.1 < τ · δ(q.1)}` and `k(x, y) := D.indicator (fun q ↦ ofReal(τδ(q.1))^{−n}) (x, y)`.
- `D` is open: `isOpen_lt` with `continuous_dist.comp (continuous_snd.prodMk continuous_fst)` and
  `continuous_const.mul ((continuous_bdist Ω).comp continuous_fst)`.
- The function `q ↦ ofReal(τδ(q.1))^{−n}` is measurable: `ENNReal.measurable_ofReal.comp`, `measurable_bdist`,
  `.pow_const`.
- Hence `k` is measurable (`Measurable.indicator`, `IsOpen.measurableSet`), and so is `k(·, y)` for each `y`
  (`measurable_prodMk_right`, i.e. `hk.comp (measurable_id.prodMk measurable_const)`).

**Step 1 (pointwise bound, every `x ∈ E`).**
`ofReal(τδ(x))^{−n} · ∫⁻_{B(x,τδ(x))} g ≤ ∫⁻ y in Ω, k(x,y) g(y)`.
- If `δ(x) = 0`: `ball x (τ·0) = ∅` (`Metric.ball_eq_empty`). The integral over `∅` is `0`
  (`Measure.restrict_empty`, `lintegral_zero_measure`), so the left side is `… · 0 = 0` (`mul_zero`).
- If `δ(x) > 0`: `ball x (τδ(x)) ⊆ Ω` (`ball_subset_of_le_one hτ1.le x`). Then
  `∫⁻_{ball} g = ∫⁻ y in Ω, (ball x (τδ x)).indicator g y`, by `setLIntegral_indicator measurableSet_ball` and
  `inter_eq_left.2`. The constant is finite (`ENNReal.rpow_ne_top_of_ne_zero`, since `ofReal(τδ x) ≠ 0` and `≠ ⊤`), so
  `lintegral_const_mul'` moves it inside.
  Pointwise `c · (ball x r).indicator g y = k(x, y) g(y)`. Prove it by cases `y ∈ ball x r`, using `mem_ball`
  (`dist y x < r`) and `Set.indicator_of_mem` / `indicator_of_notMem`.

This holds for all `x`, so `lintegral_mono` applies to `volume.restrict Ω`. No measurability of `Ω` and none of the
left integrand is needed.

**Step 2 (Tonelli).** `lintegral_lintegral_swap` with `μ = ν = volume.restrict Ω`:
- s-finiteness is an instance;
- `AEMeasurable (uncurry fun x y ↦ k(x,y) * g y)` comes from `hk.aemeasurable.mul (hg.comp_snd)`
  (`AEMeasurable.comp_snd`, Mathlib `Measure/Prod.lean` l. 1003).

So the bound becomes `∫⁻ y in Ω, ∫⁻ x in Ω, k(x,y) g(y)`.

**Step 3 (inner integral).**
- `∫⁻ x in Ω, k(x,y) g(y) = (∫⁻ x in Ω, k(x,y)) · g(y)` (`lintegral_mul_const` with the measurability of `k(·,y)`).
- `∫⁻ x in Ω, k(x,y) ≤ ∫⁻ x, k(x,y)` (`setLIntegral_le_lintegral`).
- `k(x,y) = {x | dist x y < τδ x}.indicator f x`, since `dist y x = dist x y` (`dist_comm`).
- §3 bounds this by `K_τ`.

**Step 4.** `∫⁻ y in Ω, K_τ · g(y) = K_τ · ∫⁻ y in Ω, g` (`lintegral_const_mul'`, `K_τ ≠ ⊤`: `measure_ball_lt_top`
and `ENNReal.ofReal_ne_top`).

## 5. `exists_ae_localPotential_le`

Statement: for `λ ∈ (0,1)` there is `c > 0` such that, for every `Ω`, `u`, `μ` with `IsWeakLaplacian Ω u μ` and `μ`
finite on the compact subsets of `Ω`: for a.e. `x`, if `δ(x) > 0` then
`ofReal c · T_λμ(x) ≤ ‖u * η_{√λ δ(x)}(x)‖ₑ + ‖u(x)‖ₑ`.

Proof.
- Let `τ := √λ`. Then `0 < τ` (`Real.sqrt_pos.2 hlam.1`) and `τ < 1` (`(Real.sqrt_lt' one_pos).2`, with
  `λ < 1 = 1²`).
- Take `c, hc` from `exists_ae_lintegral_edist_rpow_le hτ0 hτ1` (M02).
- Given `Ω u μ h hμ`, `filter_upwards [hc.2 Ω u μ h hμ] with x hx hδ`. Put `R := τ δ(x) > 0`.
  1. `R < δ(x)` (`mul_lt_of_lt_one_left hδ hτ1`), so `closedBall x R ⊆ Ω` (`closedBall_subset_of_lt_bdist`, M00).
  2. `hx R hR hball` gives `ofReal c · ∫⁻_{ball x (τR)} edist x y^{2−n} dμ ≤ ofReal(u * η_R(x) − u(x))`.
  3. `τR = √λ · (√λ · δ(x)) = λ δ(x)` (`← mul_assoc`, `Real.mul_self_sqrt hlam.1.le`). So the left side is
     `ofReal c · localPotential Ω λ μ x` (unfold `localPotential`; rewrite the radius).
  4. `ofReal(a − b) ≤ ofReal(|a| + |b|) = ofReal|a| + ofReal|b| = ‖a‖ₑ + ‖b‖ₑ`:
     - `ENNReal.ofReal_le_ofReal` with `a − b ≤ |a| + |b|` (`le_abs_self`, `neg_abs_le`; `linarith`);
     - `ENNReal.ofReal_add (abs_nonneg a) (abs_nonneg b)`;
     - `Real.eNorm_eq_ofReal_abs`.

## 6. `exists_lintegral_localPotential_rpow_le` ((a) ⇒ (b), quantitative)

Statement (`[Nontrivial E]`, `1 ≤ p`, `λ ∈ (0,1)`): `∃ C : ℝ, ∀ Ω u μ, IsWeakLaplacian Ω u μ → hμ →
∫⁻ x in Ω, T_λμ(x)^p ≤ ofReal C · ∫⁻ x in Ω, ‖u x‖ₑ^p`. (rv6 F6: the former hypothesis
`AEStronglyMeasurable u (volume.restrict Ω)` is dropped; it follows from `h.1 : LocallyIntegrableOn u Ω`.)

**Constants.**
- `τ = √λ`.
- `c > 0` from §5.
- `K₁ := ofReal(c_E)^p · V₁^{p−1}` (§2).
- `K_τ := V₁ · ofReal(((1+τ)/(1−τ))ⁿ)` (§4).
- `K := ofReal(c)^{−p} · 2^{p−1} · (K₁ · K_τ + 1) ∈ ℝ≥0∞`. Each factor is `≠ ⊤`: `ofReal(c)^{−p}` by
  `ENNReal.rpow_ne_top_of_ne_zero` (`ofReal c ≠ 0`), `V₁ < ⊤`, `2^{p−1} < ⊤` (`ENNReal.rpow_lt_top_of_nonneg`).
- `C := K.toReal`, so `ofReal C = K` (`ENNReal.ofReal_toReal`).

**Proof.** Fix `Ω u μ h hμ`. First `hu : AEStronglyMeasurable u (volume.restrict Ω) := h.1.aestronglyMeasurable`
(`LocallyIntegrableOn.aestronglyMeasurable`, which needs only `SecondCountableTopology E`, true for the
finite-dimensional `E`; no hypothesis on `Ω`). Put `g(y) := ‖u y‖ₑ^p`. Then `g` is a.e.-measurable on `Ω`
(`hu.eNorm.aemeasurable.pow_const p`, or `(hu.aemeasurable.eNorm).pow_const p`). Let
`F(x) := ofReal(τδ(x))^{−n} · ∫⁻_{B(x,τδ(x))} g`.

(i) *Pointwise, a.e. on `Ω`:* `T_λμ(x)^p ≤ ofReal(c)^{−p} 2^{p−1} (K₁ F(x) + g(x))`. Get it from §5 by
`ae_restrict_of_ae`, then `filter_upwards`. Fix such an `x`.
- If `δ(x) = 0`: `localPotential Ω λ μ x = 0` (the ball `ball x (λ·0)` is empty), and `0^p = 0`
  (`ENNReal.zero_rpow_of_pos`, `p > 0`). The right side is `≥ 0`.
- If `δ(x) > 0`: put `R = τδ(x) > 0` and `m = u * η_R(x)`.
  1. §5: `ofReal c · T ≤ ‖m‖ₑ + ‖u x‖ₑ`, hence `T ≤ (ofReal c)⁻¹ (‖m‖ₑ + ‖u x‖ₑ)`
     (`ENNReal.mul_le_iff_le_inv`, with `ofReal c ≠ 0, ⊤`).
  2. Raise to `p`: `T^p ≤ ((ofReal c)⁻¹)^p (‖m‖ₑ + ‖u x‖ₑ)^p` (`ENNReal.rpow_le_rpow`, `ENNReal.mul_rpow_of_nonneg`), and
     `((ofReal c)⁻¹)^p = ofReal(c)^{−p}` (`ENNReal.inv_rpow`, `ENNReal.rpow_neg`).
  3. `(‖m‖ₑ + ‖u x‖ₑ)^p ≤ 2^{p−1}(‖m‖ₑ^p + ‖u x‖ₑ^p)` (`ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp`).
  4. `‖m‖ₑ^p ≤ K₁ F(x)`: §2 with `hR`. The measurability hypothesis is
     `hu.mono_measure (Measure.restrict_mono (ball_subset_of_le_one hτ1.le x) le_rfl)`, i.e.
     `B(x, R) ⊆ Ω` (M05).
  5. Combine with `gcongr`.

(ii) *Integrate* (`lintegral_mono_ae`):
`∫⁻_Ω T^p ≤ ∫⁻_Ω ofReal(c)^{−p}2^{p−1}(K₁ F + g) = ofReal(c)^{−p}2^{p−1}(K₁ ∫⁻_Ω F + ∫⁻_Ω g)`.
- Use `lintegral_const_mul'` twice (finite constants).
- Use `lintegral_add_right' _ hg`. **Only `g` needs to be a.e.-measurable**: the measurability of
  `x ↦ u * η_{R(x)}(x)` is never needed.

(iii) `∫⁻_Ω F ≤ K_τ ∫⁻_Ω g` (§4 with `g`).

(iv) So `∫⁻_Ω T^p ≤ ofReal(c)^{−p}2^{p−1}(K₁K_τ + 1)∫⁻_Ω g = K ∫⁻_Ω g` (`add_mul`, `mul_assoc`, `one_mul`; `gcongr`).

## 7. `section33`

Statement: the pinned one, without `hΩ` (see §0).

Proof.
1. `haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega)`.
2. Obtain `C` from §6 (`hp`, `hlam`). Apply it to `Ω u μ hΔ hμ` (no measurability argument since rv6 F6).
3. `∫⁻_Ω ‖u‖ₑ^p < ⊤`:
   - `(ENNReal.ofReal p).toReal = p` (`ENNReal.toReal_ofReal`, `p ≥ 0`);
   - `lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top` with `ofReal p ≠ 0` (`ENNReal.ofReal_pos.2`, `p > 0`),
     `ofReal p ≠ ⊤` and `hu.eLpNorm_lt_top`.
4. `ENNReal.mul_lt_top ENNReal.ofReal_lt_top h3`, then `lt_of_le_of_lt`.

---

## 8. Lean statements (verbatim from the scaffold)

<!-- LEAN-STATEMENTS:BEGIN (generated from the scaffold; do not edit by hand) -->

### `BrunaOrtegaCerda/Section33.lean`

```lean
module

public import BrunaOrtegaCerda.MeanValue
public import BrunaOrtegaCerda.Domain.Distance

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC

/-- **Power-mean inequality** (Hölder with the constant function): for `p ≥ 1`,
`(∫_S f dν)^p ≤ ν(S)^{p−1} ∫_S f^p dν`. -/
theorem lintegral_rpow_le_measure_mul {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (S : Set α) {f : α → ℝ≥0∞} (hf : AEMeasurable f (ν.restrict S)) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x in S, f x ∂ν) ^ p ≤ ν S ^ (p - 1) * ∫⁻ x in S, f x ^ p ∂ν :=
  sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The mollifier bound in `L^p` form: for `R > 0` and `p ≥ 1`,
`|u * η_R(x)|^p ≤ c_E^p |B₁|^{p−1} R^{−n} ∫_{B(x,R)} |u|^p`, `c_E = (mollifierMass E)⁻¹`. -/
theorem enorm_mollify_rpow_le {R : ℝ} (hR : 0 < R) {u : E → ℝ} {x : E}
    (hu : AEStronglyMeasurable u (volume.restrict (ball x R))) {p : ℝ} (hp : 1 ≤ p) :
    ‖mollify R u x‖ₑ ^ p ≤
      ENNReal.ofReal (mollifierMass E)⁻¹ ^ p * volume (ball (0 : E) 1) ^ (p - 1) *
        (ENNReal.ofReal R ^ (-(finrank ℝ E : ℝ)) * ∫⁻ y in ball x R, ‖u y‖ₑ ^ p) :=
  sorry

/-- **The Tonelli kernel.** For `0 < τ < 1` and every `y`:
`∫ 1[|x − y| < τδ(x)] (τδ(x))^{−n} dx ≤ |B₁| ((1 + τ)/(1 − τ))^n`
(on the set, `δ(x) ≥ δ(y)/(1 + τ)` and `x ∈ B(y, τδ(y)/(1 − τ))`). -/
theorem lintegral_indicator_bdist_rpow_le (Ω : Set E) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (y : E) :
    ∫⁻ x, {x | dist x y < τ * bdist Ω x}.indicator
        (fun x ↦ ENNReal.ofReal (τ * bdist Ω x) ^ (-(finrank ℝ E : ℝ))) x ≤
      volume (ball (0 : E) 1) * ENNReal.ofReal (((1 + τ) / (1 - τ)) ^ finrank ℝ E) :=
  sorry

/-- **The Tonelli step**: for `0 < τ < 1` and `g ≥ 0` a.e.-measurable on `Ω`,
`∫_Ω (τδ(x))^{−n} ∫_{B(x,τδ(x))} g(y) dy dx ≤ |B₁| ((1 + τ)/(1 − τ))^n ∫_Ω g`.
(For `δ(x) = 0` the integrand is `∞ · 0 = 0`.) -/
theorem lintegral_bdist_rpow_mul_lintegral_ball_le {Ω : Set E} {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) {g : E → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict Ω)) :
    ∫⁻ x in Ω, ENNReal.ofReal (τ * bdist Ω x) ^ (-(finrank ℝ E : ℝ)) *
        ∫⁻ y in ball x (τ * bdist Ω x), g y ≤
      volume (ball (0 : E) 1) * ENNReal.ofReal (((1 + τ) / (1 - τ)) ^ finrank ℝ E) *
        ∫⁻ y in Ω, g y :=
  sorry

/-- **Pointwise bound** (M02's mean-value inequality with `τ = √λ`, `R = √λ δ(x)`, so that
`τR = λδ(x)`): there is `c > 0` such that whenever `Δu = μ` weakly on `Ω`, for a.e. `x` with
`δ(x) > 0`, `c T_λ μ(x) ≤ |u * η_R(x)| + |u(x)|`. -/
theorem exists_ae_localPotential_le [Nontrivial E] {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Set E) (u : E → ℝ) (μ : Measure E), IsWeakLaplacian Ω u μ →
      (∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) →
      ∀ᵐ x, 0 < bdist Ω x →
        ENNReal.ofReal c * localPotential Ω lam μ x ≤
          ‖mollify (√lam * bdist Ω x) u x‖ₑ + ‖u x‖ₑ :=
  sorry

/-- **(a) ⇒ (b), quantitative**: for `1 ≤ p` and `0 < λ < 1` there is `C` (depending on `n`,
`p`, `λ`) with `∫_Ω (T_λ μ)^p ≤ C ∫_Ω |u|^p` whenever `Δu = μ` weakly on `Ω` and `μ` is finite on
the compact subsets of `Ω` (`u` is a.e.-strongly measurable on `Ω`, being locally integrable). -/
theorem exists_lintegral_localPotential_rpow_le [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ (Ω : Set E) (u : E → ℝ) (μ : Measure E), IsWeakLaplacian Ω u μ →
      (∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) →
      ∫⁻ x in Ω, localPotential Ω lam μ x ^ p ≤ ENNReal.ofReal C * ∫⁻ x in Ω, ‖u x‖ₑ ^ p :=
  sorry

/-- **§3.3: (a) ⇒ (b) of Theorem 3.1.**  If `Δu = μ` weakly on `Ω` with `u ∈ L^p(Ω)`,
`1 ≤ p`, then `T_λ μ ∈ L^p(Ω)` for every `0 < λ < 1`.  (No regularity of `Ω` is needed; the
hypothesis `IsOpen Ω` of the planned statement is dropped, see `blueprint/M07_Section33.md`.) -/
theorem section33 (hn : 2 ≤ finrank ℝ E) {Ω : Set E} {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict Ω)) (hΔ : IsWeakLaplacian Ω u μ)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞ :=
  sorry

end BrOC
```

<!-- LEAN-STATEMENTS:END -->

---

## 9. NOTEBOOK candidates

**N7-1 (D, route; p. 576–577, TeX l. 311–345).** The averaged Green formula (sphere means of the subharmonic
representative, Green functions `G_r` of balls, the two explicit kernels) is replaced by M02's a.e. mean-value inequality
`c ∫_{B(x,τR)} |x − y|^{2−n} dμ(y) ≤ u * η_R(x) − u(x)`, with a smooth radial mollifier `η_R` in place of the ball
average. The constant `c(τ)` is M02's (`exists_le_meanValueKernel_rpow`). The inequality holds for a.e. `x`
(Lebesgue points of `u`), which suffices for an `L^p` conclusion. Same as M02 N2-1/N2-2; the paper's formulas and its
claim that the kernels are positive and decreasing are checked in M01 N1-4 (correct).

**N7-2 (E-22 of `fixed/SOURCE_DIFFERENCES.md`, T; p. 577, TeX l. 349–353).** The Hölder display
`∫_Ω |δ(x)^{−n} ∫_{B_x} u|^p ≤ ∫_Ω δ(x)^{−n} ∫_{B_x} |u|^p` is missing a constant. With `B_x = B(x, τδ(x))`,
`|B_x| = V₁ τⁿ δ(x)ⁿ`, Jensen gives `|δ^{−n}∫_{B_x} u|^p ≤ (V₁τⁿ)^{p−1} δ^{−n} ∫_{B_x}|u|^p`. The factor
`(V₁τⁿ)^{p−1}` can exceed `1` (e.g. `n = 2`, `V₁ = π`, `τ` close to `1`, `p` large). Harmless. Formalized
with the constant (`enorm_mollify_rpow_le`, which also carries the height `c_E` of the mollifier).

**N7-3 (G, constants made explicit; p. 577, TeX l. 354–355).** "If `y ∈ B_x`, then `δ(x) ≃ δ(y)` and Fubini theorem
finishes the proof." With `B_x = B(x, τδ(x))`, `τ = √λ`:
- `y ∈ B_x` implies `δ(y)/(1+τ) ≤ δ(x) ≤ δ(y)/(1−τ)` (`bdist_comparable`);
- `{x : y ∈ B_x} ⊆ B(y, τδ(y)/(1−τ))` (`setOf_dist_lt_subset_ball`).

So `∫_{x : y ∈ B_x} (τδ(x))^{−n} dx ≤ V₁((1+τ)/(1−τ))ⁿ`, which is the constant of the Fubini step
(`lintegral_indicator_bdist_rpow_le`). Not an error; recorded for the constants.

**N7-4 (S/D, hypotheses; README §5).** The argument of §3.3 uses no property of `Ω`: neither smoothness, nor
boundedness, nor openness. Points with `δ(x) = 0` have `T_λμ(x) = 0`. The formalized `section33` drops the pinned
hypothesis `hΩ : IsOpen Ω`. (`hn` is kept for `Nontrivial E`.)

## 10. Requests

- **Root file / README owner.** Done: `BrunaOrtegaCerda.lean` imports `BrunaOrtegaCerda.Section33`.
- **M09.** `section33` no longer takes `hΩ`; call it as `section33 hn hμ hp hu hΔ hlam`.
  `exists_lintegral_localPotential_rpow_le` gives the norm bound if needed; since rv6 F6 it is applied as
  `hC Ω u μ hΔ hμ` (no measurability argument). The Tonelli lemmas of §3–§4 can be reused
  for the Fubini steps of §3.5 (p. 580), which have the same shape with `B(y, εδ(y))`.
- None to M00, M02, M05: everything used is in their scaffolds.
