# M04 — Theorem 2.1 and Lemma 3.2

**Lean files** (namespace `BrOC`; both import `BrunaOrtegaCerda.Harmonic.Tent`, hence all of M03):
- `BrunaOrtegaCerda/Theorem21.lean`: Theorem 2.1 (`theorem2_1`) and its quantitative form (§§1–2).
- `BrunaOrtegaCerda/Lemma32.lean`: Lemma 3.2 (`lemma3_2`) (§§3–4).

**Paper.** pp. 573–575 (PDF pages 4–6; TeX l. 115–282): the notation `T_α μ`, `μ*_α`, Theorem 2.1 and its
proof (p. 573 bottom – p. 574 top), §3.2 up to Lemma 3.2 and its proof (p. 575). Checked against the PDF render.

**Depends on.**
- M00 (`Defs.lean`): `rieszPotential`, `fracMaximal`, `localMaximal`, `bdist`.
- M03: `Harmonic.{tent, cone, carlesonFn, coneIntegral, tent_ball_subset, tent_subset_pos, measurableSet_cone,
  measurable_coneIntegral, coneIntegral_prod_withDensity, lintegral_coneIntegral_rpow_le, le_ballMaximal,
  lintegral_Ioo_rpow, lintegral_Ioi_rpow, lintegral_Ioo_rpow_eq_top}` (and, inside their proofs, the rest of
  M03).
- M00 (`Basic.lean`): `ennreal_rpow_le_rpow_of_nonpos` (moved there from M03, rv6 F4).
- Mathlib (checked): `Measure.prod_prod`, `lintegral_prod`, `lintegral_withDensity_eq_lintegral_mul`,
  `withDensity_apply`, `Measure.restrict_restrict`, `Measure.restrict_apply`, `Measure.restrict_apply_le`,
  `Measure.restrict_apply_univ`, `Measure.restrict_le_self`, `Measure.restrict_mono`, `lintegral_mono'`,
  `lintegral_indicator`, `setLIntegral_const`, `setLIntegral_mono'`, `setLIntegral_le_lintegral`,
  `setLIntegral_congr`, `setLIntegral_congr_fun`, `MeasureTheory.Ioo_ae_eq_Ioc`, `lintegral_mono_set`,
  `lintegral_const_mul'`, `lintegral_add_left`, `lintegral_add_right`, `lintegral_const`,
  `Measure.FiniteSpanningSetsIn.sigmaFinite`, `Metric.iUnion_ball_nat_succ`, `isFiniteMeasure_restrict`,
  `Measure.addHaar_ball_of_pos`, `Metric.measure_ball_pos`, `measure_ball_lt_top`, `Metric.ball_subset_ball'`,
  `Metric.ball_subset_ball`, `Metric.closedBall_subset_ball`, `Metric.ball_eq_empty`, `Set.compl_prod_eq_union`,
  `measure_union_null`, `measure_mono_null`, `Set.Ioi_inter_Ioi`, `Set.Ioi_inter_Ioo`, `edist_dist`, `edist_self`,
  `ofReal_integral_eq_lintegral_ofReal`, `integral_rpow`, `intervalIntegral.integral_of_le`,
  `integral_Ioc_eq_integral_Ioo`, `intervalIntegral.intervalIntegrable_rpow`, `ENNReal.rpow_add`,
  `ENNReal.rpow_zero`, `ENNReal.rpow_pos`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_ne_top_of_nonneg`,
  `ENNReal.mul_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_pos`, `ENNReal.ofReal_rpow_of_nonneg`,
  `ENNReal.ofReal_mul`, `ENNReal.ofReal_add`, `ENNReal.ofReal_of_nonpos`, `ENNReal.ofReal_div_of_pos`,
  `ENNReal.ofReal_toReal`, `ENNReal.ofReal_pos`, `ENNReal.zero_rpow_of_neg`, `ENNReal.zero_rpow_of_pos`,
  `ENNReal.top_rpow_of_pos`, `ENNReal.mul_top`, `ENNReal.top_mul`, `ENNReal.div_le_of_le_mul`,
  `ENNReal.div_mul_cancel`, `ENNReal.rpow_add_le_mul_rpow_add_rpow`, `ENNReal.mul_lt_top`, `Real.rpow_add`,
  `Real.mul_rpow`, `Real.rpow_natCast`, `Real.rpow_le_rpow_of_nonpos`, `Real.rpow_le_rpow_of_exponent_le`,
  `Module.nontrivial_of_finrank_pos`, `Module.finrank_zero_of_subsingleton`, `subsingleton_or_nontrivial`.

**Provides.**
- Main results (README "Main results"): `BrOC.theorem2_1`, `BrOC.lemma3_2`.
- For M06/M09: `BrOC.{truncMaximal, localMaximal_eq_truncMaximal}` (`localMaximal Ω λ μ x =
  truncMaximal μ (λ δ(x)) x` by `rfl`), `BrOC.measure_ball_le_truncMaximal`,
  `BrOC.rieszPotential_lintegral_rpow_le` (quantitative Theorem 2.1), `BrOC.fracMaximal_le_rieszPotential`,
  `BrOC.measure_ball_le_fracMaximal`, `BrOC.sigmaFinite_of_measure_ball_lt_top`.
- Internal: `rieszWeight`, `rieszLift`, `edist_rpow_eq_lintegral`, `rieszPotential_eq_mul_coneIntegral`,
  `rieszLift_tent_univ_compl`, `rieszWeight_Ioc`, `carlesonFn_rieszLift_le`,
  `fracMaximal_eq_top_of_measure_ball_eq_top`, `localWeight`, `localLift`, `sFinite_localLift`,
  `localLift_tent_compl`, `localWeight_Ioc_le`, `localWeight_univ_le`, `ofReal_rpow_two_sub_le`,
  `lintegral_closedBall_le_coneIntegral`, `boundary_le_truncMaximal`, `carlesonFn_localLift_le`,
  `truncMaximal_eq_top`, and the `SFinite` instances for `rieszWeight`, `rieszLift`, `localWeight`.

---

## 0. Overview and differences from the paper

**Notation.** `n = finrank ℝ E` (as a real number where it appears as an exponent), `ω = volume (ball (0:E) 1)`
(`0 < ω < ∞`), `|B(c, r)| = ofReal (r ^ n) ω` for `r > 0` (`Measure.addHaar_ball_of_pos`). From M03:
`A(ν) = coneIntegral ν`, `C(ν) = carlesonFn ν`, `T̂(U) = tent U`, and the localized `A`–`C` estimate

  (CMS) for `1 < p` there is `C₀ > 0` with `∫_E A(ν)^p ≤ C₀ ∫_U C(ν)^p` whenever `ν` is s-finite and
  `ν(T̂(U)ᶜ) = 0` (`Harmonic.lintegral_coneIntegral_rpow_le`, needs `[Nontrivial E]`).

**Theorem 2.1** (p. 573). The paper's proof: `T_α μ(x) = (n − α) ∫_0^∞ t^{α−n−1} μ(B(x,t)) dt = A(μ̃)(x)` with
`μ̃ = μ ⊗ t^{α−1} dt`, then [CMS, §6] and `C(μ̃) ∼ μ*_α`. We follow it literally: `rieszPotential_eq_mul_coneIntegral`
(`T_α μ = (n − α) A(μ̃)`), (CMS) with `U = E`, and `carlesonFn_rieszLift_le` (`C(μ̃) ≤ 2^{n−α}/(αω) μ*_α`). The
trivial direction is `μ*_α ≤ T_α μ` (`fracMaximal_le_rieszPotential`, with constant `1` for the normalisation of
`fracMaximal`).
- The hypothesis `n > 2` of the paper is dropped (only `0 < α < n` is used; NOTEBOOK S).
- `μ` is an arbitrary Borel measure: if some ball has infinite mass, `μ*_α ≡ ∞` and both sides are infinite;
  otherwise `μ` is σ-finite, which Tonelli needs.

**Lemma 3.2** (p. 575). Stated for every centre `a` (M06 applies it to balls `B(x, τδ(x))`), without the support
hypothesis "`μ` on `B(0, 8ε)`", without `ε > 0` and without any dimension hypothesis (all superfluous; NOTEBOOK
S). The proof is the paper's, with two changes:
- the exact formula for the inner integral (E-16 of `fixed/SOURCE_DIFFERENCES.md`) is replaced by the inequality
  `∫_{|x−y|≤ε} |x−y|^{2−n} dμ(y) ≤ (n−2)⁺ A(μ̃)(x) + ε^{2−n} μ(B̄(x,ε))`, and the boundary term is bounded by
  `2^{n−2} sup_{r≤5ε} μ(B(x,r)) r^{2−n}` (take `r = 2ε`);
- the truncated lift `μ̃ = 1_{B(a,2ε)} μ ⊗ 1_{(0,ε)}(t) t dt` lives on the tent over `B(a, 3ε)` (if `|y − a| < 2ε`
  and `t < ε` then `B(y, t) ⊆ B(a, 3ε)`), so the localized (CMS) with `U = B(a, 3ε)` gives
  `‖A(μ̃)‖_p ≲ ‖C(μ̃)‖_{L^p(B(a,3ε))}` directly: **the paper's tail estimate for `|x| > 3ε` is not needed**
  (NOTEBOOK S), and no polar-coordinate integral is used anywhere in this module.

---

## 1. Theorem 2.1: the pieces (`Theorem21.lean`)

`ρ_α := rieszWeight α = (volume.restrict (Ioi 0)).withDensity (t ↦ ofReal (t^{α−1}))`,
`μ̃ := rieszLift α μ = μ.prod ρ_α`. Instances `SFinite ρ_α` and `[SFinite μ] → SFinite μ̃` are implemented (by
`unfold; infer_instance`).

### 1.1 `fracMaximal_le_rieszPotential` (`α ≤ n`)
`iSup₂_le`: fix `t > 0`. For `y ∈ ball x t`, `edist x y = ofReal (dist x y) ≤ ofReal t` (`edist_dist`,
`ENNReal.ofReal_le_ofReal`, `mem_ball'`), so `ofReal t ^ (α − n) ≤ edist x y ^ (α − n)`
(`ennreal_rpow_le_rpow_of_nonpos`, M00, `α − n ≤ 0`). Then
`μ(B(x,t)) ofReal t^{α−n} = ∫⁻ y in ball x t, ofReal t^{α−n} ∂μ` (`setLIntegral_const`, `mul_comm`)
`≤ ∫⁻ y in ball x t, edist x y^{α−n} ∂μ` (`setLIntegral_mono' measurableSet_ball`)
`≤ ∫⁻ y, edist x y^{α−n} ∂μ = T_α μ(x)` (`setLIntegral_le_lintegral`).

### 1.2 `edist_rpow_eq_lintegral` (`α < n`)
`|x − y|^{α−n} = ofReal(n − α) ∫⁻ t in Ioi |x−y|, ofReal (t^{α−n−1})`. Let `d = dist x y ≥ 0`, `s = α − n − 1 < −1`.
- `d > 0`: `Harmonic.lintegral_Ioi_rpow hd hs` gives `ofReal (d^{α−n}/(n−α))` (`s + 1 = α − n`, `−(s+1) = n − α`,
  by `ring_nf`/`congr 1; ring`). Then `ofReal (n−α) * ofReal (d^{α−n}/(n−α)) = ofReal (d^{α−n})`
  (`← ENNReal.ofReal_mul`, `mul_div_cancel₀`) `= ofReal d ^ (α − n)` (`ENNReal.ofReal_rpow_of_pos`)
  `= edist x y ^ (α − n)` (`edist_dist`).
- `d = 0`: `edist x y = 0` and `0 ^ (α − n) = ∞` (`ENNReal.zero_rpow_of_neg`). The integral over `Ioi 0` is
  `≥` the integral over `Ioo 0 1` (`lintegral_mono_set Ioo_subset_Ioi_self`), which is `∞`
  (`Harmonic.lintegral_Ioo_rpow_eq_top one_pos hs.le`); `ofReal (n − α) ≠ 0` (`ENNReal.ofReal_pos.2`), so the
  right side is `∞` (`ENNReal.mul_top`).

### 1.3 `rieszPotential_eq_mul_coneIntegral` (`α < n`; no s-finiteness of `μ` needed)
1. `A(μ̃)(x) = ∫⁻ y, ∫⁻ t in Ioi (dist x y) ∩ Ioi 0, ofReal (t^{α−1}) * ofReal t ^ (−n) ∂μ`
   (`Harmonic.coneIntegral_prod_withDensity μ (Ioi 0) hw x`, `hw : Measurable (fun t ↦ ofReal (t^(α−1)))` by
   `fun_prop`/`Measurable.ennreal_ofReal`; unfold `rieszLift`, `rieszWeight`).
2. Inner integral, `y` fixed, `d = dist x y ≥ 0`: `Ioi d ∩ Ioi 0 = Ioi d` (`Set.Ioi_inter_Ioi`, `max_eq_left`).
   For `t > 0`: `ofReal (t^{α−1}) * ofReal t ^ (−n) = ofReal (t^{α−1}) * ofReal (t^{−n})`
   (`ENNReal.ofReal_rpow_of_pos`) `= ofReal (t^{α−1} t^{−n})` (`← ENNReal.ofReal_mul`, `Real.rpow_nonneg`)
   `= ofReal (t^{α−n−1})` (`← Real.rpow_add ht`, `ring_nf` on the exponent) — `setLIntegral_congr_fun measurableSet_Ioi`.
   So the inner integral is `J(y) := ∫⁻ t in Ioi (dist x y), ofReal (t^{α−n−1})`.
3. `T_α μ(x) = ∫⁻ y, edist x y^{α−n} ∂μ = ∫⁻ y, ofReal (n−α) * J(y) ∂μ` (§1.2) `= ofReal (n−α) ∫⁻ J ∂μ`
   (`lintegral_const_mul'`, `ofReal ≠ ∞`) `= ofReal (n−α) A(μ̃)(x)` (steps 1–2).

### 1.4 `rieszLift_tent_univ_compl`
`tent univ = {p | 0 < p.2}` (`subset_univ`), so `(tent univ)ᶜ = univ ×ˢ Iic 0` (`ext`, `not_lt`).
`μ̃ (univ ×ˢ Iic 0) = μ univ * ρ_α (Iic 0)` (`Measure.prod_prod`) and `ρ_α (Iic 0) = ∫⁻ t in Iic 0, … ∂(volume.restrict (Ioi 0))`
(`withDensity_apply _ measurableSet_Iic`) `= 0`, because `(volume.restrict (Ioi 0)).restrict (Iic 0) =
volume.restrict (Iic 0 ∩ Ioi 0) = volume.restrict ∅ = 0` (`Measure.restrict_restrict`, `Iic 0 ∩ Ioi 0 = ∅`). `mul_zero`.

### 1.5 `rieszWeight_Ioc` (`α > 0`, `r ≥ 0`): `ρ_α (Ioc 0 r) = ofReal (r^α/α)`.
`withDensity_apply _ measurableSet_Ioc`, `Measure.restrict_restrict` with `Ioc 0 r ∩ Ioi 0 = Ioc 0 r`, replace `Ioc`
by `Ioo` (`setLIntegral_congr Ioo_ae_eq_Ioc.symm`), then `Harmonic.lintegral_Ioo_rpow hr (by linarith : −1 < α − 1)`
and `α − 1 + 1 = α`.

### 1.5a `measure_ball_le_fracMaximal` (`t > 0`)
`le_iSup₂` (unfold `fracMaximal`) at `t` gives `μ(B(x,t)) ofReal t^{α−n} ≤ μ*_α(x)`; multiply by
`ofReal t^{n−α}` (`mul_le_mul_right`/`gcongr`) and use `ofReal t^{α−n} ofReal t^{n−α} = ofReal t^0 = 1`
(`← ENNReal.rpow_add` with `ofReal t ≠ 0, ∞`, `(α − n) + (n − α) = 0`, `ENNReal.rpow_zero`, `mul_one`).

### 1.6 `carlesonFn_rieszLift_le` (`[Nontrivial E]`, `α > 0`)
`C(μ̃)(x) ≤ K₁ μ*_α(x)` with `K₁ = ofReal (2^{n−α}/α) / ω`. Unfold `carlesonFn`, `ballMaximal`; `iSup_le` three
times; fix `c, r` with `x ∈ ball c r` (so `r > 0`). It suffices (`ENNReal.div_le_of_le_mul`) to show
`μ̃(T̂(B)) ≤ K₁ μ*_α(x) |B|`, `B = ball c r`.
1. `μ̃(T̂(B)) ≤ μ̃(B ×ˢ Ioc 0 r)` (`measure_mono`, `Harmonic.tent_ball_subset`) `= μ(B) ofReal (r^α/α)`
   (`Measure.prod_prod`, §1.5).
2. `μ(B) ≤ μ(B(x, 2r))` (`Metric.ball_subset_ball'`: `r + dist c x ≤ 2r` as `dist c x < r`).
3. `μ(B(x,2r)) ≤ μ*_α(x) · ofReal (2r)^{n−α}` (§1.5a with `t = 2r`).
4. `K₁ μ*_α(x) |B| = μ*_α(x) ofReal (2^{n−α}/α) ofReal (r^n)` (`|B| = ofReal (r^n) ω`, cancel `ω` with
   `ENNReal.div_mul_cancel`). Real identity: `(2r)^{n−α} · r^α/α = 2^{n−α} r^n/α` (`Real.mul_rpow`,
   `← Real.rpow_add hr`, `(n − α) + α = n`, `Real.rpow_natCast`); transport with `ENNReal.ofReal_rpow_of_pos`,
   `ENNReal.ofReal_mul`. Combine 1–4 (`gcongr`, or `mul_le_mul'`; `mul_le_mul_right'` does not exist in this
   Mathlib, rv2 F3, and `mul_le_mul_left h a : b * a ≤ c * a` is the right-factor form).

### 1.7 `fracMaximal_eq_top_of_measure_ball_eq_top`
First `r₀ > 0`: otherwise `ball x₀ r₀ = ∅` (`Metric.ball_eq_empty`) has measure `0 ≠ ∞`. Then `t := r₀ + dist x₀ x > 0`, `ball x₀ r₀ ⊆ ball x t` (`Metric.ball_subset_ball'`), so `μ(B(x,t)) = ∞`
(`top_unique`, `measure_mono`); `ofReal t ^ (α − n) ≠ 0` (`ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ht)
ENNReal.ofReal_ne_top`), so `μ(B(x,t)) ofReal t^{α−n} = ∞` (`ENNReal.top_mul`), and `le_iSup₂` gives
`μ*_α(x) = ∞` (`top_unique`).

### 1.8 `sigmaFinite_of_measure_ball_lt_top`
`Measure.FiniteSpanningSetsIn.sigmaFinite` with the spanning sets `ball 0 (k + 1)` (`set_mem` trivial for
`C = univ`, `finite := h 0 (k+1) (by positivity)`, `spanning := Metric.iUnion_ball_nat_succ 0`).

## 2. Theorem 2.1 (`Theorem21.lean`)

### 2.1 `rieszPotential_lintegral_rpow_le` (`0 < α < n`, `1 < p`)
1. `Nontrivial E`: `0 < n` (`Nat.cast_pos.1 (hα₀.trans hαn)`), `Module.nontrivial_of_finrank_pos`.
2. Obtain `C₀ > 0` from (CMS) (`Harmonic.lintegral_coneIntegral_rpow_le hp`). Put `K₁r := (2^{n−α}/α)/ω.toReal > 0`
   (then `ofReal K₁r = K₁` of §1.6: `ENNReal.ofReal_div_of_pos`, `ENNReal.ofReal_toReal`), and
   **`C := (n − α)^p · C₀ · K₁r^p`** (`> 0`).
3. Given `μ`. *Case A*: some ball `B(x₀, r₀)` has `μ = ∞`. Then `μ*_α ≡ ∞` (§1.7), so
   `∫ (μ*_α)^p = ∫ ∞ = ∞ · volume univ = ∞` (`ENNReal.top_rpow_of_pos`, `lintegral_const`, `volume univ ≠ 0`
   because `0 < ω ≤ volume univ`), and the right side is `ofReal C · ∞ = ∞` (`ENNReal.mul_top`, `ofReal C ≠ 0`).
4. *Case B*: all balls have finite mass (`push Not` — `push_neg` is deprecated — and `lt_top_iff_ne_top`). `SigmaFinite μ` (§1.8), hence `SFinite μ̃` (instance). Then
   `∫ (T_α μ)^p = ∫ (ofReal(n−α) A(μ̃))^p` (§1.3) `= ofReal(n−α)^p ∫ A(μ̃)^p` (`ENNReal.mul_rpow_of_nonneg`,
   `lintegral_const_mul'` with `ENNReal.rpow_ne_top_of_nonneg`)
   `≤ ofReal(n−α)^p ofReal C₀ ∫_E C(μ̃)^p` ((CMS) with `U = univ`, hypothesis §1.4, `Measure.restrict_univ`)
   `≤ ofReal(n−α)^p ofReal C₀ ∫ (K₁ μ*_α)^p` (`lintegral_mono`, `ENNReal.rpow_le_rpow`, §1.6)
   `= ofReal C ∫ (μ*_α)^p` (`ENNReal.mul_rpow_of_nonneg`, `lintegral_const_mul'`, and
   `ofReal a ^ p = ofReal (a^p)` for `a ≥ 0` (`ENNReal.ofReal_rpow_of_nonneg`), `ENNReal.ofReal_mul`).

### 2.2 `theorem2_1`
(→) `∫ (μ*_α)^p ≤ ∫ (T_α μ)^p` (`lintegral_mono`, `ENNReal.rpow_le_rpow _ (by linarith)`, §1.1 with `hαn.le`),
then `lt_of_le_of_lt`. (←) §2.1: `∫ (T_α μ)^p ≤ ofReal C ∫ (μ*_α)^p < ∞` (`ENNReal.mul_lt_top ENNReal.ofReal_lt_top h`).

---

## 3. Lemma 3.2: the pieces (`Lemma32.lean`)

`truncMaximal μ R x = ⨆ (r : ℝ) (_ : r ∈ Ioc 0 R), μ (ball x r) * ofReal r ^ (2 − n)`; the right-hand side of
Lemma 3.2 is `∫⁻ x in ball a (3ε), truncMaximal μ (5ε) x ^ p` (definitional; use `show`/`change`).
`ρ_ε := localWeight ε = (volume.restrict (Ioo 0 ε)).withDensity ofReal`,
`μ' := μ.restrict (ball a (2ε))`, `μ̃ := localLift a ε μ = μ'.prod ρ_ε`.

### 3.1 `localMaximal_eq_truncMaximal`: `rfl` (already proved in the scaffold).

### 3.2 `sFinite_localLift` (`μ(B(a,2ε)) < ∞`)
`haveI : IsFiniteMeasure μ' := isFiniteMeasure_restrict.2 h.ne`; `unfold localLift; infer_instance`.

### 3.3 `localLift_tent_compl`
1. `ball a (2ε) ×ˢ Ioo 0 ε ⊆ tent (ball a (3ε))`: for `(y, t)` in it, `0 < t` and `ball y t ⊆ ball a (3ε)`
   (`Metric.ball_subset_ball'`: `t + dist y a ≤ 3ε` from `t < ε`, `dist y a < 2ε`).
2. Hence `(tent …)ᶜ ⊆ (ball a (2ε))ᶜ ×ˢ univ ∪ univ ×ˢ (Ioo 0 ε)ᶜ` (`Set.compl_prod_eq_union`). Both pieces are
   `μ̃`-null (`measure_mono_null`, `measure_union_null`, `Measure.prod_prod`):
   `μ'((ball a 2ε)ᶜ) = μ((ball a 2ε)ᶜ ∩ ball a 2ε) = 0` (`Measure.restrict_apply measurableSet_ball.compl`,
   `compl_inter_self`); `ρ_ε((Ioo 0 ε)ᶜ) = 0` (`withDensity_apply _ measurableSet_Ioo.compl`, then the restricted
   measure `(volume.restrict (Ioo 0 ε)).restrict (Ioo 0 ε)ᶜ = volume.restrict ∅ = 0`).

### 3.4 `localWeight_Ioc_le` and `localWeight_univ_le`
- If `r < 0`, `Ioc 0 r = ∅` and the left side is `0`. Let `r ≥ 0`. `ρ_ε (Ioc 0 r) = ∫⁻ t in Ioc 0 r, ofReal t ∂(volume.restrict (Ioo 0 ε))` (`withDensity_apply _ measurableSet_Ioc`)
  `≤ ∫⁻ t in Ioc 0 r, ofReal t` (`lintegral_mono'` with `Measure.restrict_mono subset_rfl Measure.restrict_le_self`)
  `= ∫⁻ t in Ioo 0 r, ofReal (t ^ (1:ℝ))` (`setLIntegral_congr Ioo_ae_eq_Ioc.symm`, `Real.rpow_one`)
  `= ofReal (r^2/2)` (`Harmonic.lintegral_Ioo_rpow hr (by norm_num)`, `1 + 1 = 2`, `Real.rpow_two`/`rpow_natCast`).
- `ρ_ε univ = ∫⁻ t in Ioo 0 ε, ofReal t` (`withDensity_apply _ MeasurableSet.univ`, `Measure.restrict_univ`);
  if `ε ≤ 0` this is `0`; otherwise it is `ofReal (ε^2/2)` (same computation).

### 3.5 `ofReal_rpow_two_sub_le` (`0 ≤ d ≤ ε`, `m : ℝ`)

(Implementation: the frozen statement lacked parentheses around the integral and was false as parsed; corrected by an approved change, NOTEBOOK I-01.)
`ofReal d^{2−m} ≤ ofReal(m−2) ∫⁻ t in Ioo d ε, ofReal (t^{1−m}) + ofReal ε^{2−m}`.
- `d = ε`: `le_add_self`.
- `d < ε` (so `ε > 0`), `m ≤ 2`: `ofReal d^{2−m} ≤ ofReal ε^{2−m}` (`ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdε)`,
  `2 − m ≥ 0`), then `le_add_self`.
- `d < ε`, `m > 2`, `d = 0`: left side `0^{2−m} = ∞` (`ENNReal.ofReal_zero`, `ENNReal.zero_rpow_of_neg`); the
  integral over `Ioo 0 ε` is `∞` (`Harmonic.lintegral_Ioo_rpow_eq_top hε (by linarith : 1 − m ≤ −1)`) and
  `ofReal (m−2) ≠ 0`; the right side is `∞`.
- `0 < d < ε`, `m > 2`: equality. `t ↦ t^{1−m}` is integrable on `Ioo d ε`
  (`intervalIntegral.intervalIntegrable_rpow` with `0 ∉ [d, ε]`, then `IntegrableOn` on `Ioc`, restricted to `Ioo`),
  so `∫⁻ t in Ioo d ε, ofReal (t^{1−m}) = ofReal ((d^{2−m} − ε^{2−m})/(m−2))` (`ofReal_integral_eq_lintegral_ofReal`,
  `integral_Ioc_eq_integral_Ioo`, `intervalIntegral.integral_of_le`, `integral_rpow (Or.inr ⟨by linarith, …⟩)`,
  which gives `(ε^{2−m} − d^{2−m})/(2−m)`; `ring`/`div_neg` rearrangement). With `ε^{2−m} ≤ d^{2−m}`
  (`Real.rpow_le_rpow_of_nonpos hd hdε`), `ofReal (m−2) ofReal ((d^{2−m} − ε^{2−m})/(m−2)) + ofReal (ε^{2−m}) =
  ofReal (d^{2−m})` (`← ENNReal.ofReal_mul`, `mul_div_cancel₀`, `← ENNReal.ofReal_add`, `sub_add_cancel`) and
  `ofReal d^{2−m} = ofReal (d^{2−m})`, `ofReal ε^{2−m} = ofReal (ε^{2−m})` (`ENNReal.ofReal_rpow_of_pos`).

### 3.6 `lintegral_closedBall_le_coneIntegral` (`x ∈ ball a ε`)
1. `closedBall x ε ⊆ ball a (2ε)` (`dist y a ≤ dist y x + dist x a < ε + ε`), so
   `μ.restrict (closedBall x ε) = μ'.restrict (closedBall x ε)` (`Measure.restrict_restrict measurableSet_closedBall`,
   `Set.inter_eq_left.2`): the left side is `∫⁻ y in closedBall x ε, edist x y^{2−n} ∂μ'`.
2. For `y ∈ closedBall x ε`, `d = dist x y ∈ [0, ε]` and `edist x y = ofReal d`; §3.5 with `m = n`:
   `edist x y^{2−n} ≤ ofReal(n−2) J(y) + ofReal ε^{2−n}`, `J(y) := ∫⁻ t in Ioo (dist x y) ε, ofReal (t^{1−n})`.
3. Integrate over `closedBall x ε` w.r.t. `μ'` (`setLIntegral_mono' measurableSet_closedBall`), split
   (`lintegral_add_right _ measurable_const`), bound `∫⁻ y in closedBall x ε, ofReal(n−2) J ∂μ' ≤ ofReal(n−2) ∫⁻ J ∂μ'`
   (`setLIntegral_le_lintegral`, `lintegral_const_mul'`) and `∫⁻ y in closedBall x ε, ofReal ε^{2−n} ∂μ' =
   ofReal ε^{2−n} μ'(closedBall x ε) ≤ ofReal ε^{2−n} μ(closedBall x ε)` (`setLIntegral_const`,
   `Measure.restrict_apply_le`).
4. `∫⁻ y, J(y) ∂μ' = A(μ̃)(x)`: by `Harmonic.coneIntegral_prod_withDensity μ' (Ioo 0 ε)
   ENNReal.measurable_ofReal x` (unfold `localLift`, `localWeight`),
   `A(μ̃)(x) = ∫⁻ y, ∫⁻ t in Ioi d ∩ Ioo 0 ε, ofReal t * ofReal t ^ (−n) ∂μ'`, and `Ioi d ∩ Ioo 0 ε = Ioo d ε`
   (`Set.Ioi_inter_Ioo`, `max_eq_left`, `d ≥ 0`). The integrand is `ofReal (t^{1−n})`: for `t > 0`, `ofReal t * ofReal t ^ (−n) = ofReal t ^ (1 + (−n))` (`ENNReal.rpow_add` with
   `ofReal t ≠ 0, ∞`, `ENNReal.rpow_one`) `= ofReal (t^{1−n})` (`ENNReal.ofReal_rpow_of_pos`, `1 + −n = 1 − n`).
   (For `y` with `dist x y ≥ ε`, `J(y) = 0`, consistent with step 3 having enlarged the domain.)

### 3.6a `measure_ball_le_truncMaximal` (`0 < ρ ≤ R`)
As §1.5a: `le_iSup₂` at `r = ρ ∈ Ioc 0 R` gives `μ(B(x,ρ)) ofReal ρ^{2−n} ≤ S(x)`; multiply by `ofReal ρ^{n−2}` and
cancel (`← ENNReal.rpow_add`, `ENNReal.rpow_zero`).

### 3.7 `boundary_le_truncMaximal` (`ε > 0`)
`μ(closedBall x ε) ≤ μ(ball x (2ε))` (`Metric.closedBall_subset_ball`, `ε < 2ε`); `le_iSup₂` at `r = 2ε ∈ Ioc 0 (5ε)`
gives `μ(B(x,2ε)) ofReal(2ε)^{2−n} ≤ truncMaximal μ (5ε) x`. Real identity `ε^{2−n} = 2^{n−2} (2ε)^{2−n}`
(`Real.mul_rpow`, `← Real.rpow_add two_pos`, `(n−2) + (2−n) = 0`, `Real.rpow_zero`), transported by
`ENNReal.ofReal_rpow_of_pos`, `ENNReal.ofReal_mul`. Then
`ofReal ε^{2−n} μ(B̄(x,ε)) ≤ ofReal(2^{n−2}) · (μ(B(x,2ε)) ofReal(2ε)^{2−n}) ≤ ofReal(2^{n−2}) truncMaximal μ (5ε) x`
(`mul_le_mul'`, `mul_comm`, `mul_assoc`).

### 3.8 `carlesonFn_localLift_le` (`[Nontrivial E]`, `x ∈ ball a (3ε)`; then `ε > 0` since `0 ≤ dist x a < 3ε`)
`C(μ̃)(x) ≤ K₃ S(x)` with `K₃ = 5ⁿ/ω`, `S = truncMaximal μ (5ε)`. As in §1.6: `iSup_le` (three times), fix
`c, r`, `x ∈ B = ball c r` (`r > 0`), and show `μ̃(T̂(B)) ≤ 5ⁿ S(x) ofReal (r^n)` (`= K₃ S(x) |B|` after cancelling
`ω`), then `ENNReal.div_le_of_le_mul`.
Preliminary (§3.6a with `R = 5ε`): for `0 < ρ ≤ 5ε`, `μ(B(x, ρ)) ≤ S(x) ofReal(ρ)^{n−2}`.
- *Case `r ≤ ε`.* `μ̃(T̂(B)) ≤ μ̃(B ×ˢ Ioc 0 r)` (`Harmonic.tent_ball_subset`) `= μ'(B) ρ_ε(Ioc 0 r)`
  (`Measure.prod_prod`) `≤ μ(B) ofReal(r²/2)` (`Measure.restrict_apply_le`, §3.4) `≤ μ(B(x, 2r)) ofReal(r²/2)`
  (`Metric.ball_subset_ball'`) `≤ S(x) ofReal(2r)^{n−2} ofReal(r²/2)` (preliminary with `ρ = 2r ≤ 2ε ≤ 5ε`)
  `= S(x) ofReal (2^{n−3} r^n)` (real: `(2r)^{n−2} r²/2 = 2^{n−2} r^n/2`; `Real.mul_rpow`, `← Real.rpow_add hr`,
  `Real.rpow_natCast`) `≤ S(x) 5ⁿ ofReal (r^n)` (`2^{n−2}/2 ≤ 2^n ≤ 5ⁿ`: `Real.rpow_le_rpow_of_exponent_le`,
  `pow_le_pow_left₀`).
- *Case `r > ε`.* `μ̃(T̂(B)) ≤ μ̃ univ = μ'(univ) ρ_ε(univ)` (`measure_mono (subset_univ _)`,
  `← Set.univ_prod_univ`, `Measure.prod_prod`) `≤ μ(B(a,2ε)) ofReal(ε²/2)` (`Measure.restrict_apply_univ`,
  §3.4 `localWeight_univ_le`) `≤ μ(B(x, 5ε)) ofReal(ε²/2)` (`Metric.ball_subset_ball'`: `2ε + dist a x ≤ 5ε` as `dist a x < 3ε`)
  `≤ S(x) ofReal(5ε)^{n−2} ofReal(ε²/2)` (preliminary with `ρ = 5ε`) `= S(x) ofReal (5^{n−2} ε^n/2)`
  `≤ S(x) 5ⁿ ofReal (r^n)` (`5^{n−2}/2 ≤ 5ⁿ`, `ε^n ≤ r^n`).
(The `n − 2 < 0` case `n = 1` is covered: all bases are positive reals.)

### 3.9 `truncMaximal_eq_top` (`x ∈ ball a (3ε)`, so `ε > 0`; `μ(B(a,2ε)) = ∞`)
`ball a (2ε) ⊆ ball x (5ε)` (`Metric.ball_subset_ball'`), so `μ(B(x, 5ε)) = ∞`; `ofReal(5ε)^{2−n} ≠ 0`
(`ENNReal.rpow_pos`); `le_iSup₂` at `r = 5ε ∈ Ioc 0 (5ε)`, `ENNReal.top_mul`, `top_unique`.

## 4. Lemma 3.2 (`Lemma32.lean`)

### 4.1 `lemma3_2` (`1 < p`)
1. *Trivial space.* If `Subsingleton E` (`subsingleton_or_nontrivial E`): `finrank ℝ E = 0`
   (`Module.finrank_zero_of_subsingleton`), `edist x y = 0` (`Subsingleton.elim`, `edist_self`),
   `0 ^ (2 − 0 : ℝ) = 0` (`ENNReal.zero_rpow_of_pos`), so every inner integral is `0`, `0 ^ p = 0`, and the left
   side is `0`. Take `C = 1`.
2. *Nontrivial space.* Obtain `C₀ > 0` from (CMS). Let `n = finrank ℝ E`, `ωr = ω.toReal > 0`, and
   **`C := 2^{p−1} · (max (n−2) 0 ^ p · C₀ · (5ⁿ/ωr)^p + (2^{n−2})^p)`** (`> 0`). Note
   `ofReal (n − 2) = ofReal (max (n−2) 0)` (`ENNReal.ofReal_of_nonpos` when `n ≤ 2`) and
   `5ⁿ/ω = ofReal (5ⁿ/ωr)`.
3. Fix `a, ε, μ`. If `ε ≤ 0`: `ball a ε = ∅` (`Metric.ball_eq_empty`), the left side is `0`
   (`Measure.restrict_empty`, `lintegral_zero_measure`).
4. If `ε > 0` and `μ(B(a,2ε)) = ∞`: by §3.9 the integrand of the right side is `∞^p = ∞` on `ball a (3ε)`
   (`ENNReal.top_rpow_of_pos`), so the right integral is `∞ · |B(a,3ε)| = ∞` (`setLIntegral_congr_fun
   measurableSet_ball`, `setLIntegral_const`, `|B(a,3ε)| ≠ 0`), and `ofReal C · ∞ = ∞`; `le_top`.
5. If `ε > 0` and `μ(B(a,2ε)) < ∞`: `haveI := sFinite_localLift h`. Let `A = coneIntegral μ̃`, `S = truncMaximal μ (5ε)`.
   (i) For `x ∈ ball a ε`: inner integral `≤ ofReal(n−2) A(x) + ofReal(2^{n−2}) S(x)` (§3.6, §3.7).
   (ii) Left side `≤ ∫⁻ x in ball a ε, (ofReal(n−2) A x + ofReal(2^{n−2}) S x)^p` (`setLIntegral_mono'
   measurableSet_ball`, `ENNReal.rpow_le_rpow`) `≤ ∫⁻ x in ball a ε, 2^{p−1}((ofReal(n−2) A x)^p + (ofReal(2^{n−2}) S x)^p)`
   (`ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le`) `= 2^{p−1}(ofReal(n−2)^p ∫_{B(a,ε)} A^p + ofReal(2^{n−2})^p
   ∫_{B(a,ε)} S^p)` (`lintegral_const_mul'`, `lintegral_add_left` — the first summand is measurable:
   `((measurable_coneIntegral μ̃).const_mul _).pow_const _` — and `ENNReal.mul_rpow_of_nonneg`).
   (iii) `∫_{B(a,ε)} A^p ≤ ∫_E A^p` (`setLIntegral_le_lintegral`) `≤ ofReal C₀ ∫_{B(a,3ε)} C(μ̃)^p` ((CMS) with
   `U = ball a (3ε)`, hypothesis §3.3) `≤ ofReal C₀ (5ⁿ/ω)^p ∫_{B(a,3ε)} S^p` (`setLIntegral_mono'
   measurableSet_ball`, §3.8, `ENNReal.rpow_le_rpow`, `ENNReal.mul_rpow_of_nonneg`, `lintegral_const_mul'`).
   (iv) `∫_{B(a,ε)} S^p ≤ ∫_{B(a,3ε)} S^p` (`lintegral_mono_set (Metric.ball_subset_ball (by linarith))`).
   (v) Collect: left side `≤ 2^{p−1}(ofReal(n−2)^p ofReal C₀ (5ⁿ/ω)^p + ofReal(2^{n−2})^p) ∫_{B(a,3ε)} S^p =
   ofReal C ∫_{B(a,3ε)} S^p` (`ENNReal.ofReal_mul`, `ENNReal.ofReal_add`, `ENNReal.ofReal_rpow_of_nonneg`,
   `(2 : ℝ≥0∞)^{p−1} = ofReal (2^{p−1})`).

---

## 5. Lean statements (verbatim copies of the scaffold files)

<!-- BEGIN LEAN -->
### `BrunaOrtegaCerda/Theorem21.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Harmonic.Tent

/-!
# M04 (part 1): Theorem 2.1

Blueprint: `blueprint/M04_Theorem21.md`, §§1–3.  Paper: pp. 573–574.

**Theorem 2.1.** Let `μ` be a positive measure on `E`, `n = dim E`, `0 < α < n` and `1 < p < ∞`.
Then `T_α μ ∈ L^p(E)` if and only if `μ*_α ∈ L^p(E)`.

The paper assumes `n > 2`; this is not needed (NOTEBOOK S-entry).  The proof follows the paper:
`T_α μ = (n − α) A(μ̃)` for `μ̃ = μ ⊗ t^{α−1} dt` (`rieszPotential_eq_mul_coneIntegral`), the
`A`–`C` estimate of M03 (proved there; cited from [CMS, §6] in the paper), and `C(μ̃) ≲ μ*_α`
(`carlesonFn_rieszLift_le`).  We prove the quantitative form
`∫ (T_α μ)^p ≤ C ∫ (μ*_α)^p` (`rieszPotential_lintegral_rpow_le`), for every Borel measure `μ`.
-/

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

noncomputable section

namespace BrOC

open Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The weight `t^{α−1} dt` on `(0, ∞)`. -/
def rieszWeight (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (t ^ (α - 1))

/-- The lifted measure `μ̃ = μ ⊗ t^{α−1} dt` on `E × (0, ∞)` of the proof of Theorem 2.1. -/
def rieszLift (α : ℝ) (μ : Measure E) : Measure (E × ℝ) :=
  μ.prod (rieszWeight α)

instance (α : ℝ) : SFinite (rieszWeight α) := by
  unfold rieszWeight; infer_instance

instance (α : ℝ) (μ : Measure E) [SFinite μ] : SFinite (rieszLift α μ) := by
  unfold rieszLift; infer_instance

omit [FiniteDimensional ℝ E] in
/-- `μ*_α ≤ T_α μ` pointwise (the paper: "`μ*_α` is pointwise dominated by `T_α μ`"; with the
normalisation of `fracMaximal` the constant is `1`). -/
theorem fracMaximal_le_rieszPotential {α : ℝ} (hα : α ≤ finrank ℝ E) (μ : Measure E) (x : E) :
    fracMaximal α μ x ≤ rieszPotential α μ x := by
  sorry

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Each radius gives a bound: `μ(B(x, t)) ≤ μ*_α(x) t^{n−α}`. -/
theorem measure_ball_le_fracMaximal (α : ℝ) (μ : Measure E) (x : E) {t : ℝ} (ht : 0 < t) :
    μ (ball x t) ≤ fracMaximal α μ x * ENNReal.ofReal t ^ ((finrank ℝ E : ℝ) - α) := by
  sorry

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The one-dimensional identity behind `T_α μ(x) = (n − α) ∫_0^∞ t^{α−n−1} μ(B(x,t)) dt`:
`|x − y|^{α−n} = (n − α) ∫_{|x−y|}^∞ t^{α−n−1} dt` (both sides are `∞` when `x = y`). -/
theorem edist_rpow_eq_lintegral {α : ℝ} (hα : α < finrank ℝ E) (x y : E) :
    edist x y ^ (α - finrank ℝ E) =
      ENNReal.ofReal (finrank ℝ E - α) *
        ∫⁻ t in Ioi (dist x y), ENNReal.ofReal (t ^ (α - finrank ℝ E - 1)) := by
  sorry

omit [FiniteDimensional ℝ E] in
/-- `T_α μ = (n − α) A(μ̃)` (the second display of the proof of Theorem 2.1). -/
theorem rieszPotential_eq_mul_coneIntegral {α : ℝ} (hα : α < finrank ℝ E) (μ : Measure E)
    (x : E) :
    rieszPotential α μ x = ENNReal.ofReal (finrank ℝ E - α) * coneIntegral (rieszLift α μ) x := by
  sorry

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `μ̃` lives on the tent over `E`, i.e. on `{t > 0}`. -/
theorem rieszLift_tent_univ_compl (α : ℝ) (μ : Measure E) :
    rieszLift α μ (tent (univ : Set E))ᶜ = 0 := by
  sorry

/-- `∫_0^r t^{α−1} dt = r^α / α`. -/
theorem rieszWeight_Ioc {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 ≤ r) :
    rieszWeight α (Ioc 0 r) = ENNReal.ofReal (r ^ α / α) := by
  sorry

/-- `C(μ̃) ≲ μ*_α` (the end of the proof of Theorem 2.1):
`C(μ̃)(x) ≤ 2^{n−α} / (α |B(0,1)|) · μ*_α(x)`. -/
theorem carlesonFn_rieszLift_le [Nontrivial E] {α : ℝ} (hα : 0 < α) (μ : Measure E) (x : E) :
    carlesonFn (rieszLift α μ) x ≤
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - α) / α) / volume (ball (0 : E) 1) *
        fracMaximal α μ x := by
  sorry

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- If some ball has infinite `μ`-measure, then `μ*_α ≡ ∞`. -/
theorem fracMaximal_eq_top_of_measure_ball_eq_top {α : ℝ} {μ : Measure E} {x₀ : E} {r₀ : ℝ}
    (h : μ (ball x₀ r₀) = ∞) (x : E) : fracMaximal α μ x = ∞ := by
  sorry

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A measure that is finite on balls is σ-finite. -/
theorem sigmaFinite_of_measure_ball_lt_top {μ : Measure E}
    (h : ∀ (x : E) (r : ℝ), 0 < r → μ (ball x r) < ∞) : SigmaFinite μ := by
  sorry

/-- **Theorem 2.1, quantitative form**: `∫ (T_α μ)^p ≤ C ∫ (μ*_α)^p` for every Borel measure `μ`
on `E`, with `C` depending only on `α`, `p` and `E`. -/
theorem rieszPotential_lintegral_rpow_le {α p : ℝ} (hα₀ : 0 < α) (hαn : α < finrank ℝ E)
    (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure E,
      ∫⁻ x, rieszPotential α μ x ^ p ≤ ENNReal.ofReal C * ∫⁻ x, fracMaximal α μ x ^ p := by
  sorry

/-- **Theorem 2.1** (p. 573).  Let `μ` be a positive measure on `E` (`n = dim E`, the hypothesis
`n > 2` of the paper is not needed), `1 < p < ∞` and `0 < α < n`.  Then `T_α μ ∈ L^p(E)` if and
only if `μ*_α ∈ L^p(E)`. -/
theorem theorem2_1 {α p : ℝ} (hα₀ : 0 < α) (hαn : α < finrank ℝ E) (hp : 1 < p)
    (μ : Measure E) :
    ∫⁻ x, rieszPotential α μ x ^ p < ∞ ↔ ∫⁻ x, fracMaximal α μ x ^ p < ∞ := by
  sorry

end BrOC
```

### `BrunaOrtegaCerda/Lemma32.lean`

```lean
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
      ENNReal.ofReal (m - 2) * (∫⁻ t in Ioo d ε, ENNReal.ofReal (t ^ (1 - m))) +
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
```
<!-- END LEAN -->

---

## 6. NOTEBOOK candidates

Every item was checked against the render of the printed PDF (pages 4–6) and the TeX.

1. **S — Theorem 2.1, `n > 2` is not needed.** p. 573, TeX l. 153–157. Printed: "Let `μ` be a positive measure
   in `ℝⁿ`, `n > 2`, `1 < p < ∞` and `α` such that `0 < α < n`." The proof uses only `0 < α < n`
   (`T_α μ = (n − α) A(μ̃)` needs `α < n`; `μ̃(Q(B)) ≃ μ(B)|B|^{α/n}` needs `α > 0`). Formalized for every
   `n = dim E ≥ 1` (`theorem2_1`; `n ≥ 1` follows from `0 < α < n`). The hypothesis comes from the context
   (Newtonian potentials, `α = 2`).
2. **S — Theorem 2.1 for every positive Borel measure.** If `μ(B) = ∞` for some ball then `μ*_α ≡ ∞` and
   `T_α μ ≥ μ*_α`, so both sides fail; otherwise `μ` is σ-finite. No local finiteness is assumed in `theorem2_1`.
3. **T — two different `c_n`.** p. 573, TeX l. 128 and l. 143–145: `u(x) = c_n ∫ |x−y|^{2−n} dμ` (Newtonian
   constant) and, two displays later, `μ*_α(x) = sup_t μ(B(x,t))/|B(x,t)|^{1−α/n} = c_n sup_t t^{α−n} μ(B(x,t))`,
   where now `c_n = ω_n^{α/n−1}` (it depends on `α`). Same symbol, different constants; harmless. `fracMaximal`
   (Defs) is the second form without `c_n`, for which "`μ*_α` is pointwise dominated by `T_α μ`" holds with
   constant `1` (`fracMaximal_le_rieszPotential`).
4. **G (clarification) — `C(μ̃) ∼ μ*_α`.** p. 574, TeX l. 179–181: "In our case `μ̃(Q(B)) ≃ μ(B)|B|^{α/n}`, whence
   `C(μ̃)(x) ∼ μ*_α(x)`." `C` is an *uncentered* supremum and `μ*_α` a centered one; the step needs
   `μ(B(c,r)) ≤ μ(B(x,2r))` for `x ∈ B(c,r)`. Explicitly `C(μ̃)(x) ≤ 2^{n−α}/(α ω_n) μ*_α(x)`
   (`carlesonFn_rieszLift_le`; with tents, `T̂(B(c,r)) ⊆ B(c,r) × (0,r]`, `∫_0^r t^{α−1}dt = r^α/α`). Only `≲`
   is used.
5. **E-16 (already in `SOURCE_DIFFERENCES.md`), confirmed**, with the treatment used here. p. 575, TeX l. 252–263.
   `∫_{|x−y|≤ε} |x−y|^{2−n} dμ = (n−2)∫_0^ε t^{1−n}μ(B(x,t))dt + ε^{2−n}μ(B̄(x,ε))`. The certain errors are the
   missing boundary term `ε^{2−n}μ(B̄(x,ε))` and the variable name (`dμ̃(x,t)` for `dμ̃(y,t)`). The factor `n − 2`
   is outside the integral `∫_0^ε t^{1−n}μ(B(x,t))dt` that the text ("the previous integral") identifies with
   `∫_{Γ(x)} t^{−n} dμ̃ = A(μ̃)(x)`, so the printed identification is right for that integral, and for the chain
   "LHS of (1) `≲ ‖A(μ̃)‖_p^p`" the factor is harmless (rv2 F9; the same nuance should be added to E-16 of
   `SOURCE_DIFFERENCES.md`). Moreover, for `x ∈ B(0,ε)`
   the identity `∫_0^ε t^{1−n} μ(B(x,t)) dt = A(μ̃)(x)` holds because `B(x,t) ⊆ B(0,2ε)` for `t < ε` (so the cut-off
   `1_{B(0,2ε)}` does not matter). The boundary term is absorbed: `ε^{2−n}μ(B̄(x,ε)) ≤ 2^{n−2} sup_{r≤5ε}
   μ(B(x,r))r^{2−n}` (`r = 2ε`; `boundary_le_truncMaximal`). Formalized as an inequality
   (`lintegral_closedBall_le_coneIntegral`), valid for all `n` (for `n ≤ 2` the cone term is not needed).
6. **S — Lemma 3.2 without "`μ` on `B(0, 8ε)`".** p. 575, TeX l. 242. The left side of (1) only involves
   `μ|_{B(0,2ε)}` (`|x| < ε`, `|x − y| ≤ ε` ⇒ `|y| < 2ε`) and the right side is monotone in `μ`; so (1) holds for
   every positive measure (also trivially for `ε ≤ 0` and in dimension `0`). The radius `8ε` plays no role. Lean:
   `lemma3_2` has no support, sign or dimension hypothesis, and an arbitrary centre `a`.
7. **S — the tail estimate is unnecessary.** p. 575, TeX l. 272–281 ("For `|x| > 3ε`, `C(μ̃)(x) ≲
   μ(B(0,2ε))ε²/|x|ⁿ` …"). `μ̃` lives on `B(0,2ε) × (0,ε)`, which lies in the tent over `B(0,3ε)`
   (`B(y,t) ⊆ B(0, 2ε + ε)`); for such `ν`, `‖A(ν)‖_{L^p(ℝⁿ)} ≲ ‖C(ν)‖_{L^p(B(0,3ε))}` (M03, localized `A`–`C`
   estimate: the nontangential maximal function of `F·1_{T̂(U)}` vanishes off `U`). This explains the radii
   `2ε`, `ε`, `3ε` of the paper. (The printed tail estimate is correct: `∫_{|x|≥3ε} (μ(B(0,2ε))ε²|x|^{−n})^p dx ≃
   ε^{n−p(n−2)} μ(B(0,2ε))^p` since `np > n`.)
8. **E (harmless) — "`≃`" should be "`≲`".** p. 575, TeX l. 267–270: "for `|x| ≤ 3ε`, `C(μ̃)(x) ≃
   sup_{r≤5ε} μ(B(x,r))/r^{n−2}`". The lower bound fails: `μ = δ_{x₀}` with `|x₀| = 5ε/2` gives `μ̃ = 0` (the
   cut-off `1_{B(0,2ε)}` kills `x₀`), so `C(μ̃) ≡ 0`, while at `x = x₀` (`|x₀| ≤ 3ε`) the supremum is
   `≥ μ(B(x₀,r)) r^{2−n} = r^{2−n} > 0`. Only `≲` holds, and only `≲` is used (`carlesonFn_localLift_le`, constant
   `5ⁿ/ω_n`; the proof splits windows of radius `r ≤ ε` (use `B(c,r) ⊆ B(x,2r)`, `2r ≤ 5ε`) and `r > ε` (use
   `B(0,2ε) ⊆ B(x,5ε)` for `|x| < 3ε`)).
9. **G (minor) — "which is also bounded by the right hand side".** p. 575, TeX l. 281. Missing step: for
   `|x| < 3ε`, `B(0,2ε) ⊆ B(x,5ε)`, hence `μ(B(0,2ε)) ≤ (5ε)^{n−2} sup_{r≤5ε} μ(B(x,r)) r^{2−n}`; raising to the
   power `p` and integrating over `B(0,3ε)` gives `ε^{n−p(n−2)} μ(B(0,2ε))^p ≤ 5^{p(n−2)}/(3ⁿ ω_n) · RHS`. This is
   where `5ε = 3ε + 2ε` is used. (Not needed in our route, see item 7, but the same inclusion is used in
   `carlesonFn_localLift_le` and `truncMaximal_eq_top`.) The printed radii `ε, 2ε, 3ε, 5ε` are consistent.
10. **T (notation).** p. 575, (1), TeX l. 245–246: `dA(x)` denotes Lebesgue measure on `ℝⁿ` (elsewhere `dA` is area measure on
    the disc). Harmless.

## 7. Requests

- **M06** (uses `lemma3_2`): the statement has an arbitrary centre `a` and no hypothesis on `μ`, `ε` or `n`. Its
  inner integral is over the *closed* ball `closedBall x ε` (as printed, `|x − y| ≤ ε`), while `localPotential`
  integrates over the open ball: pass from one to the other with `lintegral_mono_set ball_subset_closedBall`. The
  right side is `truncMaximal μ (5ε) x` by definition, and `localMaximal Ω λ μ x = truncMaximal μ (λ δ(x)) x` by
  `rfl` (`localMaximal_eq_truncMaximal`); comparing `truncMaximal μ (5τδ(x₀))` with `localMaximal Ω (5τ')` on
  `B(x₀, 3τδ(x₀))` (E-21) only needs monotonicity of `truncMaximal` in `R`, which is immediate (`iSup₂_mono`).
- **M01**: nothing needed. The one-dimensional integrals `Harmonic.lintegral_Ioo_rpow`, `lintegral_Ioi_rpow`,
  `lintegral_Ioo_rpow_eq_top` (M03) may be merged with M01's radial integrals later.
- **M00**: no change to `Defs.lean`.
