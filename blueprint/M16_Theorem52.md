# M16 — Theorem 5.2 (random zeros) and "(7) is the exact condition on the radii" (§§5.1–5.2)

**Paper.** End of §5.1 and §5.2, journal p. 588 (PDF p. 19), TeX ll. 988–1037. The Jensen comparison
"(6) ⇒ (7)" on p. 588 (TeX ll. 996–1004) is M15's; the remark "the only way to have equality above is
that all `n_{kj}` are equal … only in this case (6), (7) are the same" is not a precise claim and is not
formalized.

**Lean file.** `BrunaOrtegaCerda/Zeros/Random.lean` (plain file; it imports M15's plain
`Zeros/Theorem51.lean`, which brings `Zeros/Classes.lean` and `Zeros/Jensen.lean`). Helpers live in namespace `BrOC.RandomZeros` (not `Random`: Mathlib
has a root namespace `Random`, and `open Random` is ambiguous).

**Depends on.**
- M00 (`Defs.lean`): `disc`, `arg02pi`, `dyadicRegion`, `dyadicAnnulus`, `dyadicCount`, `annulusCount`,
  `DyadicCondition`, `RadialCondition`, `MemA`, `MemB`, `MemW`, `IsZeroSeqOf`.
- M15 (imported): `BrOC.theorem5_1_A`, `BrOC.theorem5_1_W` (pinned, README §5);
  `BrOC.MemA.memB : MemA p f → MemB p f`; `BrOC.MemB.memW (hp : 1 ≤ p) : MemB p f → MemW p f`;
  `BrOC.IsZeroSeqOf.finite_norm_le : IsZeroSeqOf f a → ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite` (all in namespace
  `BrOC`, so `hf.memB`, `hf.memW hp`, `hf.finite_norm_le` work).
- Mathlib: `ProbabilityTheory.iIndepFun` (`.comp`, `.mgf_sum₀`, `.isProbabilityMeasure`),
  `ProbabilityTheory.mgf`, `MeasureTheory.pdf.IsUniform` (`.measure_preimage`, `.aemeasurable`,
  `.isProbabilityMeasure`), `ProbabilityTheory.HasLaw`, `Measure.infinitePi`, `infinitePi_map_eval`,
  `ProbabilityTheory.iIndepFun_infinitePi`, `ProbabilityTheory.cond_isProbabilityMeasure_of_finite`.

**Provides.** `BrOC.theorem5_2`; `BrOC.radialCondition_iff_exists_memA`, `BrOC.radialCondition_iff_exists_memB`;
helpers `BrOC.RandomZeros.lintegral_rpow_sum_le` (moment bound for sums of independent indicators),
`radialCondition_congr_norm`, `measurable_toIocMod`, `arcSet`, `polarSeq`.

---

## 0. Overview and route

Notation: `h_k = 2π·2^{−k}` (`= 2 * (2:ℝ)⁻¹ ^ k * π` in Lean), `F_k = {n : r_n ∈ (1 − 2^{−k}, 1 − 2^{−k−1}]}`
(finite by `hfin`), `N_k = #F_k`, `Z(w) = (r_n e^{iθ_n(w)})_n = polarSeq r (θ · w)`,
`n_{kj}(w) = dyadicCount (Z w) k j`, `C_p = (1 + ⌈p⌉₊!) e²`.

**Theorem 5.2.** As in the paper, it suffices (Theorem 5.1) that
`X(w) = Σ_k 2^{−2k} Σ_{j=1}^{2^k} n_{kj}(w)^p` has finite mean. Our proof differs from the printed one
in the moment estimate (NOTEBOOK N16-1, E): the paper writes `E(n_{kj}^p) ≲ Σ_{l=1}^p (2^{−k}N_k)^l`,
meaningless for non-integer `p`, and then a triple sum with exponent `l + 1` that should be `l + 2`
before summing over `j`. We use instead the **exponential-moment bound**
`E n^p ≤ C_p (1 + m^p)` for `n` a sum of independent `{0,1}` variables with mean `m` (§2), which is
weaker than `C(m + m^p)` but suffices because `Σ_k 2^{−2k} · 2^k · 1 = 2`:

`E X ≤ Σ_k 2^{−2k} · 2^k · C_p (1 + (2^{−k}N_k)^p) = C_p (2 + Σ_k 2^{−(p+1)k} N_k^p) < ∞`.

Exactly `P(θ_n ∈ arc_{kj}) = 2^{−k}` (§1), with the convention of `Defs` (argument in `(0, 2π]`) and
`θ_n` uniform on the closed interval `[0, 2π]` (the point `0` is sent to `2π` by `toIocMod`, a null set).
Measurability: `IsUniform` only gives `AEMeasurable (θ n)`; we carry a.e.-measurability throughout
(`iIndepFun.mgf_sum₀`, `Measurable.comp_aemeasurable`), no modification of `θ` is needed.

**Hypotheses of `theorem5_2`** (exactly the pinned statement, README §5):
- No `[IsProbabilityMeasure P]` is assumed: it follows from `hind` (`iIndepFun.isProbabilityMeasure`; the
  empty intersection gives `P univ = 1`, so `P = 0` is excluded).
- `hp : 1 ≤ p`: needed by `theorem5_1_A`.
- `hr0`: needed. `r₀ = −5`, `r_n = 1 − 2^{−n}` (`n ≥ 1`): `hr1`, `hfin` hold, `N_k ≤ 2` so (7) holds
  (`|−5| = 5` lies in no annulus), but `|a₀| = 5`, `a₀ ∉ 𝔻`, so no `IsZeroSeqOf`.
- `hr1`: needed (`r₀ = 1`: `a₀ ∉ 𝔻`; (7) does not see `|z| ≥ 1`).
- `hfin`: needed. The origin lies in no `dyadicAnnulus` (`k = 0` is `0 < |z| ≤ 1/2`), so `r ≡ 0` satisfies
  `h7` (all `N_k = 0`) but infinitely many zeros at `0` are impossible.
- `h7`: needed (if a.s. `Z(w)` is a zero sequence of `f ∈ 𝒜_p ⊆ 𝒲_p`, then (7) by `theorem5_1_W`).
- `hind`, `hunif`: needed for `p > 1` (`θ_n ≡ 0`: all points on a ray; with `N_k = ⌊2^{k(1+1/p)} k^{−2}⌋`,
  (7) holds but `Σ_k 2^{−2k} N_k^p ≍ Σ_k 2^{(p−1)k} k^{−2p} = ∞`, so (6) fails). (For `p = 1`, (6) and
  (7) coincide and the theorem is deterministic, but the hypotheses are stated uniformly in `p`.)
- The paper's "increasing" sequence of radii is not needed.

**End of §5.1** ("(7) is the necessary and sufficient condition on a sequence of radii `r_n` for the
existence of `f ∈ 𝒜_p(𝔻)` (or `ℬ_p(𝔻)`) with zeros `a_n`, `r_n = |a_n|`"): two iffs (§5). Sufficiency
is `theorem5_2` on the product space `(ℕ → ℝ, ⊗_n Unif[0, 2π])` (Mathlib's `Measure.infinitePi`);
necessity is `theorem5_1_W` (⇒) plus `𝒜_p ⊆ ℬ_p ⊆ 𝒲_p` and the fact that (7) only depends on `|a_n|`.

---

## 1. Angles and arcs

### 1.1 `measurable_toIocMod`

Checked in a scratch file (compiles):
```lean
  have h : toIocMod hp a = fun b ↦ b + (⌊(a + p - b) / p⌋ : ℝ) * p := by
    funext b
    rw [← self_sub_toIocDiv_zsmul, toIocDiv_eq_neg_floor, zsmul_eq_mul]
    push_cast; ring
  rw [h]
  fun_prop
```
(`self_sub_toIocDiv_zsmul : b − toIocDiv hp a b • p = toIocMod hp a b`,
`toIocDiv_eq_neg_floor : toIocDiv hp a b = −⌊(a + p − b)/p⌋`; `fun_prop` uses `Int.measurable_floor`.)

### 1.2 `measurableSet_arcSet`

`arcSet k j = toIocMod Real.two_pi_pos 0 ⁻¹' Ioc α β`; `measurableSet_Ioc.preimage (measurable_toIocMod _ 0)`.

### 1.3 `arg02pi_ofReal_mul_exp` (`ρ > 0`)

`arg (ρ * exp(θ I)) = arg (exp(θ I))` (`Complex.arg_real_mul _ hρ`) `= toIocMod two_pi_pos (−π) θ`
(`Complex.arg_exp_mul_I`). Then `arg02pi z = toIocMod two_pi_pos 0 (arg z)` (unfold) and
`toIocMod_toIocMod : toIocMod hp a₁ (toIocMod hp a₂ b) = toIocMod hp a₁ b`. Note `Real.two_pi_pos` is the
proof used by both `arg_exp_mul_I` and `arg02pi` (check by `rfl`; otherwise `toIocMod` does not depend on
the proof term, proof irrelevance).

### 1.4 `ofReal_mul_exp_mem_dyadicRegion_iff` (`ρ ≥ 0`)

`‖(ρ : ℂ) * exp(θ I)‖ = |ρ| · 1 = ρ = ‖(ρ : ℂ)‖` (`norm_mul`, `Complex.norm_real`, `Real.norm_eq_abs`,
`Complex.norm_exp_ofReal_mul_I`, `abs_of_nonneg hρ`). Unfold `dyadicRegion`, `dyadicAnnulus`, `arcSet`.
- If `ρ = 0`: both sides are false, since `1 − 2^{−k} ≥ 0 = ‖·‖` contradicts `1 − 2^{−k} < ‖·‖`
  (`(2:ℝ)⁻¹ ^ k ≤ 1`: `pow_le_one₀`).
- If `ρ > 0`: the radial conditions coincide (same norm) and `arg02pi (ρ e^{iθ}) = toIocMod … θ` (1.3).

### 1.5 `volume_Icc_inter_arcSet` (`1 ≤ j ≤ 2^k`)

Put `h = 2·2^{−k}π > 0`, `I₀ = Ioc ((j−1)h) (jh)`. Since `1 ≤ j ≤ 2^k`: `0 ≤ (j−1)h` and
`jh ≤ 2^k h = 2π` (`(2:ℝ)⁻¹ ^ k * 2 ^ k = 1`), so `I₀ ⊆ Ioc 0 (2π)`.
- For `θ ∈ Ioc 0 (2π)`: `toIocMod two_pi_pos 0 θ = θ` (`toIocMod_eq_self`, `0 + 2π = 2π`).
- `toIocMod two_pi_pos 0 0 = 2π` (`toIocMod_apply_left`).

Hence `I₀ ⊆ Icc 0 (2π) ∩ arcSet k j ⊆ I₀ ∪ {0}`: for `θ ∈ Icc 0 (2π)`, either `θ = 0` or `θ ∈ Ioc 0 (2π)` and
then `θ ∈ arcSet ↔ θ ∈ I₀`. Volumes: `volume I₀ = ofReal (jh − (j−1)h) = ofReal h` (`Real.volume_Ioc`),
`volume (I₀ ∪ {0}) ≤ volume I₀ + 0` (`measure_union_le`, `Real.volume_singleton`). `le_antisymm` with
`measure_mono`. Finally `h = 2π · 2^{−k}` (`ring`).

### 1.6 `measure_preimage_arcSet`

`hθ.measure_preimage (measurableSet_arcSet k j)`:
`P (θ⁻¹' A) = volume (Icc 0 (2π) ∩ A) / volume (Icc 0 (2π)) = ofReal (2π·2^{−k}) / ofReal (2π)`
(`Real.volume_Icc`, `sub_zero`). `ENNReal.ofReal_mul` (`2π ≥ 0`) and `(ENNReal.eq_div_iff ha ha').2 rfl` read backwards
(`a * b / a = b` with `a = ofReal (2π) ≠ 0` since `π > 0`, `≠ ∞`) give `ofReal (2^{−k}) = (2:ℝ≥0∞)⁻¹ ^ k`
(`ENNReal.ofReal_pow`, `ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_ofNat`).

---

## 2. The moment bound

### 2.1 `rpow_le_mul_exp` (`p ≥ 0`, `y ≥ 0`): `y^p ≤ (1 + L!) e^y`, `L = ⌈p⌉₊`

- `y ≤ 1`: `y^p ≤ 1` (`Real.rpow_le_one hy h hp`) `≤ (1 + L!)·1 ≤ (1 + L!) e^y` (`Real.one_le_exp hy`,
  `1 ≤ 1 + L!`).
- `y ≥ 1`: `y^p ≤ y^(L:ℝ)` (`Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil p)`) `= y^L` (`Real.rpow_natCast`)
  `≤ L! e^y` (`Real.pow_div_factorial_le_exp hy L : y^L / L! ≤ exp y`, `div_le_iff₀`, `L! > 0`:
  `Nat.factorial_pos`) `≤ (1 + L!) e^y`.

### 2.2 `mgf_le_of_zero_or_one`

Pointwise `exp(t X w) = 1 + X w (e^t − 1)` (case split on `h01 w`; `Real.exp_zero`, `mul_zero`, `mul_one`).
`X ∈ [0, 1]` and `X` is a.e.-measurable, hence integrable:
`Integrable.of_mem_Icc 0 1 hX (ae_of_all _ fun w ↦ …)` (finite measure). So
`mgf X P t = ∫ (1 + X(e^t − 1)) = 1 + (∫ X)(e^t − 1)` (`ProbabilityTheory.mgf`, `integral_add`,
`integral_const`, `probReal_univ`, `integral_mul_const`), and
`1 + x ≤ exp x` (`Real.add_one_le_exp`, rearranged with `add_comm`).

### 2.3a `mgf_sum_le`

`P` is a probability measure (`hind.isProbabilityMeasure`). `mgf (fun w ↦ Σ_{i∈s} X i w) P t =
mgf (Σ_{i∈s} X i) P t` (`Finset.sum_fn`/`Finset.sum_apply`) `= Π_{i∈s} mgf (X i) P t` (`hind.mgf_sum₀ hmeas s`)
`≤ Π_{i∈s} exp(∫X_i (e^t − 1))` (2.2 for each factor; factors `≥ 0` by `mgf_nonneg`; `Finset.prod_le_prod₀`)
`= exp((Σ_{i∈s} ∫X_i)(e^t − 1))` (`Real.exp_sum`, `Finset.sum_mul`).

### 2.3 `lintegral_rpow_sum_le` (`p ≥ 0`)

Let `S w = Σ_{i∈s} X_i w ∈ [0, #s]`, `m = Σ_{i∈s} ∫ X_i ∈ [0, #s]` (each `∫ X_i ∈ [0, 1]`), `M = max 1 m ≥ 1`,
`λ = M⁻¹ ∈ (0, 1]`, `L = ⌈p⌉₊`. `P` is a probability measure (`hind.isProbabilityMeasure`).
1. **Pointwise.** `S^p = M^p (λ S)^p` (`Real.mul_rpow` with `λ, S ≥ 0`, `M^p λ^p = (Mλ)^p = 1`:
   `Real.mul_rpow`, `Real.one_rpow`) `≤ M^p (1 + L!) e^{λS}` (2.1 with `y = λS`).
2. **MGF of the sum.** `∫ e^{λS} dP = mgf S P λ ≤ exp(m (e^λ − 1))` (2.3a; `ProbabilityTheory.mgf` unfolds to
   `∫ w, exp (λ * S w) ∂P`).
3. **`e^λ − 1 ≤ 2λ` for `0 ≤ λ ≤ 1`:** `Real.exp_bound (x := λ) (n := 1)` gives
   `|exp λ − Σ_{i<1} λ^i/i!| ≤ |λ|^1 · (Nat.succ 1/(1!·1)) = 2λ` (`Finset.sum_range_one`, `abs_le`). Hence
   `m(e^λ − 1) ≤ 2mλ = 2m/M ≤ 2` (`m ≤ M`), so `∫ e^{λS} ≤ e²` (`Real.exp_le_exp`).
4. **`M^p ≤ 1 + m^p`:** if `m ≤ 1`, `M = 1` and `1^p = 1 ≤ 1 + m^p`; else `M = m`.
5. **Integrate.** `e^{λS}` is a.e.-measurable (sum of a.e.-measurable `X_i`: `Finset.aemeasurable_fun_sum`)
   and bounded by `e^{#s}`, so integrable. Then
   `∫⁻ ofReal(S^p) ≤ ∫⁻ ofReal(M^p (1+L!) e^{λS})` (`lintegral_mono`, `ENNReal.ofReal_le_ofReal`, step 1)
   `= ofReal(M^p (1+L!) ∫ e^{λS})` (`ofReal_integral_eq_lintegral_ofReal` (integrable, `≥ 0`) read backwards,
   `integral_const_mul`) `≤ ofReal((1+L!) e² (1 + m^p))` (steps 3, 4, `ENNReal.ofReal_le_ofReal`, `gcongr`).

(~70 lines.)

---

## 3. The counts of the random sequence

### 3.1 `finite_setOf_mem_dyadicAnnulus`

If `(r n : ℂ) ∈ dyadicAnnulus k` then `r n ≤ |r n| = ‖(r n : ℂ)‖ ≤ 1 − 2^{−k−1} < 1` (`le_abs_self`,
`Complex.norm_real`); so the set is contained in `{n | r n ≤ 1 − 2^{−k−1}}`, finite by `hfin`
(`Set.Finite.subset`). (No `hr0` needed.)

### 3.2 `annulusCount_eq_card`

`{n | (r n : ℂ) ∈ dyadicAnnulus k} = ↑F` (`Set.ext`, `hF`), then `Set.encard_coe_eq_coe_finsetCard` and the
cast `ℕ∞ → ℝ≥0∞` of a natural (`simp`, `ENat.toENNReal_coe`).

### 3.3 `dyadicCount_polarSeq_eq_card`

`{n | polarSeq r φ n ∈ dyadicRegion k j} = ↑(F.filter (φ · ∈ arcSet k j))`: by 1.4 (with `hr0 n`),
`polarSeq r φ n ∈ T_{kj} ↔ (r n : ℂ) ∈ dyadicAnnulus k ∧ φ n ∈ arcSet k j ↔ n ∈ F.filter …`
(`Finset.mem_filter`, `hF`). Then as in 3.2.

### 3.4 `aemeasurable_dyadicCount`

Let `F = (finite_setOf_mem_dyadicAnnulus hfin k).toFinset` (`Set.Finite.mem_toFinset`). By 3.3,
`n_{kj}(w) = ((F.filter (θ · w ∈ arcSet k j)).card : ℝ≥0∞) = Σ_{n∈F} (arcSet k j).indicator 1 (θ n w)`
(`Finset.card_filter`, `Nat.cast_sum`, `Set.indicator_apply`; all in `ℝ≥0∞`). Each summand is
`((measurable_one.indicator (measurableSet_arcSet k j)).comp_aemeasurable (hθ n))`;
`Finset.aemeasurable_fun_sum`.

### 3.5 `lintegral_dyadicCount_rpow_le` (`p ≥ 0`, `1 ≤ j ≤ 2^k`)

Put `g = (arcSet k j).indicator (fun _ ↦ (1 : ℝ)) : ℝ → ℝ` (measurable: `measurable_const.indicator
(measurableSet_arcSet k j)`) and `X n = g ∘ θ n`.
- `iIndepFun X P`: `hind.comp (fun _ ↦ g) (fun _ ↦ hg)` (`ProbabilityTheory.iIndepFun.comp`).
- `AEMeasurable (X n) P`: `hg.comp_aemeasurable (hunif n).aemeasurable`.
- `X n w ∈ {0, 1}`: `Set.indicator_apply`, `split_ifs`.
- `∫ X n dP = 2^{−k}` (reusing 1.6, so that 1.5 is the only place that computes volumes; rv5 F7):
  `∫ g (θ n w) dP = ∫ g d(P.map (θ n))` (`integral_map (hunif n).aemeasurable hg.aestronglyMeasurable`)
  `= (P.map (θ n) (arcSet k j)).toReal` (`integral_indicator_one (measurableSet_arcSet k j)`, `Measure.real`)
  `= (P (θ n ⁻¹' arcSet k j)).toReal` (`Measure.map_apply_of_aemeasurable (hunif n).aemeasurable
  (measurableSet_arcSet k j)`; no measurability of the preimage is needed)
  `= ((2:ℝ≥0∞)⁻¹ ^ k).toReal` (`measure_preimage_arcSet (hunif n) hj1 hjk`, 1.6) `= 2^{−k}`
  (`ENNReal.toReal_pow`, `ENNReal.toReal_inv`).
- `m = Σ_{n∈F} ∫ X n = #F · 2^{−k}` (`Finset.sum_const`, `nsmul_eq_mul`).
- `n_{kj}(w)^p = ofReal ((Σ_{n∈F} X n w)^p)`: 3.3 and `(card : ℝ≥0∞) = ofReal (card : ℝ)`
  (`ENNReal.ofReal_natCast`), `card(filter) = Σ_{n∈F} X n w` in `ℝ` (`Finset.natCast_card_filter`), and
  `ENNReal.ofReal_rpow_of_nonneg` (`p ≥ 0`, base `≥ 0`).
- Apply 2.3 with `s = F` and rewrite `ofReal(C (1 + m^p)) = ofReal C * (1 + ofReal m ^ p)`
  (`ENNReal.ofReal_mul`, `ENNReal.ofReal_add`, `ENNReal.ofReal_one`, `ENNReal.ofReal_rpow_of_nonneg`) and
  `ofReal (2^{−k} · #F) = (2:ℝ≥0∞)⁻¹ ^ k * #F` (`ENNReal.ofReal_mul`, `ENNReal.ofReal_natCast`, as in 1.6).

### 3.6a `lintegral_dyadicTerm_le` (one generation)

Write `C = ofReal ((1 + L!) e²)`, `N = (F.card : ℝ≥0∞)`, `Y(w) = 2^{−2k} Σ_{j ∈ Icc 1 (2^k)} n_{kj}(w)^p`.
1. Each `w ↦ n_{kj}(w)^p` is a.e.-measurable: by 3.3 with `hF`, `n_{kj}(w) = Σ_{n∈F} (arcSet k j).indicator 1 (θ n w)`
   (as in 3.4, using `(hunif n).aemeasurable`), then `AEMeasurable.pow_const`.
2. `∫⁻ Y = 2^{−2k} Σ_j ∫⁻ n_{kj}^p` (`lintegral_const_mul''` (a.e.-measurable integrand,
   `Finset.aemeasurable_fun_sum`) and `lintegral_finsetSum'`) `≤ 2^{−2k} · 2^k · C (1 + (2^{−k} N)^p)`
   (3.5 for each `j ∈ Icc 1 (2^k)`, `Finset.sum_le_sum`, `Finset.sum_const`, `Nat.card_Icc`:
   `#(Icc 1 (2^k)) = 2^k + 1 − 1 = 2^k`, `nsmul_eq_mul`).
3. `2^{−2k} · 2^k = 2^{−k}` in `ℝ≥0∞`: `(2⁻¹)^(2k) * 2^k = (2⁻¹)^k * ((2⁻¹)^k * 2^k)` (`pow_mul`/`two_mul`,
   `pow_add`) and `(2⁻¹)^k * 2^k = 1` (`ENNReal.inv_pow`, `ENNReal.inv_mul_cancel` with `2^k ≠ 0`, `2^k ≠ ∞`).
   And `2^{−k} (2^{−k} N)^p = ((2^{−k})^{p+1}) N^p`: `ENNReal.mul_rpow_of_nonneg _ _ hp`, then
   `ENNReal.rpow_add p 1 (h0 : (2⁻¹)^k ≠ 0) (htop : (2⁻¹)^k ≠ ⊤)` and `ENNReal.rpow_one`; `mul_add`, `mul_one`,
   `mul_comm`/`mul_assoc` to reach `C * (2^{−k} + (2^{−k})^{p+1} N^p)`.

### 3.6 `lintegral_dyadicSum_lt_top` (`p ≥ 0`)

Let `F_k = (finite_setOf_mem_dyadicAnnulus hfin k).toFinset` (`Set.Finite.mem_toFinset` gives `hF`),
`Y_k` the `k`-th term.
1. `∫⁻ Σ'_k Y_k = Σ'_k ∫⁻ Y_k` (`lintegral_tsum`; `AEMeasurable (Y_k)` from 3.4 (`aemeasurable_dyadicCount`
   with `hθ n = (hunif n).aemeasurable`), `AEMeasurable.pow_const`, `Finset.aemeasurable_fun_sum`,
   `AEMeasurable.const_mul`).
2. `Σ'_k ∫⁻ Y_k ≤ C (Σ'_k 2^{−k} + Σ'_k ((2⁻¹)^k)^{p+1} N_k^p)` (3.6a, `ENNReal.tsum_le_tsum`,
   `ENNReal.tsum_mul_left`, `ENNReal.tsum_add`); `Σ'_k (2⁻¹)^k = 2` (`ENNReal.tsum_geometric`,
   `ENNReal.one_sub_inv_two`, `inv_inv`); the second sum is `RadialCondition`'s sum after rewriting
   `annulusCount (fun n ↦ (r n : ℂ)) k = F_k.card` (3.2), hence `< ∞` by `h7`. `ENNReal.mul_lt_top`,
   `ENNReal.add_lt_top`, `ENNReal.ofReal_lt_top`.

### 3.7 `ae_dyadicCondition`

`DyadicCondition p (polarSeq r (θ · w))` is by definition `Σ'_k Y_k(w) < ∞`. `ae_lt_top'`
(`AEMeasurable` of `Σ'_k Y_k`: `AEMeasurable.tsum`) with `(lintegral_dyadicSum_lt_top …).ne`.

### 3.8 `polarSeq_mem_disc`, `finite_norm_polarSeq_le`

`‖polarSeq r φ n‖ = |r n|` (1.4's computation: `norm_mul`, `Complex.norm_real`,
`Complex.norm_exp_ofReal_mul_I`), so with `hr0`, `polarSeq r φ n ∈ ball 0 1 ↔ r n < 1` (`mem_ball_zero_iff`).
For the finiteness no `hr0` is needed: `|r n| ≤ s ⇒ r n ≤ s` (`le_abs_self`), so
`{n | ‖polarSeq r φ n‖ ≤ s} ⊆ {n | r n ≤ s}` (`Set.Finite.subset`).

---

## 4. `BrOC.theorem5_2`

By 3.7 (with
`zero_le_one.trans hp : 0 ≤ p`), `filter_upwards` with `w` such that
`DyadicCondition p (polarSeq r (θ · w))`. Apply `(theorem5_1_A hp (polarSeq r (θ · w))
(polarSeq_mem_disc hr0 hr1 _) (finite_norm_polarSeq_le hfin _)).2 hw`; the sequence is
definitionally `fun n ↦ (r n : ℂ) * exp (θ n w * I)` (`polarSeq` unfolds by `rfl`).

---

## 5. (7) is the exact condition on the radii

### 5.1 `radialCondition_congr_norm`

`dyadicAnnulus k` is defined through `‖z‖` only, so `{i | a i ∈ dyadicAnnulus k} = {i | b i ∈ dyadicAnnulus k}`
(`Set.ext`, `simp only [dyadicAnnulus, Set.mem_setOf_eq, h]`), hence `annulusCount a = annulusCount b`
(`funext`) and the sums agree.

### 5.2 `uniformAngle`, its instance, `iIndepFun_eval_infinitePi`, `isUniform_eval_infinitePi`

- Instance: `ProbabilityTheory.cond_isProbabilityMeasure_of_finite` with
  `volume (Icc 0 (2π)) = ofReal (2π) ≠ 0` (`Real.volume_Icc`, `ENNReal.ofReal_eq_zero`, `Real.pi_pos`) and
  `≠ ∞` (`ENNReal.ofReal_ne_top`).
- Independence: `ProbabilityTheory.iIndepFun_infinitePi (P := fun _ ↦ uniformAngle) (X := fun _ ↦ id)
  (fun _ ↦ measurable_id)`; the family is `fun i ω ↦ id (ω i)` (`rfl`).
- Uniformity: `IsUniform X s P μ` is `HasLaw X (cond μ s) P`; `HasLaw.aemeasurable` from
  `(measurable_pi_apply n).aemeasurable`, `HasLaw.map_eq` from
  `Measure.infinitePi_map_eval (fun _ ↦ uniformAngle) n` (`uniformAngle` unfolds to `cond volume (Icc …)`).

### 5.3 `exists_memA_of_radialCondition`

`P = Measure.infinitePi (fun _ : ℕ ↦ uniformAngle)`, `θ n ω = ω n`. `theorem5_2 P hp r hr0 hr1 hfin h7 θ
iIndepFun_eval_infinitePi isUniform_eval_infinitePi` gives `∀ᵐ ω ∂P, ∃ f, …`. `P ≠ 0` (probability measure:
`IsProbabilityMeasure.ne_zero`), so `(ae P).NeBot` (`ae_neBot.2`) and `Filter.Eventually.exists` gives
`ω` and `f`. Take `a n = (r n : ℂ) * exp (ω n * I)`; `‖a n‖ = r n` (3.8).

### 5.4 `radialCondition_iff_exists_memA`, `radialCondition_iff_exists_memB`

- (⇒, `𝒜_p`): 5.3.
- (⇒, `ℬ_p`): 5.3 and `hfA.memB` (M15's `BrOC.MemA.memB`).
- (⇐, both): from `MemA.memB` (if needed) and `MemB.memW hp` (M15) get `f ∈ 𝒲_p` with zero
  sequence `a`; `ha : ∀ n, a n ∈ disc` is `hf.2.2.1`; `hfin_a : ∀ s < 1, {n | ‖a n‖ ≤ s}.Finite` is
  `{n | ‖a n‖ ≤ s} = {n | r n ≤ s}` and `hfin` (or M15's `IsZeroSeqOf.finite_norm_le`). Then
  `(theorem5_1_W hp a ha hfin_a).1 ⟨f, hfW, hf⟩ : RadialCondition p a`, and
  `radialCondition_congr_norm` with `‖a n‖ = r n = |r n| = ‖(r n : ℂ)‖` (`hr0`, `Complex.norm_real`).

---

## 6. Lean statements (verbatim from `BrunaOrtegaCerda/Zeros/Random.lean`)

```lean
namespace BrOC

namespace RandomZeros

/-! ## The random sequence and the angular sets -/

/-- The sequence `n ↦ r_n e^{i φ_n}`. -/
def polarSeq (r φ : ℕ → ℝ) (n : ℕ) : ℂ :=
  (r n : ℂ) * exp (φ n * I)

/-- The angular part of the dyadic region `T_{kj}`: the reals `θ` whose representative modulo
`2π` in `(0, 2π]` lies in `((j − 1) 2^{1−k} π, j 2^{1−k} π]`. -/
def arcSet (k j : ℕ) : Set ℝ :=
  {θ | toIocMod Real.two_pi_pos 0 θ ∈
    Ioc (((j : ℝ) - 1) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi) ((j : ℝ) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi)}

/-- `toIocMod` is measurable (it is `b ↦ b + ⌊(a + p − b)/p⌋ p`). -/
theorem measurable_toIocMod {p : ℝ} (hp : 0 < p) (a : ℝ) : Measurable (toIocMod hp a)

theorem measurableSet_arcSet (k j : ℕ) : MeasurableSet (arcSet k j)

/-- For `ρ > 0`, the argument in `(0, 2π]` of `ρ e^{iθ}` is `θ` reduced modulo `2π` into
`(0, 2π]`. -/
theorem arg02pi_ofReal_mul_exp {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    arg02pi ((ρ : ℂ) * exp (θ * I)) = toIocMod Real.two_pi_pos 0 θ

/-- `ρ e^{iθ} ∈ T_{kj}` iff `ρ` is in the `k`-th annulus and `θ` in the `j`-th arc. -/
theorem ofReal_mul_exp_mem_dyadicRegion_iff {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) (k j : ℕ) :
    (ρ : ℂ) * exp (θ * I) ∈ dyadicRegion k j ↔ (ρ : ℂ) ∈ dyadicAnnulus k ∧ θ ∈ arcSet k j

/-- `|[0, 2π] ∩ arc_{kj}| = 2π · 2^{−k}` for `1 ≤ j ≤ 2^k` (the arc is `((j−1)h, jh]` up to the
point `0`, which is identified with `2π`). -/
theorem volume_Icc_inter_arcSet {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ 2 ^ k) :
    volume (Icc 0 (2 * Real.pi) ∩ arcSet k j) = ENNReal.ofReal (2 * Real.pi * (2 : ℝ)⁻¹ ^ k)

/-- **`P(θ ∈ arc_{kj}) = 2^{−k}` exactly** for `θ` uniform on `[0, 2π]`, `1 ≤ j ≤ 2^k`. -/
theorem measure_preimage_arcSet {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {θ : Ω' → ℝ}
    (hθ : MeasureTheory.pdf.IsUniform θ (Icc 0 (2 * Real.pi)) P) {k j : ℕ} (hj1 : 1 ≤ j)
    (hjk : j ≤ 2 ^ k) : P (θ ⁻¹' arcSet k j) = (2 : ℝ≥0∞)⁻¹ ^ k

/-! ## The moment bound -/

/-- `y^p ≤ (1 + ⌈p⌉!) e^y` for `y ≥ 0`, `p ≥ 0`. -/
theorem rpow_le_mul_exp {p : ℝ} (hp : 0 ≤ p) {y : ℝ} (hy : 0 ≤ y) :
    y ^ p ≤ (1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp y

/-- The moment generating function of a `{0, 1}`-valued random variable `X`:
`E e^{tX} = 1 + E X (e^t − 1) ≤ exp(E X (e^t − 1))`. -/
theorem mgf_le_of_zero_or_one {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    [IsProbabilityMeasure P] {X : Ω' → ℝ} (hX : AEMeasurable X P)
    (h01 : ∀ w, X w = 0 ∨ X w = 1) (t : ℝ) :
    mgf X P t ≤ Real.exp ((∫ w, X w ∂P) * (Real.exp t - 1))

/-- The moment generating function of a sum of independent `{0, 1}`-valued random variables:
`E e^{t Σ X_i} = Π E e^{t X_i} ≤ exp(m (e^t − 1))`, `m = Σ E X_i`. -/
theorem mgf_sum_le {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {ι : Type*}
    {X : ι → Ω' → ℝ} (hind : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (h01 : ∀ i w, X i w = 0 ∨ X i w = 1) (s : Finset ι) (t : ℝ) :
    mgf (fun w ↦ ∑ i ∈ s, X i w) P t ≤
      Real.exp ((∑ i ∈ s, ∫ w, X i w ∂P) * (Real.exp t - 1))

/-- **Moment bound for sums of independent indicators** (replaces "`E(n^p) ≲ Σ_{l=1}^p m^l`" of
p. 588, which is meaningless for non-integer `p`, NOTEBOOK N16-1): if `X_i` are independent
`{0, 1}`-valued random variables and `m = Σ_{i ∈ s} E X_i`, then for `p ≥ 0`
`E (Σ_{i ∈ s} X_i)^p ≤ (1 + ⌈p⌉!) e² (1 + m^p)`. -/
theorem lintegral_rpow_sum_le {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {p : ℝ}
    (hp : 0 ≤ p) {ι : Type*} {X : ι → Ω' → ℝ} (hind : iIndepFun X P)
    (hmeas : ∀ i, AEMeasurable (X i) P) (h01 : ∀ i w, X i w = 0 ∨ X i w = 1) (s : Finset ι) :
    ∫⁻ w, ENNReal.ofReal ((∑ i ∈ s, X i w) ^ p) ∂P ≤
      ENNReal.ofReal ((1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp 2 *
        (1 + (∑ i ∈ s, ∫ w, X i w ∂P) ^ p))

/-! ## The dyadic counts of the random sequence -/

/-- The indices whose radius lies in a fixed dyadic annulus form a finite set. -/
theorem finite_setOf_mem_dyadicAnnulus {r : ℕ → ℝ} (hfin : ∀ s < 1, {n | r n ≤ s}.Finite)
    (k : ℕ) : {n | (r n : ℂ) ∈ dyadicAnnulus k}.Finite

/-- `N_k` of the radii is the cardinality of the index set of the `k`-th annulus. -/
theorem annulusCount_eq_card {r : ℕ → ℝ} {k : ℕ} {F : Finset ℕ}
    (hF : ∀ n, n ∈ F ↔ (r n : ℂ) ∈ dyadicAnnulus k) :
    annulusCount (fun n ↦ (r n : ℂ)) k = (F.card : ℝ≥0∞)

open Classical in
/-- `n_{kj}` of `r_n e^{iφ_n}` counts the indices of the `k`-th annulus whose angle lies in the
`j`-th arc. -/
theorem dyadicCount_polarSeq_eq_card {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) {k : ℕ} {F : Finset ℕ}
    (hF : ∀ n, n ∈ F ↔ (r n : ℂ) ∈ dyadicAnnulus k) (φ : ℕ → ℝ) (j : ℕ) :
    dyadicCount (polarSeq r φ) k j = ((F.filter fun n ↦ φ n ∈ arcSet k j).card : ℝ≥0∞)

/-- `w ↦ n_{kj}(w)` is a.e.-measurable. -/
theorem aemeasurable_dyadicCount {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {r : ℕ → ℝ}
    (hr0 : ∀ n, 0 ≤ r n) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite) {θ : ℕ → Ω' → ℝ}
    (hθ : ∀ n, AEMeasurable (θ n) P) (k j : ℕ) :
    AEMeasurable (fun w ↦ dyadicCount (polarSeq r fun n ↦ θ n w) k j) P

/-- **`E n_{kj}^p ≤ C_p (1 + (2^{−k} N_k)^p)`** (`n_{kj}` has law `B(N_k, 2^{−k})`, p. 588). -/
theorem lintegral_dyadicCount_rpow_le {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {p : ℝ}
    (hp : 0 ≤ p) {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) {θ : ℕ → Ω' → ℝ} (hind : iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) {k j : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ 2 ^ k) {F : Finset ℕ}
    (hF : ∀ n, n ∈ F ↔ (r n : ℂ) ∈ dyadicAnnulus k) :
    ∫⁻ w, dyadicCount (polarSeq r fun n ↦ θ n w) k j ^ p ∂P ≤
      ENNReal.ofReal ((1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp 2) *
        (1 + ((2 : ℝ≥0∞)⁻¹ ^ k * F.card) ^ p)

/-- One generation: `E[2^{−2k} Σ_j n_{kj}^p] ≤ C_p (2^{−k} + 2^{−(p+1)k} N_k^p)`. -/
theorem lintegral_dyadicTerm_le {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {p : ℝ}
    (hp : 0 ≤ p) {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) {θ : ℕ → Ω' → ℝ} (hind : iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) (k : ℕ)
    {F : Finset ℕ} (hF : ∀ n, n ∈ F ↔ (r n : ℂ) ∈ dyadicAnnulus k) :
    ∫⁻ w, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount (polarSeq r fun n ↦ θ n w) k j ^ p ∂P ≤
      ENNReal.ofReal ((1 + ((⌈p⌉₊).factorial : ℝ)) * Real.exp 2) *
        ((2 : ℝ≥0∞)⁻¹ ^ k + ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p + 1) * (F.card : ℝ≥0∞) ^ p)

/-- **`E X < ∞`** for `X(w) = Σ_k 2^{−2k} Σ_j n_{kj}(w)^p` (proof of Theorem 5.2, p. 588). -/
theorem lintegral_dyadicSum_lt_top {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {p : ℝ}
    (hp : 0 ≤ p) {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite)
    (h7 : RadialCondition p (fun n ↦ (r n : ℂ))) {θ : ℕ → Ω' → ℝ} (hind : iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) :
    ∫⁻ w, ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
      ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount (polarSeq r fun n ↦ θ n w) k j ^ p ∂P < ∞

/-- Almost surely the random sequence satisfies the dyadic condition (6). -/
theorem ae_dyadicCondition {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {p : ℝ}
    (hp : 0 ≤ p) {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite)
    (h7 : RadialCondition p (fun n ↦ (r n : ℂ))) {θ : ℕ → Ω' → ℝ} (hind : iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) :
    ∀ᵐ w ∂P, DyadicCondition p (polarSeq r fun n ↦ θ n w)

/-- The random sequence lies in `𝔻`. -/
theorem polarSeq_mem_disc {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1) (φ : ℕ → ℝ)
    (n : ℕ) : polarSeq r φ n ∈ disc

/-- The random sequence has no accumulation point in `𝔻` (hypothesis `hfin` of
`theorem5_1_A`). -/
theorem finite_norm_polarSeq_le {r : ℕ → ℝ} (hfin : ∀ s < 1, {n | r n ≤ s}.Finite)
    (φ : ℕ → ℝ) :
    ∀ s < 1, {n | ‖polarSeq r φ n‖ ≤ s}.Finite

end RandomZeros

open RandomZeros in
/-- **Theorem 5.2** (p. 588). Let `r_n ∈ [0, 1)` be radii with no accumulation point in `[0, 1)`
satisfying (7), and let `θ_n` be independent random variables, uniformly distributed on
`[0, 2π]`. Then almost surely `Z(w) = (r_n e^{iθ_n(w)})_n` is the zero sequence of a function of
`𝒜_p(𝔻)`.  (The paper's "increasing" is not needed.  No `[IsProbabilityMeasure P]` is assumed:
it follows from `hind`.) -/
theorem theorem5_2 {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω')
    {p : ℝ} (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hfin : ∀ s < 1, {n | r n ≤ s}.Finite) (h7 : RadialCondition p (fun n ↦ (r n : ℂ)))
    (θ : ℕ → Ω' → ℝ) (hind : ProbabilityTheory.iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) :
    ∀ᵐ w ∂P, ∃ f : ℂ → ℂ, MemA p f ∧
      IsZeroSeqOf f (fun n ↦ (r n : ℂ) * Complex.exp (θ n w * Complex.I))

/-! ## (7) is the exact condition on the radii (end of §5.1, p. 588) -/

namespace RandomZeros

/-- (7) only depends on the moduli of the points. -/
theorem radialCondition_congr_norm {ι : Type*} {p : ℝ} {a b : ι → ℂ}
    (h : ∀ i, ‖a i‖ = ‖b i‖) : RadialCondition p a ↔ RadialCondition p b

/-- The uniform probability on `[0, 2π]`. -/
def uniformAngle : Measure ℝ :=
  ProbabilityTheory.cond volume (Icc 0 (2 * Real.pi))

instance isProbabilityMeasure_uniformAngle : IsProbabilityMeasure uniformAngle

/-- The coordinates of `(ℕ → ℝ, ⊗ uniformAngle)` are independent. -/
theorem iIndepFun_eval_infinitePi :
    iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) (Measure.infinitePi fun _ : ℕ ↦ uniformAngle)

/-- The coordinates of `(ℕ → ℝ, ⊗ uniformAngle)` are uniform on `[0, 2π]`. -/
theorem isUniform_eval_infinitePi (n : ℕ) :
    MeasureTheory.pdf.IsUniform (fun ω : ℕ → ℝ ↦ ω n) (Icc 0 (2 * Real.pi))
      (Measure.infinitePi fun _ : ℕ ↦ uniformAngle)

/-- Sufficiency of (7) for the radii, from `theorem5_2` on the product space. -/
theorem exists_memA_of_radialCondition {p : ℝ} (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n)
    (hr1 : ∀ n, r n < 1) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite)
    (h7 : RadialCondition p (fun n ↦ (r n : ℂ))) :
    ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ = r n) ∧ ∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a

end RandomZeros

/-- **(7) is the necessary and sufficient condition on the radii for `𝒜_p`** (p. 588): there are
points `a_n` with `|a_n| = r_n` forming the zero sequence of some `f ∈ 𝒜_p(𝔻)` iff the radii
satisfy (7). -/
theorem radialCondition_iff_exists_memA {p : ℝ} (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n)
    (hr1 : ∀ n, r n < 1) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite) :
    RadialCondition p (fun n ↦ (r n : ℂ)) ↔
      ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ = r n) ∧ ∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a

/-- **(7) is the necessary and sufficient condition on the radii for `ℬ_p`** (p. 588). -/
theorem radialCondition_iff_exists_memB {p : ℝ} (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n)
    (hr1 : ∀ n, r n < 1) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite) :
    RadialCondition p (fun n ↦ (r n : ℂ)) ↔
      ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ = r n) ∧ ∃ f : ℂ → ℂ, MemB p f ∧ IsZeroSeqOf f a

end BrOC
```

---

## 7. NOTEBOOK candidates

- **N16-1 (E, = SOURCE_DIFFERENCES E-14).** p. 588, TeX ll. 1029–1034. Printed:
  `E(n_{kj}^p) ≲ Σ_{l=1}^p (2^{−k}N_k)^l` and `E(X) ≲ Σ_k Σ_j Σ_{l=1}^p (2^{−k})^{l+1} N_k^l ≃ Σ_{l=1}^p ∫_0^1
  N(r)^l (1−r)^l dr ≲ ∫_0^1 N(r)^p (1−r)^p dr`. (i) For real `p ≥ 1`, `Σ_{l=1}^p` is meaningless.
  (ii) `2^{−2k} (2^{−k}N_k)^l = (2^{−k})^{l+2} N_k^l`; the exponent `l+1` is only right after summing over
  the `2^k` values of `j`, while the sum over `j` is still written. (iii) `Σ_l ∫ (N(1−r))^l ≲ ∫ (N(1−r))^p`
  needs a `+1` (or `+∫N(1−r)`). Correction used here: `E n^p ≤ (1 + ⌈p⌉!) e² (1 + m^p)`, `m = E n`
  (exponential moments at `t = 1/max(1, m)`), hence `E X ≤ C_p (2 + Σ_k 2^{−(p+1)k} N_k^p)`. Checked by the
  proof in §2 (each step elementary). (The binomial `B(N_k, 2^{−k})` is exact: §1.) Note (rv5): this
  correction **differs** from E-14's `E n^p ≤ C_p(m + m^p)` (by Lyapunov interpolation); both suffice, the
  formal one because `Σ_k 2^{−2k}·2^k = Σ_k 2^{−k} < ∞` absorbs the constant `1`.
- **N16-2 (D).** The paper's `θ_n` are "uniformly distributed in `[0, 2π]`" and `T_{kj}` uses angles in
  `((j−1)2^{1−k}π, j2^{1−k}π]`. With `arg02pi ∈ (0, 2π]` (Defs) the point `θ = 0` is sent to `2π` (last arc);
  `P(θ_n ∈ arc_{kj}) = 2^{−k}` exactly (§1.5–1.6). Formalization detail, no change of content.
- **N16-3 (S).** Theorem 5.2 does not need "increasing" radii (p. 588, TeX l. 1007: "a fixed increasing
  sequence of radii"); only `0 ≤ r_n < 1` and no accumulation in `[0, 1)` (the latter is needed: the
  origin is in no dyadic region, so `r ≡ 0` satisfies (7)).
- **N16-4 (withdrawn; rv5 F3).** No divergence: the paper's `P` is a probability and the pinned
  `theorem5_2` (README §5) has no `[IsProbabilityMeasure P]`, which follows from `iIndepFun θ P`. Kept only
  as a remark in the docstring of `theorem5_2`.
- **N16-5 (S).** The claim at the end of §5.1 ("(7) is the necessary and sufficient condition on the radii
  … for `𝒜_p` (or `ℬ_p`)") is stated as two iffs; its sufficiency part is a corollary of Theorem 5.2
  (proved via an explicit probability space, `Measure.infinitePi`), which the paper announces with "Next we
  will make this even more precise". The paper's own route is deterministic ("only in this case (6), (7) are
  the same": spread the points of each annulus evenly in angle, so that `n_{kj} ≤ 2^{−k}N_k + 1`); the
  formalization takes the shorter route through Theorem 5.2 on `⊗ Unif[0, 2π]` (rv5).

## 8. Requests

None open. The M15 interface is provided as requested, in namespace `BrOC` (dot notation checked):
`theorem5_1_A`, `theorem5_1_W` (pinned), `MemA.memB`, `MemB.memW (hp : 1 ≤ p)`, `IsZeroSeqOf.finite_norm_le`;
`Random.lean` imports `Zeros/Theorem51.lean`. README §5 already pins `theorem5_2` without
`[IsProbabilityMeasure P]` and lists `radialCondition_iff_exists_memA/B` among the main results (done).
