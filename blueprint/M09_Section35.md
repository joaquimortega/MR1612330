# M09 — §3.4 (d) ⇒ (a) for `p = 1`, §3.5 (b) ⇒ (a), Theorem 3.1, the remark after Theorem 3.4

**Paper pages.** Theorem 3.1 (p. 574, TeX l. 196–223); §3.4, first paragraph (p. 577, l. 356–364);
§3.5 (pp. 579–580, l. 448–538); the remark after the proof of Theorem 3.4 (p. 581, l. 570–572).

**Lean files** (both **plain**: they import M08's `Theorem34.lean`, which is plain because of the
Schur test, see M08 Requests 1).
- `BrunaOrtegaCerda/Section35.lean`: `section34`; the cut-off `unitCut`; the approximate solution
  `approxSol` and remainder `approxRem` (kernels `approxKernel`, `remKernel`); the function `Ψ`
  (`logPotential`, kernel `logKernel`); the weak identity `ΔK(μ) = μ + R(μ)`; pointwise bounds; the
  Hölder–Fubini argument (`n = 2`) and its converse; `section35`.
- `BrunaOrtegaCerda/Theorem31.lean`: transfer lemmas to `μ|_Ω`; `theorem3_1`, `theorem3_1_one`
  (pinned, README §5); `remark3_4`. **It does not yet import M06 (`Section32.lean`) and M07
  (`Section33.lean`)**, which are not in this tree; the proofs are `sorry` and the assembly is
  described in §10 below.

**Depends on.**
- M00: `localPotential`, `localMaximal`, `bdist`, `IsC2Domain`, `IsTestFunction`, `IsWeakLaplacian`,
  `IsRadonOn`; `Basic.lean`: `IsRadonOn.sigmaFinite`, `measurable_localPotential`.
- M01: `radialCut`, `contDiff_radialCut`, `radialCut_of_le`, `radialCut_of_ge`, `radialCut_nonneg`,
  `radialCut_le_one`, `fundSol`, `fundSol_of_finrank_eq_two`, `fundSol_sub_comm`, `contDiffOn_fundSol`,
  `laplacian_fundSol`, `locallyIntegrable_fundSol`, `norm_fderiv_fundSol`,
  `integral_fundSol_mul_laplacian`, `sphereArea`, `sphereArea_of_finrank_eq_two`, `volume_real_ball_eq`,
  `laplacian_comp_sub_right`, `laplacian_comp_smul`, `laplacian_mul`, `contDiff_laplacian`,
  `laplacian_eq_zero_of_notMem_tsupport`, `integral_mul_laplacian_eq`, `lintegral_ball_log_rpow`.
- M02: `IsTestFunction.contDiff`, `.hasCompactSupport`, `.tsupport_subset`, `.integrable`,
  `.laplacian`, `integrable_mul_of_locallyIntegrableOn`.
- M05: `bdist_pos`, `bdist_nonneg`, `bdist_le_bdist_add_dist`, `bdist_eq_zero_of_notMem`,
  `bdist_le_diam`, `measurable_bdist`, `continuous_bdist`, `ball_subset_of_le_one`,
  `ball_subset_ball_of_dist_lt`, `setOf_dist_lt_subset_ball`, `isCompact_setOf_le_bdist`,
  `setOf_le_bdist_subset`, `exists_pos_le_of_isCompact`, `IsC2Domain.isOpen`, `.isBounded`, `.ne_univ`.
- M06 (for `Theorem31.lean` only; expected signatures in §12): `lintegral_localMaximal_rpow_le_localPotential`,
  `lintegral_localPotential_rpow_lt_top_of_localMaximal`, `section32_one`.
- M07 (for `Theorem31.lean` only): `section33`.
- M08: `IsC2Domain.exists_isReflection`, `measurable_fundSol`, `IsReflection.integrable_solMeasure`,
  `IsReflection.isWeakLaplacian_solMeasure`, `exists_solution_of_memLp`.
- Mathlib (main): `contDiff_norm_sq`, `laplacian_congr_nhds`, `Filter.EventuallyEq.fderiv_eq`,
  `Continuous.bounded_above_of_compact_support`, `HasCompactSupport.intro`, `isClosed_diagonal`,
  `Measurable.ite`, `Real.measurable_log`, `measurable_fderiv`, `Measure.restrict_apply`,
  `Measure.restrict_restrict`, `Measure.restrict_le_self`, `lintegral_lintegral_swap`,
  `Measurable.lintegral_prod_right'`, `integral_integral_swap`, `StronglyMeasurable.integral_prod_right`,
  `eNorm_integral_le_lintegral_eNorm`, `ENNReal.lintegral_mul_le_Lp_mul_Lq`,
  `Real.HolderConjugate.conjExponent`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_add_of_nonneg`,
  `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_mul`, `ENNReal.ofReal_rpow_of_pos`,
  `ENNReal.ofReal_rpow_of_nonneg`, `setLIntegral_eq_of_support_subset`, `setLIntegral_congr_fun`,
  `setLIntegral_mono'`, `lintegral_const_mul'`, `setIntegral_eq_integral_of_forall_compl_eq_zero`,
  `setIntegral_congr_fun`, `eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top`, `memLp_one_iff_integrable`,
  `MemLp.integrable`, `MemLp.sub`, `isFiniteMeasure_restrict`, `IntegrableOn.locallyIntegrableOn`,
  `Integrable.comp_sub_right`, `Continuous.integrable_of_hasCompactSupport`, `Real.log_div`,
  `Real.log_nonpos`, `List.TFAE` (`tfae_have`, `tfae_finish`).

**Provides.** `section34`, `section35`, **`theorem3_1`**, **`theorem3_1_one`**, `remark3_4`; for M14/M15
also `unitCut` (+ lemmas), `localPotential_eq_measure_ball`, `lintegral_rpow_le_measure_rpow_mul`,
`sigmaFinite_restrict_of_lt_top`, and the transfer lemmas `localPotential_restrict_of_le_one`,
`localMaximal_restrict_of_le_one`, `lintegral_bdist_sq_restrict`.

**Notation.** As in M08: `n = finrank ℝ E ≥ 2`, `σ = sphereArea E`, `c_n = ((n − 2)σ)⁻¹` (`n ≥ 3`),
`δ = bdist Ω`, `Γ = fundSol`, `T_λμ = localPotential Ω λ μ`, `μ*_λ = localMaximal Ω λ μ`,
`ψ = unitCut`, `s = s(y) = τδ(y)`, `ψ_s(w) = ψ(s⁻¹w)`, `Γ_s = fundSolLoc s`,
`J(λ) := ∫_Ω μ(B(y, λδ(y)))^{p−1} δ(y)² dμ(y)` (the integral of the remark), `hμ` = "μ is finite on
the compact subsets of `Ω`".

---

## 0. Overview and differences from the paper

- **§3.4, (d) ⇒ (a), `p = 1`.** `u = S μ` (M08), with `‖u‖₁ ≤ C ∫ δ² dμ`. No Hahn–Banach/Riesz.
- **§3.5, (b) ⇒ (a).** The paper's approximate solution `K(μ)(x) = ∫ Φ((x − y)/(τδ(x))) K(x, y) dμ(y)`
  has its cut-off at the scale `τδ(x)` of the *output* variable, so `ΔK(μ)` involves `∇δ` and `D²δ`
  (`δ` is only Lipschitz); for `n = 2` it uses a correction `H(x, y)` that is only sketched. We use
  (README §2.7)
  `K(μ)(x) = ∫_Ω ψ((x − y)/(τδ(y))) Γ_{τδ(y)}(x − y) dμ(y)`,
  `Γ_s = Γ − [n = 2] log s/2π` (for `n = 2`: `Γ_s(w) = log(|w|/s)/2π`). For fixed `y`, `x ↦ ψ_s(x − y)
  Γ_s(x − y)` is an explicit function with `Δ_x = δ_y + r(·, y)`, `r` smooth and supported in
  `s/2 ≤ |x − y| ≤ s`; `R(μ)(x) = ∫_Ω r(x, y) dμ(y)`.
- **Bounds.** `τ/(1 − τ) < λ` gives `supp ⊆ {|x − y| < λδ(x)}`; then `|K(μ)| ≤ c_n T_λμ` (`n ≥ 3`),
  `δ²|R(μ)| ≲ T_λμ` (all `n`), `|K(μ)| ≤ Ψ/2π` (`n = 2`), and the Hölder–Fubini argument of p. 580
  works verbatim with the paper's constants `ε = 2τ/(1 − τ)`, `2ε/(1 − ε) = λ` (with the cut-off at
  `τδ(y)` the paper's set `E` becomes exactly `B(y, τδ(y))`).
- **Conclusion** `u = K(μ) − S(R(μ))` (`S` from M08, replacing the second duality argument of p. 580),
  valid for `1 ≤ p < ∞`.
- **Theorem 3.1** is assembled from M06 ((b) ⇒ (c); (c) ⇒ (b) via Lemma 3.2; `p = 1`), M07 ((a) ⇒ (b)
  for all `λ`), `section35` and `section34`, after restricting `μ` to `Ω` (statements only see
  `μ|_Ω`; M06 assumes `[SFinite μ]`).
- **The remark** is proved in its strongest form: for `n = 2` and every `λ ∈ (0, 1)`,
  `T_λμ ∈ L^p(Ω) ⟺ J(λ) < ∞`.

---

## 1. `section34`

`Nontrivial E` from `hn`; `obtain ⟨R₁, z, hz⟩ := hΩ.exists_isReflection`; `C` from
`hz.integrable_solMeasure hn hΩ`. Given `μ` with `∫⁻ ofReal(δ²) dμ < ∞`: `u := solMeasure Ω R₁ z μ`;
`MemLp u 1` from `Integrable` (`memLp_one_iff_integrable`), `IsWeakLaplacian` from
`hz.isWeakLaplacian_solMeasure`, the bound from `integrable_solMeasure`. ∎

## 2. The cut-off `unitCut` (`ψ(w) = radialCut(‖w‖²)`)

- `contDiff_unitCut`: `contDiff_radialCut.comp (contDiff_norm_sq ℝ)`.
- `unitCut_eq_one`: `‖w‖ ≤ 1/2 ⇒ ‖w‖² ≤ 1/4` (`pow_le_pow_left₀`), `radialCut_of_le`.
- `unitCut_eq_zero`: `1 ≤ ‖w‖ ⇒ 1 ≤ ‖w‖²` (`one_le_pow₀`), `radialCut_of_ge`.
- `unitCut_mem_Icc`: `radialCut_nonneg`, `radialCut_le_one`.
- `gradient_unitCut_eq_zero`, `laplacian_unitCut_eq_zero`: if `‖w‖ < 1/2`, `ψ = 1` on the open set
  `ball 0 (1/2) ∋ w`; if `‖w‖ > 1`, `ψ = 0` on the open set `{‖·‖ > 1}` (`isOpen_lt`). So `ψ` is
  locally constant at `w`: `fderiv ℝ ψ w = 0` (`Filter.EventuallyEq.fderiv_eq`, `fderiv_const`), hence
  `gradient ψ w = (toDual ℝ E).symm 0 = 0`; and `Δψ w = Δ(const) w = 0` (`laplacian_congr_nhds`;
  `Δ` of a constant is `0`, e.g. `laplacian_eq_iteratedFDeriv_orthonormalBasis` and
  `iteratedFDeriv_const_of_ne`).
- `exists_unitCut_bound`: `gradient ψ` is continuous (`contDiff_unitCut.continuous_fderiv`, composed
  with the isometry `(toDual ℝ E).symm`), `Δψ` is continuous (M01 `contDiff_laplacian` with `k = 0`);
  both vanish off `closedBall 0 1` (previous item), so they have compact support
  (`HasCompactSupport.intro (isCompact_closedBall 0 1)`) and are bounded
  (`Continuous.bounded_above_of_compact_support`). `C := max` of the two bounds.

## 3. Definitions, measurability, `σ`-finiteness

`fundSolLoc s w = Γ(w) − [n = 2] log s/2π`; `approxKernel Ω τ x y = ψ(s⁻¹(x − y)) Γ_s(x − y)`;
`remKernel Ω τ x y = 2s⁻¹⟪∇ψ(s⁻¹(x − y)), ∇Γ(x − y)⟫ + s⁻² Δψ(s⁻¹(x − y)) Γ_s(x − y)` (`s = τδ(y)`);
`approxSol Ω τ μ x = ∫_Ω approxKernel Ω τ x y dμ(y)`, `approxRem Ω τ μ x = ∫_Ω remKernel Ω τ x y dμ(y)`;
`logKernel Ω τ x y = ∞` if `x = y`, else `ofReal(log(s/|x − y|))` (`= 0` when `|x − y| ≥ s`);
`logPotential Ω τ μ x = ∫⁻_Ω logKernel Ω τ x y dμ(y)` (the paper's `Ψ`, cut-off at `τδ(y)`; the value
`∞` on the diagonal makes `|K(μ)| ≤ Ψ/2π` hold also at atoms of `μ`).

- `localPotential_eq_measure_ball` (`n = 2`): `edist x y ^ (2 − 2 : ℝ) = 1` (`ENNReal.rpow_zero`), and
  `∫⁻ y in B, 1 ∂μ = μ B` (`setLIntegral_one`).
- `measurable_approxKernel`, `measurable_remKernel`: on `E × E`, `p ↦ s(p.2) = τδ(p.2)` is continuous,
  `s⁻¹` measurable (`Measurable.inv`), `s⁻¹ • (p.1 − p.2)` measurable; `ψ`, `gradient ψ`, `Δψ` are
  continuous (§2); `Γ` measurable (M08 `measurable_fundSol`); `gradient Γ = (toDual ℝ E).symm ∘ fderiv ℝ Γ`
  measurable (`measurable_fderiv` and continuity of the linear isometry); `Real.measurable_log`;
  `Measurable.inner`, `.mul`, `.add`, `.sub`.
- `measurable_logKernel`: `Measurable.ite isClosed_diagonal.measurableSet measurable_const _` with
  `ENNReal.measurable_ofReal.comp (Real.measurable_log.comp (... .div measurable_dist))`.
- `sigmaFinite_restrict_of_lt_top`: `IsRadonOn Ω (μ.restrict Ω)` (`measure_compl`:
  `Measure.restrict_apply hΩo.measurableSet.compl`, `compl_inter_self`; `lt_top_of_isCompact`:
  `(Measure.restrict_le_self : μ.restrict Ω ≤ μ) K` and `hμ`), then M00 `IsRadonOn.sigmaFinite _ hΩo`.

## 4. Supports and the Laplacian of the kernel (fixed `y` with `s = τδ(y) > 0`)

- `approxKernel_eq_zero` (`s ≤ |x − y|`): `‖s⁻¹ • (x − y)‖ = s⁻¹‖x − y‖ ≥ 1` (`norm_smul`), `unitCut_eq_zero`.
- `remKernel_eq_zero` (`|x − y| < s/2` or `> s`): `‖s⁻¹(x − y)‖ < 1/2` or `> 1`, so `∇ψ`, `Δψ` vanish
  there (§2); both terms are `0` (`inner_zero_left`).
- `contDiff_approxKernel_compl`: `F(x) := (1 − ψ_s(x − y)) Γ_s(x − y)`. By `contDiff_iff_contDiffAt`:
  at `x ≠ y`, `F` is a product of `C^∞` functions near `x` (`contDiffOn_fundSol` at `x − y ≠ 0` minus a
  constant; `contDiff_unitCut` composed with an affine map); at `x = y`, `F = 0` on `ball y (s/2)`
  (there `ψ_s = 1`), so `F =ᶠ[𝓝 y] 0` (`contDiffAt_const.congr_of_eventuallyEq`).
- `laplacian_approxKernel_compl`: at `x = y`, `ΔF(y) = 0` (`laplacian_congr_nhds`) and
  `remKernel y y = 0` (`remKernel_eq_zero`, `0 < s/2`). At `x ≠ y`, write `F = f g` with
  `f x' = 1 − ψ(s⁻¹ • (x' − y))`, `g x' = Γ_s(x' − y)`; M01 `laplacian_mul`:
  `ΔF(x) = f(x)Δg(x) + 2⟪∇f(x), ∇g(x)⟫ + g(x)Δf(x)`, with
  - `Δg(x) = ΔΓ_s(x − y) = ΔΓ(x − y) = 0` (`laplacian_comp_sub_right`, `ContDiffAt.laplacian_sub` with a
    constant, `laplacian_fundSol`);
  - `∇g(x) = ∇Γ(x − y)` (`fderiv_sub_const`, `fderiv_comp_sub`);
  - `∇f(x) = −s⁻¹ ∇ψ(s⁻¹(x − y))` (chain rule: `fderiv` of `x' ↦ ψ(s⁻¹ • (x' − y))` at `x` is
    `s⁻¹ • fderiv ℝ ψ (s⁻¹(x − y))`; `gradient` is linear in the derivative);
  - `Δf(x) = −s⁻² Δψ(s⁻¹(x − y))` (`laplacian_comp_smul`, `laplacian_comp_sub_right`, `Δ(1 − h) = −Δh`).
  Hence `ΔF(x) = −2s⁻¹⟪∇ψ(·), ∇Γ(x − y)⟫ − s⁻²Δψ(·)Γ_s(x − y) = −remKernel x y`
  (`real_inner_smul_left`, `inner_neg_left`).
- `integral_approxKernel_mul_laplacian` (`[Nontrivial E]`, `Φ ∈ C²_c(E)`): for all `x`,
  `approxKernel x y = Γ_s(x − y) − F(x)`. Then `∫ approxKernel · ΔΦ = ∫ Γ_s(x − y)ΔΦ(x) dx − ∫ F ΔΦ`
  (`integral_sub`; integrability: `x ↦ Γ(x − y)ΔΦ(x)` as in M08 §1.5 with `Integrable.comp_sub_right`,
  the constant times `ΔΦ`, and `F ΔΦ` continuous with compact support).
  - `∫ Γ(x − y) ΔΦ(x) dx = ∫ Γ(y − x) ΔΦ(x) dx = Φ(y)` (`fundSol_sub_comm`,
    `integral_fundSol_mul_laplacian` at `y`); `∫ ΔΦ = 0` (M01 `integral_mul_laplacian_eq` with `U = univ`,
    `f = 1`, `Δ 1 = 0`).
  - `∫ F ΔΦ = ∫ ΔF Φ = −∫ remKernel(·, y) Φ` (M01 `integral_mul_laplacian_eq`, `U = univ`, previous items).
  So `∫ approxKernel · ΔΦ = Φ(y) + ∫ remKernel(x, y) Φ(x) dx`. ∎

## 5. `integral_approxSol_mul_laplacian` (`ΔK(μ) = μ + R(μ)` weakly)

Hypotheses `[Nontrivial E]`, `hΩ`, `hμ`, `τ > 0`, `Φ` test on `Ω`. `ν := μ.restrict Ω` is `σ`-finite (§3).
1. **Localization.** `K := tsupport Φ` (compact, `⊆ Ω`); `m > 0` with `m ≤ δ` on `K`
   (M05 `exists_pos_le_of_isCompact`, `continuous_bdist`, `bdist_pos`; works for `K = ∅`);
   `L := {y | m/(1 + τ) ≤ δ(y)}` compact `⊆ Ω` (`isCompact_setOf_le_bdist hΩ.isBounded`,
   `setOf_le_bdist_subset`), `μ L < ∞` (`hμ`). If `y ∈ Ω`, `x ∈ K` and `|x − y| ≤ τδ(y)` then
   `m ≤ δ(x) ≤ (1 + τ)δ(y)`, so `y ∈ L`. Hence for `y ∈ Ω \ L` and all `x`:
   `approxKernel(x, y) ΔΦ(x) = 0` and `remKernel(x, y) Φ(x) = 0` (§4 supports, `ΔΦ = Φ = 0` off `K`,
   M01 `laplacian_eq_zero_of_notMem_tsupport`).
2. **Uniform bounds for `y ∈ L`.** `s(y) ∈ [τm/(1+τ), τD]`, `D := diam Ω` (`bdist_le_diam`). With
   `M_Φ := sup |ΔΦ|`, `M₀ := sup |Φ|`: `∫ |approxKernel(x, y) ΔΦ(x)| dx ≤ M_Φ (∫_{B(0, τD)} |Γ| +
   ℓ · vol(B(0, τD))) =: A₁`, `ℓ := max(|log(τm/(1+τ))|, |log(τD)|)/2π` (translation invariance;
   `locallyIntegrable_fundSol`); and, by 6.1 (`remKernel(·, y) = 0` off `B̄(y, s)`),
   `∫ |remKernel(x, y) Φ(x)| dx ≤ M₀ C_r s^{−2} ∫_{B(y, 2s)} |x − y|^{2−n} dx ≤
   M₀ C_r (τm/(1+τ))^{−2} ∫_{B(0, 2τD)} ‖w‖^{2−n} dw =: A₂` (translation invariance,
   `lintegral_ball_edist_rpow`).
3. **Fubini for `K(μ)`.** `G(x, y) := approxKernel(x, y) ΔΦ(x)` is integrable on `volume.prod ν`
   (measurable by §3; `∫⁻_y ∫⁻_x ‖G‖ ≤ ofReal A₁ · μ L`). `integral_integral_swap` and
   `integral_mul_const` give `∫ K(μ) ΔΦ = ∫_Ω (∫ approxKernel(x, y)ΔΦ(x) dx) dμ(y)`, and by §4 (`y ∈ Ω`
   ⇒ `s > 0`; `setIntegral_congr_fun`) `= ∫_Ω (Φ(y) + ∫ remKernel(x, y) Φ(x) dx) dμ(y)`
   `= ∫_Ω Φ dμ + ∫_Ω ∫ remKernel(x, y)Φ(x) dx dμ(y)` (`integral_add`; `Φ` is `μ`-integrable by
   `hΦ.integrable hμ`; the second function is bounded by `A₂` on `L` and `0` off `L`).
4. **Fubini for `R(μ)`.** `H(x, y) := remKernel(x, y) Φ(x)` is integrable on `volume.prod ν` (bound
   `A₂ μ L`), so `∫_Ω ∫ remKernel Φ dx dμ = ∫ (∫_Ω remKernel(x, y) dμ(y)) Φ(x) dx = ∫ R(μ) Φ =
   ∫_Ω R(μ) Φ` (`setIntegral_eq_integral_of_forall_compl_eq_zero`, `Φ = 0` off `Ω`).
5. `∫_Ω Φ dμ = ∫ Φ dμ` (same lemma). ∎

## 6. Pointwise bounds of the kernels

### 6.1 `exists_abs_remKernel_le`

`C_ψ` from `exists_unitCut_bound`. `‖gradient Γ w‖ = ‖fderiv ℝ Γ w‖ = σ⁻¹‖w‖^{1−n}` (`norm_fderiv_fundSol`,
`(toDual ℝ E).symm` is an isometry). Fix `Ω, τ, x, y` with `s := τδ(y) > 0`, `ρ := |x − y| ≥ s/2`. If
`ρ > s`, `remKernel = 0` (§4) and the right side is `≥ 0`. Otherwise `s/2 ≤ ρ ≤ s`:
- `n ≥ 3`: `|Γ_s(w)| = |Γ(w)| = c_nρ^{2−n}`; `|r| ≤ 2s⁻¹C_ψσ⁻¹ρ^{1−n} + s⁻²C_ψc_nρ^{2−n}` and
  `ρ^{1−n} = ρ⁻¹ρ^{2−n} ≤ 2s⁻¹ρ^{2−n}`; so `|r| ≤ C_ψ(4σ⁻¹ + c_n) s^{−2}ρ^{2−n}`.
- `n = 2`: `|∇Γ(w)| = (2πρ)⁻¹ ≤ (πs)⁻¹`; `Γ_s(w) = log(ρ/s)/2π` (`Real.log_div`) and `|log(ρ/s)| ≤ log 2`;
  so `|r| ≤ C_ψ(2/π + log 2/2π) s^{−2}`, and `ρ^{2−n} = ρ^0 = 1`.
`C := C_ψ(4σ⁻¹ + c_n + 2/π + log 2/2π)` (all terms `≥ 0`; for `n = 2` read `c_n := 0`).

### 6.2 `abs_approxKernel_le_of_three_le`

`0 ≤ ψ ≤ 1` (`unitCut_mem_Icc`), `fundSolLoc s = fundSol` (`if_neg`, `n ≠ 2`), and
`|Γ(w)| = c_n‖w‖^{2−n}` for all `w` (at `w = 0` both sides are `0`: `Real.zero_rpow`, `2 − n ≠ 0`).

### 6.3 `abs_approxKernel_le_of_two`

`x = y`: `logKernel = ∞` and `ofReal((2π)⁻¹)·∞ = ∞`. `x ≠ y`, `ρ := |x − y| > 0`: if `ρ ≥ s`,
`approxKernel = 0`; if `ρ < s`, `approxKernel = ψ(·) log(ρ/s)/2π` with `log(ρ/s) < 0`, so
`|approxKernel| ≤ log(s/ρ)/2π` and `logKernel = ofReal(log(s/ρ))` (`ENNReal.ofReal_mul`).

## 7. Pointwise bounds of `K(μ)` and `δ² R(μ)`

Common step (**support**): for `y ∈ Ω` (`s = τδ(y) > 0` by `bdist_pos hΩ.isOpen hΩ.ne_univ`) and
`|x − y| ≤ τδ(y)` with `0 < τ < 1`: `δ(y) ≤ δ(x) + |x − y| ≤ δ(x) + τδ(y)`, so
`δ(y) ≤ δ(x)/(1 − τ)`, `δ(x) ≥ (1 − τ)δ(y) > 0`, and `|x − y| ≤ τ/(1 − τ)·δ(x) < λδ(x)`, i.e.
`y ∈ B(x, λδ(x))` (`mem_ball`, `dist_comm`). Also `δ(x) ≤ (1 + τ)δ(y)`.

- `enorm_approxSol_le_of_three_le`: `‖K(μ)(x)‖ₑ ≤ ∫⁻_Ω ‖approxKernel(x, y)‖ₑ dμ`
  (`eNorm_integral_le_lintegral_eNorm`); for `y ∈ Ω`, `‖approxKernel(x, y)‖ₑ ≤
  ofReal c_n · 1_{B(x, λδ(x))}(y) · edist x y^{2−n}` (zero off the support; 6.2 and
  `ENNReal.ofReal_rpow_of_pos` for `y ≠ x`; at `y = x` the kernel is `ψ(0)Γ(0) = 0`). Integrate:
  `∫⁻_Ω 1_B g dμ ≤ ∫⁻_B g dμ = T_λμ(x)` (`lintegral_indicator`, `Measure.restrict_mono`).
- `enorm_approxSol_le_of_two`: 6.3 for `y ∈ Ω` and `lintegral_const_mul'`.
- `exists_enorm_bdist_sq_mul_approxRem_le`: `C_r` (6.1), `C := C_r((1 + τ)/τ)²`.
  `‖δ(x)²R(μ)(x)‖ₑ ≤ ofReal(δ(x)²) ∫⁻_Ω ofReal|r(x, y)| dμ(y)`; for `y ∈ Ω`, `r(x, y) ≠ 0` only if
  `s/2 ≤ |x − y| ≤ s` (§4), and then `δ(x)²s^{−2} ≤ ((1 + τ)/τ)²`, `y ∈ B(x, λδ(x))` (support step), so
  `ofReal(δ(x)²)ofReal|r| ≤ ofReal C · 1_B(y) · edist x y^{2−n}`. Integrate as above.

## 8. The Hölder–Fubini argument (`n = 2`) and its converse

### 8.1 `lintegral_rpow_le_measure_rpow_mul`

`p = 1`: both sides equal `∫⁻_A f` (`ENNReal.rpow_one`, `sub_self`, `ENNReal.rpow_zero`, `one_mul`).
`p > 1`: `q := Real.conjExponent p`; `ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.restrict A) hpq hf
aemeasurable_const` with `g = 1`: `∫⁻_A f ≤ (∫⁻_A f^p)^{1/p} · ν(A)^{1/q}` (`ENNReal.one_rpow`,
`setLIntegral_const`/`lintegral_const`, `Measure.restrict_apply_univ`). Raise to the power `p`
(`ENNReal.rpow_le_rpow`), `ENNReal.mul_rpow_of_nonneg`, `← ENNReal.rpow_mul`, `(1/p)·p = 1`,
`(1/q)·p = p − 1`.

### 8.2 `lintegral_logPotential_rpow_le` (**first step**, p. 579–580)

`ε := 2τ/(1 − τ)`, `C_p := 2πΓ(p + 1)/2^{p+1}`, `ν := μ.restrict Ω` (`σ`-finite, §3),
`A_x := {y | |x − y| < τδ(y)}` (open), `𝒜 := {(x, y) | |x − y| < τδ(y)}` (open in `E × E`).
1. For `x ∈ Ω` and `y ∈ Ω \ A_x`: `logKernel(x, y) = 0` (`y ≠ x` since `x ∈ A_x`, and
   `τδ(y)/|x − y| ≤ 1` ⇒ `log ≤ 0`, `Real.log_nonpos`). So `Ψ(x) = ∫⁻_{Ω ∩ A_x} logKernel(x, ·) dμ`.
2. Hölder (8.1, `A := Ω ∩ A_x`): `Ψ(x)^p ≤ μ(Ω ∩ A_x)^{p−1} ∫⁻_{Ω∩A_x} logKernel(x, y)^p dμ(y)`.
3. Tonelli (`lintegral_lintegral_swap` on `(volume.restrict Ω).prod ν`; `x ↦ μ(Ω ∩ A_x) =
   ∫⁻_Ω 1_𝒜(x, y) dμ(y)` is measurable by `Measurable.lintegral_prod_right'`):
   `∫_Ω Ψ^p ≤ ∫⁻_{y∈Ω} ∫⁻_{x∈Ω} 1_𝒜(x, y) μ(Ω ∩ A_x)^{p−1} logKernel(x, y)^p dx dμ(y)`.
4. **Inclusion** (fix `y ∈ Ω`, `x` with `|x − y| < τδ(y)`): `A_x ⊆ B(y, εδ(y))`. Indeed for
   `y' ∈ A_x`: `δ(y') ≤ δ(x) + |x − y'| < δ(x) + τδ(y')` ⇒ `δ(y') < δ(x)/(1 − τ)`;
   `δ(x) ≤ δ(y) + |x − y| < (1 + τ)δ(y)`; so `|y − y'| ≤ |y − x| + |x − y'| < τδ(y) + τδ(y') <
   τδ(y)(1 + (1 + τ)/(1 − τ)) = εδ(y)`. Hence `μ(Ω ∩ A_x)^{p−1} ≤ μ(B(y, εδ(y)))^{p−1}`
   (`measure_mono`, `ENNReal.rpow_le_rpow`, `p − 1 ≥ 0`).
5. **Polar integral**: the `x`-section of `𝒜` is `B(y, s)`, `s = τδ(y)`, `⊆ Ω` (`ball_subset_of_le_one`,
   `τ ≤ 1`); for `x ≠ y`, `logKernel(x, y) = ofReal(log(s/‖y − x‖))`, and `{y}` is null, so
   `∫⁻_{B(y,s)} logKernel(x, y)^p dx = ofReal(σ Γ(p+1)/2^{p+1} · s²)` (M01 `lintegral_ball_log_rpow y`
   with `n = 2`, `σ = 2π`, `-1 < p`) `= ofReal(C_p τ² δ(y)²)`.
6. Combine: `∫_Ω Ψ^p ≤ ∫⁻_Ω μ(B(y, εδ(y)))^{p−1} ofReal(C_pτ²δ(y)²) dμ(y)`, then
   `ENNReal.ofReal_mul`, `lintegral_const_mul'`. ∎

### 8.3 `lintegral_measure_ball_rpow_mul_sq_le` (**second step**; `λ ≥ 0`, `0 < η < 1`)

`λ' := (η + λ)/(1 − η)`, `T(y) := μ(B(y, λδ(y)))`, `T'(x) := T_{λ'}μ(x) = μ(B(x, λ'δ(x)))`
(`localPotential_eq_measure_ball`).
1. For `y ∈ Ω` (indeed for all `y`): `ofReal(δ(y)²) = ofReal((πη²)⁻¹) · vol(B(y, ηδ(y)))`
   (M01 `volume_real_ball_eq` with `n = 2`, `σ = 2π`: `vol.real(B(y, r)) = πr²`; `ofReal_measureReal`).
2. `vol(B(y, ηδ(y))) = ∫⁻ 1_{|x − y| < ηδ(y)} dx`; Tonelli (`lintegral_lintegral_swap`, `T` measurable as
   `measurable_localPotential` via `localPotential_eq_measure_ball`):
   `J(λ) = ofReal((πη²)⁻¹) ∫⁻_x ∫⁻_{y∈Ω} 1_{|x−y| < ηδ(y)} T(y)^{p−1} dμ(y) dx`.
3. Fix `x`; for `y` with `|y − x| < ηδ(y)`: `B(y, λδ(y)) ⊆ B(x, λ'δ(x))` (M05
   `ball_subset_ball_of_dist_lt (ha : η < 1) (h : dist y x < η * δ y)` with `b = λ`), so
   `T(y) ≤ T'(x)`; and `{y | dist y x < ηδ(y)} ⊆ B(x, η/(1 − η)δ(x)) ⊆ B(x, λ'δ(x))`
   (M05 `setOf_dist_lt_subset_ball`, `λ ≥ 0`). So the inner integral is `≤ T'(x)^{p−1}T'(x) = T'(x)^p`
   (`ENNReal.rpow_add_of_nonneg _ (p − 1) 1`, `sub_add_cancel`, `ENNReal.rpow_one`). If `x ∉ Ω` the
   inner set is empty (`|x − y| < ηδ(y) ≤ δ(y)` forces `x ∈ Ω`, `ball_subset_of_le_one`), so the outer
   integral is over `Ω` (`setLIntegral_eq_of_support_subset`). ∎

### 8.4 `lintegral_localPotential_rpow_le_of_two` (**converse**; `0 < λ < 1`)

`T(x) := T_λμ(x) = μ(B(x, λδ(x)))` (`localPotential_eq_measure_ball`), `λ₂ := 2λ/(1 − λ)`.
1. `T(x)^p = T(x)^{p−1} T(x)` (as in 8.3) and `T(x) = ∫⁻_{y∈Ω} 1_{|y − x| < λδ(x)} dμ(y)`
   (`B(x, λδ(x)) ⊆ Ω`, `Measure.restrict_apply`).
2. Tonelli: `∫_Ω T^p = ∫⁻_{y∈Ω} ∫⁻_{x∈Ω} 1_{|x − y| < λδ(x)} T(x)^{p−1} dx dμ(y)`.
3. Fix `y`; for `x` with `|x − y| < λδ(x)`: `B(x, λδ(x)) ⊆ B(y, λ₂δ(y))` (M05
   `ball_subset_ball_of_dist_lt (ha : λ < 1) h` with `b = λ`; `(λ + λ)/(1 − λ) = λ₂` by `ring`), so
   `T(x) ≤ μ(B(y, λ₂δ(y)))`; `{x | dist x y < λδ(x)} ⊆ B(y, λ/(1 − λ)·δ(y))` (M05
   `setOf_dist_lt_subset_ball`), of volume `π(λ/(1 − λ))²δ(y)²`.
4. Hence `∫_Ω T^p ≤ ofReal(π(λ/(1−λ))²) ∫⁻_Ω μ(B(y, λ₂δ(y)))^{p−1} ofReal(δ(y)²) dμ(y)`. ∎

### 8.5 `lintegral_measure_ball_rpow_mul_sq_mono`

`B(y, λδ(y)) ⊆ B(y, λ'δ(y))` (`ball_subset_ball`, `mul_le_mul_of_nonneg_right h (bdist_nonneg Ω y)`),
`measure_mono`, `ENNReal.rpow_le_rpow` (`p − 1 ≥ 0`), `mul_le_mul_right'`, `lintegral_mono`.

## 9. (b) ⇒ (a)

### 9.1 `approxScale`, `approxScale_spec`

`ε := λ/(2 + λ) ∈ (0, 1/3)`, `τ := ε/(2 + ε) ∈ (0, 1/7)`. `1 − τ = 2/(2 + ε)` so `2τ/(1 − τ) = ε`;
`τ/(1 − τ) = ε/2 < λ`; `1 − ε = 2/(2 + λ)` so `(ε + ε)/(1 − ε) = λ`. All by `field_simp`, `ring`,
`linarith`/`nlinarith` (`0 < λ < 1`).

### 9.2 `memLp_approxSol`

`τ := approxScale λ` with the facts of 9.1; `ν := μ.restrict Ω` `σ`-finite (§3).
- A.e.-strong measurability: `(StronglyMeasurable.integral_prod_right
  (measurable_approxKernel τ).stronglyMeasurable).aestronglyMeasurable` (inner measure `ν`).
- Finiteness (`eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top`, `P := ofReal p`, `P.toReal = p`):
  - `n ≥ 3`: `‖K(μ)‖ₑ^p ≤ ofReal(c_n)^p (T_λμ)^p` (§7, `ENNReal.rpow_le_rpow`, `ENNReal.mul_rpow_of_nonneg`),
    so `∫_Ω ‖K(μ)‖ₑ^p ≤ ofReal(c_n)^p ∫_Ω (T_λμ)^p < ∞`.
  - `n = 2`: `∫_Ω ‖K(μ)‖ₑ^p ≤ ofReal((2π)⁻¹)^p ∫_Ω Ψ^p ≤ ofReal((2π)⁻¹)^p ofReal(C_pτ²) J(ε)` (8.2,
    `2τ/(1 − τ) = ε`) `≤ … ofReal((πε²)⁻¹) ∫_Ω (T_{(ε+ε)/(1−ε)}μ)^p` (8.3 with `λ := ε`, `η := ε`)
    `= … ∫_Ω (T_λμ)^p < ∞` (9.1).

### 9.3 `memLp_bdist_sq_mul_approxRem`

Measurability: `δ²` continuous times `approxRem` (as in 9.2 with `measurable_remKernel`). Finiteness:
`‖δ²R(μ)‖ₑ ≤ ofReal C · T_λμ` (§7 with `τ/(1 − τ) < λ`) ⇒ `∫_Ω ‖δ²R(μ)‖ₑ^p ≤ ofReal(C)^p ∫_Ω (T_λμ)^p < ∞`.

### 9.4 `section35`

`Nontrivial E`; `τ := approxScale λ`, `f := approxRem Ω τ μ`. 9.2, 9.3; M08 `exists_solution_of_memLp hn hΩ hp`
gives `w ∈ L^p(Ω)` with `∫ w ΔΦ = ∫_Ω f Φ` for test functions. `u := fun x ↦ approxSol Ω τ μ x − w x`.
- `MemLp u`: `MemLp.sub`.
- `LocallyIntegrableOn u Ω`: `IsFiniteMeasure (volume.restrict Ω)` (`isFiniteMeasure_restrict.2
  hΩ.isBounded.measure_lt_top.ne`), `MemLp.integrable (1 ≤ ofReal p)`, `IntegrableOn.locallyIntegrableOn`.
- Pairing: `∫ u ΔΦ = ∫ K(μ)ΔΦ − ∫ wΔΦ` (`integral_sub`; integrability by M02
  `integrable_mul_of_locallyIntegrableOn` for `K(μ)` and `w`, both locally integrable on `Ω`)
  `= (∫ Φ dμ + ∫_Ω fΦ) − ∫_Ω fΦ = ∫ Φ dμ` (§5 with `τ > 0`; the property of `w`). ∎

---

## 10. `Theorem31.lean`

### 10.1 Transfer lemmas

- `localPotential_restrict_of_le_one`: `B := ball x (λδ(x)) ⊆ Ω` (M05 `ball_subset_of_le_one hlam x`),
  `(μ.restrict Ω).restrict B = μ.restrict (B ∩ Ω) = μ.restrict B` (`Measure.restrict_restrict
  measurableSet_ball`, `inter_eq_left.2`).
- `localMaximal_restrict_of_le_one`: for `r ∈ (0, λδ(x)]`, `ball x r ⊆ ball x (λδ(x)) ⊆ Ω`, so
  `(μ.restrict Ω)(ball x r) = μ(ball x r)` (`Measure.restrict_apply measurableSet_ball`); `iSup₂_congr`.
- `lintegral_bdist_sq_restrict`: `∫⁻ f ∂(μ.restrict Ω) = ∫⁻_Ω f dμ = ∫⁻ f dμ`
  (`setLIntegral_eq_of_support_subset`: `δ = 0` off `Ω`, `bdist_eq_zero_of_notMem`).

### 10.2 `theorem3_1` (assembly; needs M06, M07)

`ν := μ.restrict Ω`, `SigmaFinite ν` (`sigmaFinite_restrict_of_lt_top hΩ.isOpen hμ`). For
`λ ∈ (0, 1)`, `T_λν = T_λμ` and `ν*_λ = μ*_λ` pointwise (10.1). Indices: 1 (a), 2 (b∃), 3 (c∃),
4 (b∀), 5 (c∀).
- `tfae_have 1 → 4`: M07 `section33 hn hΩ hμ hp hu hΔ`.
- `tfae_have 4 → 5`: for `λ`, M06 `lintegral_localMaximal_rpow_le_localPotential hn Ω λ μ (p ≥ 0)`
  (`∫_Ω (μ*_λ)^p ≤ ∫_Ω (T_λμ)^p`).
- `tfae_have 5 → 3`: `λ = 1/2`.
- `tfae_have 3 → 2`: given `λ` with `∫_Ω (μ*_λ)^p < ∞`. If `p = 1`: transfer to `ν`, M06
  `section32_one (μ := ν) ⟨…⟩` gives `∫ δ² dν < ∞` and then `∫_Ω T_λν < ∞`; transfer back (`ENNReal.rpow_one`
  to match `^ p`). If `p > 1`: transfer to `ν`, M06 `lintegral_localPotential_rpow_lt_top_of_localMaximal`
  gives `∫_Ω (T_{λ/16}ν)^p < ∞`; transfer back (`λ/16 ∈ (0, 1)`).
- `tfae_have 2 → 1`: `section35 hn hΩ hμ hp hλ hb`.
- `tfae_finish`.

### 10.3 `theorem3_1_one`

(⇒) `u ∈ L¹`, `Δu = μ`: M07 `section33` with `p = 1` (`ENNReal.ofReal 1 = 1` to rewrite `MemLp u 1`)
gives `∫_Ω T_{1/2}μ < ∞` (`ENNReal.rpow_one`); transfer to `ν`; M06 `section32_one` gives
`∫ δ² dν < ∞`; `lintegral_bdist_sq_restrict`. (⇐) `section34`.

### 10.4 `remark3_4` (`n = 2`, `λ ∈ (0, 1)`)

`hn : 2 ≤ n` from `h2`; `(theorem3_1 …).out 1 3 : (b∃) ↔ (b∀)`.
- (⇒) From `∫_Ω (T_λμ)^p < ∞`, (b∀) holds. `η := (1 − λ)/4 ∈ (0, 1)`, `λ' := (η + λ)/(1 − η) =
  (1 + 3λ)/(3 + λ) ∈ (0, 1)`. 8.3: `J(λ) ≤ ofReal((πη²)⁻¹) ∫_Ω (T_{λ'}μ)^p < ∞`.
- (⇐) `λ₁ := λ/4`; `2λ₁/(1 − λ₁) = 2λ/(4 − λ) ≤ λ`. 8.4 and 8.5:
  `∫_Ω (T_{λ₁}μ)^p ≤ ofReal(π(λ₁/(1 − λ₁))²) J(2λ₁/(1 − λ₁)) ≤ ofReal(…) J(λ) < ∞`; so (b∃), hence
  (b∀), in particular `∫_Ω (T_λμ)^p < ∞`. ∎

---

## 11. Lean statements

(Verbatim from the scaffold files; `sorry` bodies omitted.)

### `BrunaOrtegaCerda/Section35.lean`

```lean
open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

noncomputable section

namespace BrOC

/-! ## §3.4: (d) ⇒ (a) for `p = 1` -/

section Section34

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-- **§3.4** (p. 577): if `∫_Ω δ² dμ = M < ∞` there is `u ∈ L¹(Ω)` with `Δu = μ` and
`‖u‖₁ ≤ C M`, `C` depending only on `Ω`. -/
theorem section34 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) :
    ∃ C : ℝ, ∀ μ : Measure E, ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞ →
      ∃ u : E → ℝ, MemLp u 1 (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ ∧
        ∫⁻ y in Ω, ‖u y‖ₑ ≤ ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ :=

end Section34

/-! ## The cut-off `ψ` -/

section Cut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The cut-off `ψ(w) = radialCut(‖w‖²)` (the `Φ` of p. 579): smooth, `0 ≤ ψ ≤ 1`, `ψ = 1` on
`‖w‖ ≤ 1/2`, `ψ = 0` on `‖w‖ ≥ 1`. -/
def unitCut (w : E) : ℝ :=
  radialCut (‖w‖ ^ 2)

theorem contDiff_unitCut : ContDiff ℝ (⊤ : ℕ∞) (unitCut (E := E)) :=

theorem unitCut_eq_one {w : E} (hw : ‖w‖ ≤ 1 / 2) : unitCut w = 1 :=

theorem unitCut_eq_zero {w : E} (hw : 1 ≤ ‖w‖) : unitCut w = 0 :=

theorem unitCut_mem_Icc (w : E) : unitCut w ∈ Icc (0 : ℝ) 1 :=

/-- `∇ψ` vanishes off the annulus `1/2 ≤ ‖w‖ ≤ 1` (`ψ` is locally constant there). -/
theorem gradient_unitCut_eq_zero {w : E} (hw : ‖w‖ < 1 / 2 ∨ 1 < ‖w‖) :
    gradient unitCut w = 0 :=

/-- `Δψ` vanishes off the annulus `1/2 ≤ ‖w‖ ≤ 1`. -/
theorem laplacian_unitCut_eq_zero {w : E} (hw : ‖w‖ < 1 / 2 ∨ 1 < ‖w‖) :
    Δ (unitCut (E := E)) w = 0 :=

theorem exists_unitCut_bound :
    ∃ C : ℝ, ∀ w : E, ‖gradient unitCut w‖ ≤ C ∧ |Δ (unitCut (E := E)) w| ≤ C :=

end Cut

/-! ## §3.5: the approximate solution -/

section Approx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-- `Γ_s(w) = Γ(w) − [n = 2] log s / 2π`; for `n = 2`, `Γ_s(w) = log(‖w‖/s)/2π` (`w ≠ 0`, `s > 0`).
It differs from `Γ` by a constant, so `ΔΓ_s = ΔΓ`. -/
def fundSolLoc (s : ℝ) (w : E) : ℝ :=
  fundSol w - if finrank ℝ E = 2 then Real.log s / (2 * Real.pi) else 0

/-- The kernel of the approximate solution: `ψ((x − y)/(τδ(y))) Γ_{τδ(y)}(x − y)`. -/
def approxKernel (Ω : Set E) (τ : ℝ) (x y : E) : ℝ :=
  unitCut ((τ * bdist Ω y)⁻¹ • (x - y)) * fundSolLoc (τ * bdist Ω y) (x - y)

/-- The remainder kernel `r(x, y) = 2⟨∇_x ψ_s(x − y), ∇Γ(x − y)⟩ + Δ_x ψ_s(x − y) Γ_s(x − y)`,
`ψ_s = ψ(·/s)`, `s = τδ(y)` (p. 579, with `τδ(y)` in place of `τδ(x)`). -/
def remKernel (Ω : Set E) (τ : ℝ) (x y : E) : ℝ :=
  2 * (τ * bdist Ω y)⁻¹ *
      inner ℝ (gradient unitCut ((τ * bdist Ω y)⁻¹ • (x - y))) (gradient fundSol (x - y)) +
    (τ * bdist Ω y)⁻¹ ^ 2 * Δ (unitCut (E := E)) ((τ * bdist Ω y)⁻¹ • (x - y)) *
      fundSolLoc (τ * bdist Ω y) (x - y)

/-- The **approximate solution** `K(μ)(x) = ∫_Ω ψ((x − y)/(τδ(y))) Γ_{τδ(y)}(x − y) dμ(y)`. -/
def approxSol (Ω : Set E) (τ : ℝ) (μ : Measure E) (x : E) : ℝ :=
  ∫ y in Ω, approxKernel Ω τ x y ∂μ

/-- The remainder `R(μ)(x) = ∫_Ω r(x, y) dμ(y)`, so that `ΔK(μ) = μ + R(μ)`. -/
def approxRem (Ω : Set E) (τ : ℝ) (μ : Measure E) (x : E) : ℝ :=
  ∫ y in Ω, remKernel Ω τ x y ∂μ

open Classical in
/-- `log₊(τδ(y)/|x − y|)`, with the value `∞` on the diagonal. -/
def logKernel (Ω : Set E) (τ : ℝ) (x y : E) : ℝ≥0∞ :=
  if x = y then ∞ else ENNReal.ofReal (Real.log (τ * bdist Ω y / dist x y))

/-- The function `Ψ(x) = ∫_{|x − y| < τδ(y)} log(τδ(y)/|x − y|) dμ(y)` of p. 579 (cut-off at the
scale `τδ(y)`). -/
def logPotential (Ω : Set E) (τ : ℝ) (μ : Measure E) (x : E) : ℝ≥0∞ :=
  ∫⁻ y in Ω, logKernel Ω τ x y ∂μ

/-- For `n = 2`, `T_λ μ(x) = μ(B(x, λδ(x)))` (`|x − y|^0 = 1`). -/
theorem localPotential_eq_measure_ball (h2 : finrank ℝ E = 2) (Ω : Set E) (lam : ℝ)
    (μ : Measure E) (x : E) : localPotential Ω lam μ x = μ (ball x (lam * bdist Ω x)) :=

theorem measurable_approxKernel (τ : ℝ) : Measurable (Function.uncurry (approxKernel Ω τ)) :=

theorem measurable_remKernel (τ : ℝ) : Measurable (Function.uncurry (remKernel Ω τ)) :=

theorem measurable_logKernel (τ : ℝ) : Measurable (Function.uncurry (logKernel Ω τ)) :=

/-- A measure finite on the compact subsets of the open set `Ω` is `σ`-finite on `Ω`. -/
theorem sigmaFinite_restrict_of_lt_top (hΩo : IsOpen Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) : SigmaFinite (μ.restrict Ω) :=

/-! ### Supports and the Laplacian of the kernel -/

theorem approxKernel_eq_zero {τ : ℝ} {x y : E} (hs : 0 < τ * bdist Ω y)
    (h : τ * bdist Ω y ≤ dist x y) : approxKernel Ω τ x y = 0 :=

theorem remKernel_eq_zero {τ : ℝ} {x y : E} (hs : 0 < τ * bdist Ω y)
    (h : dist x y < τ * bdist Ω y / 2 ∨ τ * bdist Ω y < dist x y) : remKernel Ω τ x y = 0 :=

/-- `(1 − ψ_s(x − y)) Γ_s(x − y)` is smooth in `x` (it vanishes near `x = y`). -/
theorem contDiff_approxKernel_compl {τ : ℝ} {y : E} (hs : 0 < τ * bdist Ω y) :
    ContDiff ℝ (⊤ : ℕ∞) fun x ↦
      (1 - unitCut ((τ * bdist Ω y)⁻¹ • (x - y))) * fundSolLoc (τ * bdist Ω y) (x - y) :=

/-- `Δ_x [(1 − ψ_s(x − y)) Γ_s(x − y)] = −r(x, y)` (product rule, `ΔΓ = 0` off `0`). -/
theorem laplacian_approxKernel_compl {τ : ℝ} {y : E} (hs : 0 < τ * bdist Ω y) (x : E) :
    Δ (fun x ↦ (1 - unitCut ((τ * bdist Ω y)⁻¹ • (x - y))) * fundSolLoc (τ * bdist Ω y) (x - y))
        x = -remKernel Ω τ x y :=

/-- **`Δ_x [ψ_s(x − y) Γ_s(x − y)] = δ_y + r(·, y)`** in the sense of distributions on `E`:
`∫ approxKernel(x, y) ΔΦ(x) dx = Φ(y) + ∫ r(x, y) Φ(x) dx` for `Φ ∈ C²_c(E)`. -/
theorem integral_approxKernel_mul_laplacian [Nontrivial E] {τ : ℝ} {y : E}
    (hs : 0 < τ * bdist Ω y) {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hΦc : HasCompactSupport Φ) :
    ∫ x, approxKernel Ω τ x y * Δ Φ x = Φ y + ∫ x, remKernel Ω τ x y * Φ x :=

/-- **`ΔK(μ) = μ + R(μ)`** weakly on `Ω` (p. 579), for `μ` finite on the compact subsets of `Ω`. -/
theorem integral_approxSol_mul_laplacian [Nontrivial E] (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {τ : ℝ} (hτ0 : 0 < τ) {Φ : E → ℝ}
    (hΦ : IsTestFunction Ω Φ) :
    ∫ x, approxSol Ω τ μ x * Δ Φ x = ∫ x, Φ x ∂μ + ∫ x in Ω, approxRem Ω τ μ x * Φ x :=

/-! ### Pointwise bounds of the kernels -/

/-- `|r(x, y)| ≤ C s^{−2} |x − y|^{2−n}` for `|x − y| ≥ s/2`, `s = τδ(y) > 0` (`r = 0` for
`|x − y| > s`). -/
theorem exists_abs_remKernel_le (hn : 2 ≤ finrank ℝ E) :
    ∃ C : ℝ, ∀ (Ω : Set E) (τ : ℝ) (x y : E), 0 < τ * bdist Ω y →
      τ * bdist Ω y / 2 ≤ dist x y →
        |remKernel Ω τ x y| ≤ C * (τ * bdist Ω y)⁻¹ ^ 2 * dist x y ^ (2 - (finrank ℝ E : ℝ)) :=

/-- `n ≥ 3`: `|ψ_s(x − y) Γ(x − y)| ≤ |Γ(x − y)| = ((n − 2)σ_n)⁻¹ |x − y|^{2−n}`. -/
theorem abs_approxKernel_le_of_three_le (hn : 3 ≤ finrank ℝ E) (τ : ℝ) (x y : E) :
    |approxKernel Ω τ x y| ≤
      (((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹ * dist x y ^ (2 - (finrank ℝ E : ℝ)) :=

/-- `n = 2`: `|ψ_s(x − y) log(|x − y|/s)/2π| ≤ log₊(s/|x − y|)/2π`. -/
theorem abs_approxKernel_le_of_two (h2 : finrank ℝ E = 2) {τ : ℝ} {x y : E}
    (hs : 0 < τ * bdist Ω y) :
    ENNReal.ofReal |approxKernel Ω τ x y| ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ * logKernel Ω τ x y :=

/-! ### Pointwise bounds of `K(μ)` and `δ² R(μ)` -/

/-- `n ≥ 3`: `|K(μ)(x)| ≤ ((n − 2)σ_n)⁻¹ T_λ μ(x)` if `τ/(1 − τ) < λ` (p. 579: "pointwise estimated
by `T_λ μ`"). -/
theorem enorm_approxSol_le_of_three_le (hn : 3 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (μ : Measure E) {τ lam : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hτlam : τ / (1 - τ) < lam)
    (x : E) :
    ‖approxSol Ω τ μ x‖ₑ ≤
      ENNReal.ofReal (((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹ * localPotential Ω lam μ x :=

/-- `n = 2`: `|K(μ)(x)| ≤ Ψ(x)/2π`. -/
theorem enorm_approxSol_le_of_two (h2 : finrank ℝ E = 2) (hΩ : IsC2Domain Ω) (μ : Measure E)
    {τ : ℝ} (hτ0 : 0 < τ) (x : E) :
    ‖approxSol Ω τ μ x‖ₑ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ * logPotential Ω τ μ x :=

/-- `δ(x)² |R(μ)(x)| ≤ C T_λ μ(x)` if `τ/(1 − τ) < λ` (all `n ≥ 2`; for `n = 2`,
`T_λ μ(x) = μ(B(x, λδ(x)))`). -/
theorem exists_enorm_bdist_sq_mul_approxRem_le (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    {τ lam : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hτlam : τ / (1 - τ) < lam) :
    ∃ C : ℝ, ∀ (μ : Measure E) (x : E),
      ‖bdist Ω x ^ 2 * approxRem Ω τ μ x‖ₑ ≤ ENNReal.ofReal C * localPotential Ω lam μ x :=

/-! ### The Hölder–Fubini argument (`n = 2`, pp. 579–580) -/

/-- Hölder's inequality with one factor `1`: `(∫_A f)^p ≤ ν(A)^{p−1} ∫_A f^p`, `p ≥ 1`. -/
theorem lintegral_rpow_le_measure_rpow_mul {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (A : Set α) {f : α → ℝ≥0∞} (hf : AEMeasurable f (ν.restrict A)) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ a in A, f a ∂ν) ^ p ≤ ν A ^ (p - 1) * ∫⁻ a in A, f a ^ p ∂ν :=

/-- **First step** (p. 579–580): `∫_Ω Ψ^p ≤ C_p τ² ∫_Ω μ(B(y, εδ(y)))^{p−1} δ(y)² dμ(y)`,
`ε = 2τ/(1 − τ)`, `C_p = 2π Γ(p + 1) 2^{−p−1}` (Hölder in `y`, Fubini, and the polar integral
`∫_{B(y, s)} log(s/|x − y|)^p dx = C_p s²`). -/
theorem lintegral_logPotential_rpow_le (h2 : finrank ℝ E = 2) (hΩ : IsC2Domain Ω)
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∫⁻ x in Ω, logPotential Ω τ μ x ^ p ≤
      ENNReal.ofReal (2 * Real.pi * Real.Gamma (p + 1) / 2 ^ (p + 1) * τ ^ 2) *
        ∫⁻ y in Ω, μ (ball y (2 * τ / (1 - τ) * bdist Ω y)) ^ (p - 1) *
          ENNReal.ofReal (bdist Ω y ^ 2) ∂μ :=

/-- **Second step** (p. 580, "repeat the same argument"): for `λ ≥ 0`, `0 < η < 1`,
`∫_Ω μ(B(y, λδ(y)))^{p−1} δ(y)² dμ(y) ≤ (πη²)⁻¹ ∫_Ω (T_{λ'} μ)^p`, `λ' = (η + λ)/(1 − η)`
(`n = 2`; the paper takes `η = λ = ε`, `λ' = 2ε/(1 − ε)`). -/
theorem lintegral_measure_ball_rpow_mul_sq_le (h2 : finrank ℝ E = 2) (hΩo : IsOpen Ω)
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p)
    {lam η : ℝ} (hlam : 0 ≤ lam) (hη0 : 0 < η) (hη1 : η < 1) :
    ∫⁻ y in Ω, μ (ball y (lam * bdist Ω y)) ^ (p - 1) * ENNReal.ofReal (bdist Ω y ^ 2) ∂μ ≤
      ENNReal.ofReal (Real.pi * η ^ 2)⁻¹ *
        ∫⁻ x in Ω, localPotential Ω ((η + lam) / (1 - η)) μ x ^ p :=

/-- **Converse** (`n = 2`, needed for the remark after Theorem 3.4):
`∫_Ω (T_λ μ)^p ≤ π (λ/(1 − λ))² ∫_Ω μ(B(y, 2λ/(1 − λ) · δ(y)))^{p−1} δ(y)² dμ(y)`, `0 < λ < 1`. -/
theorem lintegral_localPotential_rpow_le_of_two (h2 : finrank ℝ E = 2) (hΩo : IsOpen Ω)
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∫⁻ x in Ω, localPotential Ω lam μ x ^ p ≤
      ENNReal.ofReal (Real.pi * (lam / (1 - lam)) ^ 2) *
        ∫⁻ y in Ω, μ (ball y (2 * lam / (1 - lam) * bdist Ω y)) ^ (p - 1) *
          ENNReal.ofReal (bdist Ω y ^ 2) ∂μ :=

/-- The integral `∫_Ω μ(B(y, λδ(y)))^{p−1} δ(y)² dμ(y)` is monotone in `λ`. -/
theorem lintegral_measure_ball_rpow_mul_sq_mono (μ : Measure E) {p : ℝ} (hp : 1 ≤ p)
    {lam lam' : ℝ} (h : lam ≤ lam') :
    ∫⁻ y in Ω, μ (ball y (lam * bdist Ω y)) ^ (p - 1) * ENNReal.ofReal (bdist Ω y ^ 2) ∂μ ≤
      ∫⁻ y in Ω, μ (ball y (lam' * bdist Ω y)) ^ (p - 1) * ENNReal.ofReal (bdist Ω y ^ 2) ∂μ :=

/-! ### (b) ⇒ (a) -/

/-- The cut-off scale used for a given `λ ∈ (0, 1)`: `τ = ε/(2 + ε)`, `ε = λ/(2 + λ)`, i.e. the
paper's relations `ε = 2τ/(1 − τ)` and `2ε/(1 − ε) = λ` (p. 580). -/
def approxScale (lam : ℝ) : ℝ :=
  lam / (2 + lam) / (2 + lam / (2 + lam))

theorem approxScale_spec {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    0 < approxScale lam ∧ approxScale lam < 1 ∧ approxScale lam / (1 - approxScale lam) < lam ∧
      2 * approxScale lam / (1 - approxScale lam) = lam / (2 + lam) ∧
      0 < lam / (2 + lam) ∧ lam / (2 + lam) < 1 ∧
      (lam / (2 + lam) + lam / (2 + lam)) / (1 - lam / (2 + lam)) = lam :=

/-- Under (b), `K(μ) ∈ L^p(Ω)` (`n ≥ 3`: `|K(μ)| ≲ T_λ μ`; `n = 2`: `|K(μ)| ≤ Ψ/2π` and the two
steps of the Hölder–Fubini argument). -/
theorem memLp_approxSol (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hb : ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞) :
    MemLp (approxSol Ω (approxScale lam) μ) (ENNReal.ofReal p) (volume.restrict Ω) :=

/-- Under (b), `δ² R(μ) ∈ L^p(Ω)`. -/
theorem memLp_bdist_sq_mul_approxRem (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hb : ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞) :
    MemLp (fun x ↦ bdist Ω x ^ 2 * approxRem Ω (approxScale lam) μ x) (ENNReal.ofReal p)
      (volume.restrict Ω) :=

/-- **§3.5, (b) ⇒ (a)** of Theorem 3.1 (p. 579), for `1 ≤ p < ∞`: if `T_λ μ ∈ L^p(Ω)` for some
`λ ∈ (0, 1)`, there is `u ∈ L^p(Ω)` with `Δu = μ` (`u = K(μ) − S(R(μ))`). -/
theorem section35 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hb : ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞) :
    ∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ :=

end Approx

end BrOC
```

### `BrunaOrtegaCerda/Theorem31.lean`

```lean
open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Transfer to `μ|_Ω` -/

/-- `T_λ μ` only sees `μ|_Ω` for `λ ≤ 1` (the ball `B(x, λδ(x))` lies in `Ω`). -/
theorem localPotential_restrict_of_le_one (Ω : Set E) {lam : ℝ} (hlam : lam ≤ 1)
    (μ : Measure E) (x : E) : localPotential Ω lam (μ.restrict Ω) x = localPotential Ω lam μ x :=

/-- `μ*_λ` only sees `μ|_Ω` for `λ ≤ 1`. -/
theorem localMaximal_restrict_of_le_one (Ω : Set E) {lam : ℝ} (hlam : lam ≤ 1)
    (μ : Measure E) (x : E) : localMaximal Ω lam (μ.restrict Ω) x = localMaximal Ω lam μ x :=

/-- `∫ δ² dμ` only sees `μ|_Ω` (`δ = 0` off `Ω`). -/
theorem lintegral_bdist_sq_restrict (Ω : Set E) (μ : Measure E) :
    ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂(μ.restrict Ω) =
      ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ :=

/-! ## Theorem 3.1 -/

/-- **Theorem 3.1** (p. 574). For a bounded `C²` domain `Ω ⊆ E`, `n = dim E ≥ 2`, a positive
measure `μ` on `Ω` (finite on the compact subsets of `Ω`) and `1 ≤ p < ∞`, the following are
equivalent: (a) there is a (subharmonic) `u ∈ L^p(Ω)` with `Δu = μ`; (b) `T_λ μ ∈ L^p(Ω)` for some
`0 < λ < 1`; (c) `μ*_λ ∈ L^p(Ω)` for some `0 < λ < 1`; and (b), (c) do not depend on `λ`. -/
theorem theorem3_1 (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) :
    List.TFAE
      [∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ,
       ∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞,
       ∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞,
       ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞,
       ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞] :=

/-- **Theorem 3.1, `p = 1`** (p. 574): (a) ⟺ (d) `∫_Ω δ(x)² dμ(x) < ∞`. -/
theorem theorem3_1_one (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u 1 (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ) ↔
      ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞ :=

/-! ## The remark after Theorem 3.4 -/

/-- **Remark after Theorem 3.4** (p. 581): for `n = 2`, an equivalent condition to (b) is
`∫_Ω μ(B(x, λδ(x)))^{p−1} δ(x)² dμ(x) < ∞`; this holds for every fixed `λ ∈ (0, 1)`. -/
theorem remark3_4 (h2 : finrank ℝ E = 2) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞ ↔
      ∫⁻ x in Ω, μ (ball x (lam * bdist Ω x)) ^ (p - 1) * ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞ :=

end BrOC
```


---

## 12. NOTEBOOK candidates

Checked against the renders of PDF pp. 5, 8, 10–12 (journal pp. 574, 577, 579–581).

1. **G — the cut-off at the scale `τδ(x)` (p. 579, TeX l. 455–457, 471–478).** The printed approximate
   solution `K(μ)(x) = ∫ Φ((x − y)/(τδ(x))) K(x, y) dμ(y)` and remainder
   `R(μ)(x) = ∫ {2∇_xΦ((x − y)/(τδ(x)))·∇_xK + Δ_xΦ((x − y)/(τδ(x)))K} dμ(y)` require two
   derivatives of `x ↦ Φ((x − y)/(τδ(x)))`, i.e. of `δ`. But `δ` is only `1`-Lipschitz: for a
   bounded `C²` (even `C^∞`) domain it is `C²` only in a neighbourhood `{δ < R}` of `∂Ω`, and on the
   ridge (medial axis) `D²δ` is a singular measure, so "`ΔK(μ) = μ + R(μ)`" with `R(μ)` a function is
   not justified as printed (and the printed formula omits the chain-rule terms in `∇δ`, `D²δ`).
   **Fix (D, README §2.7):** cut-off at the scale `τδ(y)` of the integration variable,
   `K(μ)(x) = ∫_Ω ψ((x − y)/(τδ(y))) Γ_{τδ(y)}(x − y) dμ(y)`; for fixed `y` this is an explicit
   function of `x` with `Δ_x = δ_y + r(·, y)`, `r` smooth, supported in `τδ(y)/2 ≤ |x − y| ≤ τδ(y)`
   (`integral_approxKernel_mul_laplacian`). The bounds "`K(μ)`, `δ²R(μ)` pointwise estimated by
   `T_λμ`" then hold with explicit constants when `τ/(1 − τ) < λ` (the support is
   `{|x − y| < τδ(y)} ⊆ B(x, τ/(1 − τ)·δ(x))`).
2. **S — the correction `H(x, y)` for `n = 2` (p. 579, l. 459–468).** "`H(x, y)` harmonic in `x`, equal
   to `G(x, y')` for `y` close to `∂Ω`" is not specified for `y` away from `∂Ω` (nor its measurability
   in `y`). Replaced by the correction `c₂ log(τδ(y))`, constant in `x`:
   `K(x, y) = c₂ log(|x − y|/(τδ(y)))`, which is `≤ 0` on the support and makes `|K(μ)| ≤ c₂Ψ` exact
   (`abs_approxKernel_le_of_two`).
3. **E-10 (cross-reference).** p. 579, l. 463: `c₂ log(x − y)` should be `c₂ log|x − y|` (already in
   `fixed/SOURCE_DIFFERENCES.md`).
4. **Verified — the Hölder–Fubini argument (pp. 579–580, l. 489–528).** Every inclusion of the paper
   holds with its constants: for `x ∈ E = {x : y ∈ B(x, τδ(x))}`, `δ(x) < δ(y)/(1 − τ)`, hence
   `E ⊆ B(y, τ/(1−τ)δ(y))`, `B(x, τδ(x)) ⊆ B(y, εδ(y))` and `τδ(x) ≤ εδ(y)` (so
   `log(τδ(x)/|x − y|) ≤ log(εδ(y)/|x − y|)`), `ε = 2τ/(1 − τ)`; for `y ∈ F = {y : x ∈ B(y, εδ(y))}`,
   `F ⊆ B(x, ε/(1−ε)δ(x))` and `B(y, εδ(y)) ⊆ B(x, 2ε/(1−ε)δ(x)) = B(x, λδ(x))`. The polar integral is
   exactly `∫_{B(y,r)} log(r/|x − y|)^p dA(x) = 2πΓ(p+1)2^{−p−1} r²` (the "previous section" contains
   no such computation, E-23). With the cut-off at `τδ(y)` the set `E` becomes `B(y, τδ(y))` and the
   same constants work: `{y' : |x − y'| < τδ(y')} ⊆ B(y, 2τδ(y)/(1 − τ))` for `|x − y| < τδ(y)`
   (`lintegral_logPotential_rpow_le`).
5. **G (minor) — the remark after Theorem 3.4 (p. 581, l. 570–572).** "Along the proof we have seen that
   for `n = 2` an equivalent condition to (b) is `∫_Ω μ(B(x, λδ(x)))^{p−1}δ(x)² dμ(x) < ∞`." The
   proof shows (b) ⇒ this condition (with `ε`, `2ε/(1 − ε) = λ`) and this condition ⇒ `Ψ ∈ L^p`; but
   the converse direction also needs `μ(B(x, τδ(x))) ∈ L^p` (the other term of the pointwise bound of
   `K(μ)`, and `δ²R(μ)`), which is (b) itself and is not derived from the condition in the paper. It
   follows from one more Fubini argument: `∫_Ω T_λμ^p ≤ π(λ/(1−λ))² ∫_Ω μ(B(y, 2λδ(y)/(1−λ)))^{p−1}
   δ(y)² dμ(y)` (`lintegral_localPotential_rpow_le_of_two`). With the `λ`-independence of (b)
   (Theorem 3.1) the remark holds for every fixed `λ ∈ (0, 1)` (`remark3_4`).
6. **D — (b) ⇒ (a) for all `1 ≤ p < ∞` (p. 579, l. 450–451: "when `p > 1`").** The route of §3.5 also
   works for `p = 1` (Hölder is trivial, `S` is bounded on `L¹` by Tonelli); `section35` is stated for
   `1 ≤ p`. (For `p = 1` the paper uses (d) and §3.4 instead; both are formalized.)
7. **D — statement of Theorem 3.1 (p. 574, l. 208–224).** (a) is `∃ u ∈ L^p(Ω), IsWeakLaplacian Ω u μ`
   (README §2.3); "positive measure on `Ω`" is the local finiteness hypothesis (README §2.4); the
   sentence "conditions (b), (c) do not depend on `λ`" (l. 223) is encoded by adding (b) and (c)
   "for all `λ ∈ (0, 1)`" to the TFAE list.
8. **D — the second duality argument (p. 580, l. 529–537)** is replaced by M08's
   `exists_solution_of_memLp` (`u = K(μ) − S(R(μ))`); see M08 NOTEBOOK 7. B-01: the printed
   "`f (= R(μ))`" is the correct reading.
9. **E-05 (cross-reference).** p. 574, l. 190: "`Δμ = μ`" should be "`Δu = μ`".

## 13. Requests

1. **M06 — expected signatures** used by the assembly of `theorem3_1`/`theorem3_1_one` (§10). Please
   provide them in this form (or tell me the actual names, I will adapt the doc):
   ```lean
   theorem lintegral_localMaximal_rpow_le_localPotential (hn : 2 ≤ finrank ℝ E) (Ω : Set E)
       (lam : ℝ) (μ : Measure E) {p : ℝ} (hp : 0 ≤ p) :
       ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p ≤ ∫⁻ x in Ω, localPotential Ω lam μ x ^ p
   theorem lintegral_localPotential_rpow_lt_top_of_localMaximal (hn : 2 ≤ finrank ℝ E)
       {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E} [SFinite μ] {p : ℝ} (hp : 1 < p) {lam : ℝ}
       (hlam : lam ∈ Ioo (0 : ℝ) 1) (h : ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞) :
       ∫⁻ x in Ω, localPotential Ω (lam / 16) μ x ^ p < ∞
   theorem section32_one (hn : 2 ≤ finrank ℝ E) {Ω : Set E} {μ : Measure E} [SFinite μ] {lam : ℝ}
       (hlam : lam ∈ Ioo (0 : ℝ) 1) :
       (∫⁻ x in Ω, localPotential Ω lam μ x < ∞ ↔ ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞) ∧
         (∫⁻ x in Ω, localMaximal Ω lam μ x < ∞ ↔ ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞)
   ```
   The `[SFinite μ]` versions are used with `μ.restrict Ω` (σ-finite by `sigmaFinite_restrict_of_lt_top`)
   and the transfer lemmas `localPotential_restrict_of_le_one`, `localMaximal_restrict_of_le_one`,
   `lintegral_bdist_sq_restrict` (declared in `Theorem31.lean`; if M06 declares the same facts, keep one
   copy and tell me the name). M06 could equally state them with the hypothesis `hμ` instead of
   `[SFinite μ]`.
2. **M07 — expected signature:**
   ```lean
   theorem section33 (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
       (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
       (hu : MemLp u (ENNReal.ofReal p) (volume.restrict Ω)) (hΔ : IsWeakLaplacian Ω u μ) :
       ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞
   ```
3. **`Theorem31.lean` imports:** add `import BrunaOrtegaCerda.Section32` (M06) and
   `import BrunaOrtegaCerda.Section33` (M07) when they are merged (both must be importable from a plain
   file, which is always the case).
4. **Root file:** `import BrunaOrtegaCerda.Section35`, `import BrunaOrtegaCerda.Theorem31`.
5. **README §3:** M09 files `Section35.lean`, `Theorem31.lean` (both plain, since M08's
   `Theorem34.lean` is plain); dependency graph `M09 ◄─ M01 M02 M05 M06 M07 M08`.
6. **M00:** `localPotential_eq_measure_ball` (`n = 2`: `T_λμ(x) = μ(B(x, λδ(x)))`) is declared in
   `Section35.lean`; it would fit in `Basic.lean` (owner's decision).
