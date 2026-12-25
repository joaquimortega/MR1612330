# M10 — Theorem 3.5 for the unit ball

> **Note (December 2026).** General bounded `C²` domains are now proved in M18 (`theorem3_5`,
> `isCarlesonOn_iff_cond3_of_isC2Domain`). The Carleson lemmas of §2 were generalized and moved to `Domain/Carleson.lean`;
> `Ball/Carleson.lean` keeps only the case of the ball (NOTEBOOK I-08). The scope below, the file table and the rows "not formalized"
> and "open" of §7 describe the state before M18.

**Paper pages.** §3.6, journal pp. 580–581 (PDF pp. 11–12), TeX l. 576–637: Green function and Poisson kernel estimates,
conditions (2) and (3), Carleson measures, Theorem 3.5.

**Scope** (README §1). Theorem 3.5 is formalized for the **unit ball** `B = ball (0:E) 1` of `E`, for every
`n = finrank ℝ E ≥ 2`. For general smooth domains the paper relies on Green-function and Poisson-kernel estimates cited
from [Swe]; see §7 for what is and is not formalized of §3.6.

**Lean files** (all `module`s, `@[expose] public noncomputable section`, namespace `BrOC`):

| file | content | imports |
|---|---|---|
| `Ball/Green.lean` | `ballBracketSq`, `ballGreen`; Kelvin reflection, harmonicity of the regular part, representation formula; the kernel identity; far/near/`L¹` bounds; measurability | `MeanValue`, `Domain.Distance` |
| `Ball/Carleson.lean` | `σ`-finiteness on open sets; dyadic tail integral; Carleson bounds for interior balls; (3) ⟺ Carleson | `Basic`, `Domain.Boundary` |
| `Ball/Potential.lean` | `ballGreenPotential`; near/far parts; boundedness; Fubini integrability; `Δ G[μ] = μ` (sufficiency) | `Ball.Green`, `Ball.Carleson` |
| `Ball/Necessity.lean` | `convexRamp`; chain rule for `Δ`; `w_ζ`; the test functions; Carleson necessity; necessity of (2) on any set `Ω` | `MeanValue`, `Domain.Distance` |
| `Theorem35.lean` | `theorem3_5_ball` | `Ball.Potential`, `Ball.Necessity` |

**Depends on.**
- M00. `Defs.lean`: `IsTestFunction`, `IsWeakLaplacian`, `bdist`, `IsCarlesonOn`. `Basic.lean` (rv6 F2: `IsRadonOn`
  lives there now and is not used here): `closedBall_subset_of_lt_bdist`, `bdist_ball_zero_one`, `sigmaFinite_restrict`
  (replaces this module's former `sigmaFinite_restrict_of_isOpen`, rv6 F4), `ennreal_rpow_le_rpow_of_nonpos` (the
  shared `ℝ≥0∞` antitonicity, rv6 F1/F4), `lowerSemicontinuous_lintegral`, `lowerSemicontinuous_measure_ball`.
- M01:
  - `fundSol`, `fundProfile`, `fundSol_eq_fundProfile`, `hasDerivAt_fundProfile`, `fundSol_sub_comm`, `contDiffOn_fundSol`,
    `laplacian_fundSol`, `locallyIntegrable_fundSol`, `integral_fundSol_mul_laplacian`;
  - `laplacian_comp_smul`, `laplacian_comp_sub_right`, `laplacian_comp_normSq`, `laplacian_mul`,
    `laplacian_eq_sum_fderiv_fderiv`, `laplacian_eq_zero_of_notMem_tsupport`, `integral_mul_laplacian_eq`;
  - `sphereArea`, `sphereArea_pos`, `volume_real_ball_eq`, `lintegral_compl_ball_edist_rpow`;
  - `mollify`, `mollifier`, `mollifier_nonneg`, `mollifier_eq_zero`, `integral_mollifier`, `integrable_mollifier_mul`.
- M02:
  - `IsTestFunction.contDiff`, `.laplacian`, `.integrable`, `integrable_mul_of_locallyIntegrableOn`;
  - `isWeakLaplacian_zero_of_harmonicOnNhd`, `IsWeakLaplacian.locallyIntegrableOn`;
  - `lintegral_measure_ball_mul_rpow_eq` (layer cake), `exists_ae_lintegral_measure_ball_le` (mean-value inequality,
    condition (2) form).
- M05:
  - `Distance.lean`: `bdist_nonneg`, `continuous_bdist`, `measurable_bdist`, `exists_mem_frontier_dist_eq_bdist`;
  - `Boundary.lean`: `ofReal_rpow_neg_le_tsum_Iio`, `tsum_ofReal_mul_geometric`.
- Mathlib (names verified with `grep`; note that Mathlib renamed `enorm_*` to `eNorm_*` on 2026-11-06, old names are
  deprecated aliases):
  - Laplacian and harmonic: `InnerProductSpace.laplacian_const`, `InnerProductSpace.laplacian_congr_nhds`,
    `InnerProductSpace.HarmonicAt`, `HarmonicOnNhd`, `HarmonicOnNhd.contDiffOn`;
  - geometry: `frontier_ball`, `exists_norm_eq`, `norm_sub_sq_real`, `real_inner_self_eq_norm_sq`,
    `OrthonormalBasis.sum_inner_mul_inner`, `InnerProductSpace.toDual_symm_apply`, `gradient`;
  - calculus: `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`,
    `contDiff_infty_iff_deriv`, `contDiff_iff_contDiffAt`, `ContDiffAt.congr_of_eventuallyEq`, `Monotone.deriv_nonneg`;
  - smooth transition: `Real.smoothTransition.zero_of_nonpos`, `.one_of_one_le`, `.nonneg`, `.le_one`, `.contDiff`,
    `.monotone`;
  - lintegral: `lintegral_tsum`, `lintegral_iUnion_le`, `lintegral_union_le`, `lintegral_mono_set`, `setLIntegral_mono'`,
    `setLIntegral_const`, `setLIntegral_congr_fun`, `lintegral_liminf_le`, `withDensity_apply`,
    `setLIntegral_withDensity_eq_setLIntegral_mul`, `Measure.restrict_restrict`, `Measure.restrict_apply`;
  - products: `lintegral_prod_symm`, `integral_integral_swap`, `MeasureTheory.StronglyMeasurable.integral_prod_right`;
  - Bochner: `eNorm_integral_le_lintegral_eNorm`, `ofReal_integral_eq_lintegral_ofReal`,
    `integral_eq_lintegral_of_nonneg_ae`, `integral_mul_const`, `MeasureTheory.integral_sub_left_eq_self`,
    `setIntegral_eq_integral_of_forall_compl_eq_zero` (`Bochner/Set.lean`), `IntegrableOn.of_bound`,
    `IntegrableOn.locallyIntegrableOn`, `Continuous.integrable_of_hasCompactSupport`;
  - power functions: `intervalIntegral.integrableOn_Ioo_rpow_iff` (`0 < t → (IntegrableOn (·^s) (Ioo 0 t) ↔ −1 < s)`),
    `lintegral_ofReal_ne_top_iff_integrable`, `Real.rpow_le_rpow_of_nonpos` (there is no
    `ENNReal.rpow_le_rpow_of_nonpos`; use M00's `ennreal_rpow_le_rpow_of_nonpos`), `ENNReal.ofReal_rpow_of_pos`,
    `ENNReal.rpow_ne_top_of_ne_zero`,
    `ENNReal.continuous_mul_const`, `ENNReal.ofReal_div_of_pos`;
  - semicontinuity and measures: `LowerSemicontinuous.isOpen_preimage`, `LowerSemicontinuous.inf`,
    `IsOpen.lowerSemicontinuous_indicator`, `Continuous.comp_lowerSemicontinuous`, `IsOpen.measure_eq_zero_iff`,
    `exists_pos_lt_subset_ball`, `nontrivial_of_ne`, `Module.nontrivial_of_finrank_pos`.

**Provides.**

| Lean name | content | used by |
|---|---|---|
| `theorem3_5_ball` | **Theorem 3.5** for the unit ball | main result |
| `isCarlesonOn_iff_cond3` | §3.6: (3) ⟺ `δ dμ` Carleson (unit ball, every `λ`, **any** `μ`: no local finiteness, rv6 F7) | claim of p. 581 |
| `exists_cond2_of_bounded` | necessity of (2) on **any** `Ω` (no openness, rv6 F8) | claim of p. 581; M09 if useful |
| `ballGreen`, `integral_ballGreen_mul_laplacian`, the kernel estimates | Green function of the ball | anyone working on `B` |
| `lintegral_compl_ball_edist_rpow_le` | tail integral for an arbitrary measure | M08/M09 (Schur-type sums) |
| `laplacian_real_comp`, `integral_laplacian_eq_zero` | chain rule for `Δ`; `∫ ΔΦ = 0` | anyone |

**Notation.** `B = ball (0:E) 1`, `n = finrank ℝ E`, `σ = σ_n = sphereArea E`, `V₁ = volume B = ofReal(σ/n)`,
`δ = bdist B` (`δ(x) = 1 − ‖x‖` on `B`, `bdist_ball_zero_one`), `ν = μ.withDensity (ofReal ∘ δ)` (so
`ν(s) = ∫⁻_s δ dμ` for measurable `s`), `Γ̃ = fundProfile E` (so `Γ(x) = Γ̃(‖x‖²)`),
`w(s) = ofReal(s)^{1−n}` (the kernel of condition (2)), `[x, y]² = ballBracketSq x y`.

---

## 0. Overview

**Statement** (`theorem3_5_ball`). Let `n ≥ 2`, `μ` finite on the compact subsets of `B`, and `0 < λ < 1`. There is
`u` with `|u| ≤ C` a.e. on `B` and `Δu = μ` weakly on `B` iff
- `δ dμ` is Carleson on `B` (`IsCarlesonOn B ν`), and
- (2) `∫₀^{λδ(x)} μ(B(x,r)) r^{1−n} dr ≤ C` for all `x ∈ B`.

This matches the printed (2) (p. 581, TeX l. 613–616; checked on the render): `∫_0^{λδ(x)} μ(B(x,r))/r^{n−1} dr ≤ C`,
`x ∈ Ω`. Open versus closed balls is irrelevant, since `r ↦ μ(B(x,r))` has countably many jumps. `λ < 1` is fixed
(p. 581, "Fixed λ < 1"); the theorem holds for each `λ ∈ (0,1)`, which shows the independence of `λ`.

**The paper's route** (p. 581).
- Every bounded subharmonic `u` has the Green decomposition `u = P[u|∂Ω] + G_Ω[μ]`.
- The Poisson integral is bounded, so the question is when `G_Ω[μ]` is bounded.
- With the estimates `|G_Ω| ∼ |x−y|^{2−n}` (`log` if `n = 2`) for `|x − y| ≤ λδ(x)`, and `|G_Ω| ∼ δ(x)δ(y)/|x − y|ⁿ`
  otherwise, the near part is bounded iff (2) holds, and the far part iff (3) holds.
- (3) ⟺ Carleson by "a simple doubling argument".

**The formalization** (NOTEBOOK N10-2, N10-3) uses neither the Green decomposition of a bounded subharmonic function
(Riesz decomposition, boundary values) nor the lower Green estimates.

- **Green function** (§1). The explicit Green function of the ball comes from Kelvin reflection,
  `G(x, y) = Γ̃(‖x − y‖²) − Γ̃([x,y]²)` with `[x,y]² = ‖x − y‖² + (1 − ‖x‖²)(1 − ‖y‖²)`. A **single identity for all
  `n`** (from `Γ̃'(t) = t^{−n/2}/(2σ)`):

  `−G(x, y) = σ⁻¹ ∫_{‖x−y‖}^{[x,y]} s^{1−n} ds`   (`x ≠ y` in `B̄`).

  It gives the far bound `|G| ≤ (2/σ)δ(x)δ(y)|x−y|^{−n}` and the near bound `|G| ≤ C ∫_{|x−y|}^{λδ(x)} s^{1−n} ds` on
  `|x − y| < (λ/2)δ(x)`. The near bound is the **inner kernel of the layer-cake form of (2)**
  (`lintegral_measure_ball_mul_rpow_eq`, M02). For `n = 2` it reads `≲ 1 + log(λδ(x)/|x−y|)`, the corrected form of the
  printed estimate (E-20, NOTEBOOK N10-1).
- **Sufficiency** (§3). The solution is the Green potential `u = G[μ] = ∫_B G(·, y) dμ(y)` (`≤ 0`; with
  `Γ = fundSol`, `ΔΓ = +δ₀`, there is no sign change).
  - Near part (`|x − y| < (λ/2)δ(x)`) ≤ `C ·` (2).
  - Far part ≤ `C ·` (3) at `λ/2` ≤ `C'` by Carleson.
  - `Δ G[μ] = μ` follows from `∫ G(x, y)ΔΦ(x) dx = Φ(y)` (M01's representation formula plus harmonicity of the
    reflected term) and Fubini. Fubini is justified by the Carleson property (`∫_B δ dμ < ∞`) and local finiteness.
  - Splitting at `λδ/2` instead of `λδ` avoids the covering argument of E-20: on `B(x, λδ(x)/2)` the extra piece
    `∫_{λδ}^{[x,y]} s^{1−n}` is dominated by `∫_{|x−y|}^{λδ} s^{1−n}`.
- **Necessity of (2)** (§5), on any `Ω` (openness not needed, rv6 F8). Take M02's a.e. mean-value inequality with `R = √λ δ(x)`; then
  `u * η_R ≤ M` gives the bound a.e. Lower semicontinuity of the left side upgrades it to every `x` (M02 N2-2).
- **Necessity of Carleson** (§4). For `ξ ∈ ∂B` and `r > 0`, let `ζ = (1 + r)ξ` and
  `w_ζ(y) = (1 − ‖y‖²)‖y − ζ‖^{−n}`. This function is superharmonic, `Δw_ζ = −2n(‖ζ‖² − 1)‖y − ζ‖^{−n−2}`, vanishes
  on `∂B` and is `≥ δ(y)(2r)^{−n}` on `B(ξ, r) ∩ B`. The test functions are `Φ_ε = ε · convexRamp(w_ζ/ε)` with a smooth
  convex ramp.
  - Convexity gives `ΔΦ_ε ≥ −1_B |Δw_ζ|`, and `∫ ΔΦ_ε = 0`, so `∫ |ΔΦ_ε| ≤ 2 ∫_B |Δw_ζ| ≤ 2nσ(2 + r)/r`.
  - Hence `∫ Φ_ε dμ = ∫ u ΔΦ_ε ≤ M ∫|ΔΦ_ε|`.
  - Fatou as `ε → 0` gives `∫_{B(ξ,r)∩B} δ dμ ≤ 2^{n+3} M n σ r^{n−1}`.

  No boundary-layer volume estimate is needed.
- **(3) ⟺ Carleson** (§2) is formalized for the ball (`isCarlesonOn_iff_cond3`), although only Carleson ⇒ (3) is used.

All constants are explicit.

---

## 1. `Ball/Green.lean`

Throughout: `x, y ∈ B̄` means `‖x‖ ≤ 1`, `‖y‖ ≤ 1`. Put `r = ‖x − y‖` and `A = (1 − ‖x‖²)(1 − ‖y‖²) ≥ 0` (on `B̄`).
Then `[x,y]² = r² + A ≥ r²`, and `b := √[x,y]² ≥ r`.

### 1.1 `ballBracketSq_eq_norm_sq` (`y ≠ 0`)
`‖‖y‖x − ‖y‖⁻¹y‖² = ‖y‖²‖x‖² − 2⟪x, y⟫ + 1`, using `norm_sub_sq_real`, `norm_smul`, `inner_smul_left`,
`inner_smul_right`, `real_inner_self_eq_norm_sq` and `‖y‖ · ‖y‖⁻¹ = 1`.
Also `[x,y]² = ‖x‖² − 2⟪x,y⟫ + ‖y‖² + 1 − ‖x‖² − ‖y‖² + ‖x‖²‖y‖²` (by `norm_sub_sq_real` and expansion). The two
agree (`field_simp`, `ring`).

### 1.2 `ballGreen_eq_fundSol_sub`
Unfold `ballGreen` and rewrite `fundSol_eq_fundProfile (x − y)` backwards.

### 1.3 `harmonicOnNhd_ballGreenReg` (`y ∈ B`)
Let `h(x) := Γ̃([x,y]²)`.

*Case `y = 0`.* `[x,0]² = ‖x‖² + (1 − ‖x‖²) = 1` (`simp`), so `h` is constant (`funext`). For every `x`,
`HarmonicAt h x` holds by `contDiffAt_const` and `Filter.Eventually.of_forall` with `laplacian_const`.

*Case `y ≠ 0`.* Put `c := ‖y‖ ∈ (0, 1)` and `a := c⁻¹ • y`.
1. `h = fun x ↦ fundSol (c • x − a)`, by `funext`, §1.1 and `fundSol_eq_fundProfile`.
2. Let `U := {x | c • x − a ≠ 0}`. It is open (preimage of `{0}ᶜ` under a continuous map) and `B ⊆ U`: if `c • x = a`
   then `x = c⁻² • y` has norm `c⁻¹ > 1`.
3. For `x ∈ B`:
   - **`ContDiffAt ℝ 2 h x`.** Compose `contDiffOn_fundSol.contDiffAt (isOpen_compl_singleton.mem_nhds _)` with the
     affine map `x ↦ c • x − a` (`(contDiff_const.smul contDiff_id).sub contDiff_const`). Then use `.of_le`, with
     `2 ≤ ⊤`.
   - **`Δ h =ᶠ[𝓝 x] 0`.** For `x' ∈ U`, write `h = fun z ↦ g (c • z)` with `g z := fundSol (z − a)`.
     - `laplacian_comp_smul g c x'` gives `Δh x' = c² · Δg (c • x')`.
     - `laplacian_comp_sub_right fundSol a (c • x')` gives `Δg (c • x') = Δfundsol (c • x' − a)`.
     - That is `0` by `laplacian_fundSol` (`c • x' − a ≠ 0`).

     Since `U ∈ 𝓝 x`, `Filter.eventually_of_mem` concludes.

### 1.4 `integral_ballGreen_mul_laplacian` (`[Nontrivial E]`, `Φ` test function on `B`, `y ∈ B`)
1. By §1.2, `G(x, y) ΔΦ(x) = fundSol(x − y) ΔΦ(x) − h(x) ΔΦ(x)`, where `h` is as in §1.3 (`sub_mul`).
2. `integral_sub`. Both terms are integrable by `integrable_mul_of_locallyIntegrableOn` (M02) with `φ = ΔΦ`.
   `ΔΦ` is continuous with compact support in `B` (`hΦ.laplacian`).
   - For the first term: `z ↦ fundSol z · ΔΦ(z + y)` is integrable (`integrable_mul_of_locallyIntegrableOn` with
     `Ω = univ`, `u = fundSol` (`locallyIntegrable_fundSol.locallyIntegrableOn`), `φ = ΔΦ(· + y)`, continuous with
     compact support). Translate with `Integrable.comp_sub_right` (the additive version of `Integrable.comp_div_right`):
     `x ↦ fundSol(x − y) ΔΦ(x − y + y)`, and `sub_add_cancel`.
   - For the second take `Ω = B` and `u = h`, which is continuous on `B` (`(harmonicOnNhd_ballGreenReg hy).contDiffOn.continuousOn`),
     hence `LocallyIntegrableOn h B` (`ContinuousOn.locallyIntegrableOn isOpen_ball.measurableSet`).
3. First term: `fundSol(x − y) = fundSol(y − x)` (`fundSol_sub_comm`), so it equals `Φ y` by
   `integral_fundSol_mul_laplacian (hΦ.contDiff) hΦ.2.1 y` (M01).
4. Second term: `isWeakLaplacian_zero_of_harmonicOnNhd isOpen_ball (harmonicOnNhd_ballGreenReg hy)` gives
   `∫ h ΔΦ = ∫ Φ ∂0 = 0` (`integral_zero_measure`).

### 1.5 `fundProfile_sq_sub_fundProfile_sq` (`0 < a ≤ b`)
Let `f(s) := Γ̃(s²)`.
1. For `s > 0`, `HasDerivAt f (σ⁻¹ s^{1−n}) s`. The chain rule `(hasDerivAt_fundProfile (pow_pos hs 2)).comp s (hasDerivAt_pow 2 s)`
   gives the derivative `(2σ)⁻¹ (s²)^{−n/2} · (2s)`.
   - `(s²)^{−n/2} = s^{−n}` (`← Real.rpow_natCast`, `← Real.rpow_mul hs.le`).
   - `s^{−n} · s = s^{1−n}` (`Real.rpow_add hs`, `Real.rpow_one`).
   - The product equals `σ⁻¹ s^{1−n}` by `field_simp`. If `σ = 0`, both sides are `0` (`inv_zero`).
2. `intervalIntegral.integral_eq_sub_of_hasDerivAt`: every point of `uIcc a b = Icc a b` is `> 0`. Interval
   integrability holds because `s ↦ σ⁻¹ s^{1−n}` is continuous on `[a, b] ⊆ (0, ∞)`
   (`ContinuousOn.intervalIntegrable`, `ContinuousOn.rpow_const` or pointwise `Real.continuousAt_rpow_const`).
3. `intervalIntegral.integral_const_mul`.

No `Nontrivial` instance is needed (for `E` trivial both sides are `0`).

### 1.6 `ofReal_neg_ballGreen_eq` (`x ≠ y` in `B̄`)
1. `r > 0` (`norm_pos_iff`, `sub_ne_zero`).
2. `A ≥ 0`: `mul_nonneg` of `1 − ‖x‖² ≥ 0` and `1 − ‖y‖² ≥ 0` (`pow_le_one₀`).
3. `b ≥ r` (`Real.le_sqrt`), and `b² = [x,y]²` (`Real.sq_sqrt`).
4. So `−G = Γ̃(b²) − Γ̃(r²) = σ⁻¹ ∫_r^b s^{1−n}` (§1.5).
5. Pass to `ℝ≥0∞`:
   - `ENNReal.ofReal_mul` (`σ⁻¹ ≥ 0`: `sphereArea_pos.le`, with `Nontrivial E` from `nontrivial_of_ne x y hxy`);
   - `intervalIntegral.integral_of_le`, `integral_Ioc_eq_integral_Ioo`;
   - `ofReal_integral_eq_lintegral_ofReal` (integrable on `Ioo r b`: continuous on `Icc r b`, `ContinuousOn.integrableOn_Icc`,
     `.mono_set Ioo_subset_Icc_self`; nonnegative: `Real.rpow_nonneg`);
   - pointwise `ofReal(s^{1−n}) = ofReal(s)^{1−n}` for `s > 0` (`ENNReal.ofReal_rpow_of_pos`, `setLIntegral_congr_fun measurableSet_Ioo`).

### 1.7 `ballGreen_nonpos` (`x ≠ y` in `B̄`)
`−G = σ⁻¹ ∫_r^b s^{1−n} ≥ 0` (§1.5; `inv_nonneg`, `intervalIntegral.integral_nonneg` with `r ≤ b` and `Real.rpow_nonneg`).

### 1.8 `enorm_ballGreen_le_far` (`x ≠ y` in `B̄`)
Get `Nontrivial E` from `hxy`. First the real inequality
`−G ≤ (2/σ)(1 − ‖x‖)(1 − ‖y‖) r^{−n}`:
1. `−G = σ⁻¹ ∫_r^b s^{1−n} ≤ σ⁻¹ (b − r) r^{1−n}`, by `intervalIntegral.integral_mono_on` (`s^{1−n} ≤ r^{1−n}` for
   `s ≥ r`, `Real.rpow_le_rpow_of_nonpos`, `1 − n ≤ 0`) and `intervalIntegral.integral_const`.
2. `b − r = A/(b + r) ≤ A/(2r)`, since `(b − r)(b + r) = b² − r² = A` and `b + r ≥ 2r > 0`.
3. `A ≤ 4(1 − ‖x‖)(1 − ‖y‖)`, since `1 − ‖x‖² = (1 − ‖x‖)(1 + ‖x‖) ≤ 2(1 − ‖x‖)` (`nlinarith`; both factors `≥ 0`).
4. So `−G ≤ σ⁻¹ r^{1−n} · 2(1 − ‖x‖)(1 − ‖y‖)/r = (2/σ)(1−‖x‖)(1−‖y‖) r^{−n}`, using `r^{1−n}/r = r^{−n}` (`Real.rpow_sub_one`).

Then `‖G‖ₑ = ofReal(−G)`, by `Real.eNorm_eq_ofReal_abs` and `abs_of_nonpos` (§1.7). Split the `ofReal` of the product
(`ENNReal.ofReal_mul`, all factors `≥ 0`), and `ofReal(r^{−n}) = edist x y ^ (−n)` (`edist_dist`, `dist_eq_norm`,
`ENNReal.ofReal_rpow_of_pos`).

### 1.9 Helpers of the near bound

**`lintegral_Ioo_zero_ofReal_rpow_eq_top`** (`q ≤ −1`, `ρ > 0`). Suppose `∫⁻_{Ioo 0 ρ} ofReal(s)^q < ⊤`.
1. On `Ioo 0 ρ`, `ofReal(s)^q = ofReal(s^q)` (`ENNReal.ofReal_rpow_of_pos`, `setLIntegral_congr_fun measurableSet_Ioo`).
2. `lintegral_ofReal_ne_top_iff_integrable` (measurable, nonnegative on the set) then gives
   `IntegrableOn (·^q) (Ioo 0 ρ)`.
3. This contradicts `intervalIntegral.integrableOn_Ioo_rpow_iff hρ`, which requires `−1 < q`.

(rv6 F4: this is M03's `Harmonic.lintegral_Ioo_rpow_eq_top` with the integrand `ofReal (s ^ q)` instead of
`ofReal s ^ q`; the two agree on `Ioo 0 ρ` by `ENNReal.ofReal_rpow_of_pos`. M03's file is plain and cannot be
imported by this module, so both stay, with cross-reference docstrings.)

**`lintegral_Ioo_rpow_le_of_le_mul`** (`q ≤ 0`, `0 ≤ r < ρ/2`, `1 ≤ K`, `b ≤ Kρ`). Write `w(s) = ofReal(s)^q`. Note
`ρ > 0`.
1. `Ioo r b ⊆ Ioo r ρ ∪ Ico ρ (Kρ)`, so `∫⁻_{Ioo r b} w ≤ ∫⁻_{Ioo r ρ} w + ∫⁻_{Ico ρ (Kρ)} w` (`lintegral_mono_set`,
   `lintegral_union_le`).
2. `∫⁻_{Ico ρ (Kρ)} w ≤ ofReal(ρ)^q · ofReal((K − 1)ρ)`: `w(s) ≤ ofReal(ρ)^q` for `s ≥ ρ`
   (`ennreal_rpow_le_rpow_of_nonpos`, M00, `0 < ofReal ρ ≤ ofReal s`); then `setLIntegral_mono'`, `setLIntegral_const`,
   `Real.volume_Ico`.
3. `∫⁻_{Ioo r ρ} w ≥ ∫⁻_{Ioo (ρ/2) ρ} w ≥ ofReal(ρ)^q · ofReal(ρ/2)`: `Ioo (ρ/2) ρ ⊆ Ioo r ρ`, and
   `w(s) ≥ ofReal(ρ)^q` for `0 < s ≤ ρ`.
4. By 2–3, `∫⁻_{Ico ρ Kρ} w ≤ ofReal(2(K − 1)) ∫⁻_{Ioo r ρ} w`, since `(K − 1)ρ = 2(K − 1) · ρ/2`
   (`ENNReal.ofReal_mul`, `K − 1 ≥ 0`).
5. Total: `(1 + ofReal(2(K − 1))) ∫⁻_{Ioo r ρ} w = ofReal(2K − 1) ∫⁻_{Ioo r ρ} w` (`ENNReal.ofReal_add`,
   `ENNReal.ofReal_one`, `add_mul`, `one_mul`).

**`sqrt_ballBracketSq_le`** (`0 < λ < 1`, `‖x‖ < 1`, `r := ‖x − y‖ < (λ/2)d`, `d := 1 − ‖x‖`). Put `ρ := λd`.
1. `‖y‖ ≤ ‖x‖ + r < 1` (`norm_le_norm_add_norm_sub'` or the triangle inequality), so both factors of `A` are `≥ 0`.
2. `1 − ‖x‖² = d(1 + ‖x‖) ≤ 2d`.
3. `1 − ‖y‖² ≤ 2(1 − ‖y‖) ≤ 2(d + r) ≤ 3d`, since `r < λd/2 ≤ d/2`.
4. `[x,y]² = r² + A ≤ ρ²/4 + 6d² = (1/4 + 6/λ²)ρ²` (`d = ρ/λ`; `field_simp`, `nlinarith`).
5. `√[x,y]² ≤ √((1/4 + 6/λ²)ρ²) = √(1/4 + 6/λ²) · ρ` (`Real.sqrt_le_sqrt`, `Real.sqrt_mul`, `Real.sqrt_sq`, `ρ ≥ 0`).

### 1.9′ `exists_enorm_ballGreen_le_near` (`n ≥ 2`, `0 < λ < 1`)
**Constants.** `K := √(1/4 + 6/λ²)`. Then `K ≥ 1`, since `K² ≥ 6` (`Real.le_sqrt`). Put `C := σ⁻¹(2K − 1) > 0`, where
`σ > 0` because `Nontrivial E` follows from `hn`.

Fix `x ∈ B`. Put `d := δ(x) = 1 − ‖x‖ > 0` (`bdist_ball_zero_one`), `ρ := λd` and `r := ‖x − y‖ < ρ/2`.

*Case `y = x`.* `r = 0`, and `∫⁻_{Ioo 0 ρ} w = ⊤` by `lintegral_Ioo_zero_ofReal_rpow_eq_top` (`1 − n ≤ −1`, `ρ > 0`).
Since `ofReal C ≠ 0`, the right side is `⊤` (`ENNReal.mul_top`).

*Case `y ≠ x`.* Then `‖y‖ < 1`, as in `sqrt_ballBracketSq_le`.
1. `‖G‖ₑ = ofReal(−G) = ofReal(σ⁻¹) ∫⁻_{Ioo r b} w` with `b = √[x,y]²` (§1.6, §1.7, `Real.eNorm_eq_ofReal_abs`,
   `abs_of_nonpos`).
2. `b ≤ Kρ` (`sqrt_ballBracketSq_le`).
3. `lintegral_Ioo_rpow_le_of_le_mul` with `q = 1 − n ≤ 0` gives `∫⁻_{Ioo r b} w ≤ ofReal(2K − 1) ∫⁻_{Ioo r ρ} w`.
4. `ofReal(σ⁻¹) ofReal(2K − 1) = ofReal C` (`ENNReal.ofReal_mul`).

### 1.10 `lintegral_enorm_ballGreen_le` (`[Nontrivial E]`, `y ∈ B`)
1. For `x ∈ B`, `x ≠ y`: `‖G x y‖ₑ ≤ ofReal(σ⁻¹) ∫⁻_{Ioo ‖x−y‖ 3} w`. Indeed `[x,y]² = r² + A ≤ 4 + 1 < 9`, so
   `b ≤ 3`; then use §1.6 and `lintegral_mono_set`.
   The point `x = y` is a null set (`measure_singleton`), so the bound holds `volume.restrict B`-a.e.
   (`ae_restrict_of_ae`, `ae_restrict_mem`).
2. `lintegral_mono_ae`, `lintegral_const_mul'`, and `lintegral_mono_set` with `B ⊆ ball y 3` (`‖x − y‖ < 2`) and
   `norm_sub_rev` give `∫⁻_B ‖G‖ₑ ≤ ofReal(σ⁻¹) ∫⁻_{x ∈ ball y 3} ∫⁻_{Ioo ‖y−x‖ 3} w`.
3. `lintegral_measure_ball_mul_rpow_eq volume y 3` (M02) turns this into `∫⁻_{t ∈ Ioo 0 3} vol(B(y,t)) w(t)`.
4. `vol(B(y,t)) = ofReal(tⁿ) V₁` (`Measure.addHaar_ball_of_pos`), and `ofReal(tⁿ) · ofReal(t)^{1−n} = ofReal t` for
   `t > 0` (`ENNReal.ofReal_pow`, `ENNReal.rpow_natCast`, `← ENNReal.rpow_add`). Hence the integral is
   `V₁ ∫⁻_{Ioo 0 3} ofReal t = V₁ ofReal(9/2)`, by `ofReal_integral_eq_lintegral_ofReal` backwards and `integral_id`
   (the root name; there is no `intervalIntegral.integral_id`, rv6 F1).
5. `V₁ = ofReal(σ/n)`, by `volume_real_ball_eq 0 zero_le_one`, `ENNReal.ofReal_toReal measure_ball_lt_top.ne`.
   Total: `ofReal(σ⁻¹) ofReal(σ/n) ofReal(9/2) = ofReal(9/(2n))` (`ENNReal.ofReal_mul`, `field_simp`, `σ > 0`).

### 1.11 `measurable_ballGreen`
`fundProfile E` is measurable: `by_cases h : finrank ℝ E = 2` and `simp [fundProfile, h]`. The two branches are
`Real.measurable_log.div_const _` and `((measurable_id.pow_const _).neg).div_const _`.
The maps `(x, y) ↦ ‖x − y‖²` and `(x,y) ↦ [x,y]²` are continuous (`continuous_fst`, `continuous_snd`, `continuous_norm`),
hence measurable. Combine with `Measurable.comp` and `Measurable.sub`.

---

## 2. `Ball/Carleson.lean`

### 2.1 `sigmaFinite_restrict_of_isOpen` — deleted (rv6 F4)
It had the same statement as M06's `sigmaFinite_restrict`. The shared lemma is now M00's
`BrOC.sigmaFinite_restrict (hΩo : IsOpen Ω) (hμ) : SigmaFinite (μ.restrict Ω)` (`Basic.lean`, M00 §4.4); this
module uses it as `sigmaFinite_restrict isOpen_ball hμ`.

### 2.2 `lintegral_compl_ball_edist_rpow_le` (any `ν`; `ρ > 0`, `a < s`, `0 ≤ s`, `K ≥ 0`)
1. For `y ∉ ball x ρ`, `d := dist x y ≥ ρ` and `edist x y = ofReal d` (`edist_dist`). M05's
   `ofReal_rpow_neg_le_tsum_Iio (γ := s) hs hρ hρd` gives
   `ofReal(d)^{−s} ≤ ∑' k, ofReal((2^k ρ)^{−s}) · 1[d < 2^{k+1}ρ]`.
2. `setLIntegral_mono'` (`measurableSet_ball.compl`), `lintegral_tsum` (each term is a constant times the indicator of a
   measurable set composed with `dist x ·`) and `lintegral_const_mul` give
   `∫⁻ ≤ ∑' k, ofReal((2^kρ)^{−s}) ∫⁻_{(ball x ρ)ᶜ} 1[dist x y < 2^{k+1}ρ] dν`.
3. The inner integral is `≤ ν(ball x (2^{k+1}ρ))`: the integrand is the indicator of that ball (`dist_comm`), then
   `setLIntegral_le_lintegral`, `lintegral_indicator_one`. By `h` it is `≤ ofReal(K (2^{k+1}ρ)^a)`, since
   `2^{k+1}ρ ≥ ρ`.
4. `ofReal((2^kρ)^{−s}) ofReal(K(2^{k+1}ρ)^a) = ofReal(K 2^a ρ^{a−s} (2^{a−s})^k)` (`ENNReal.ofReal_mul`,
   `Real.mul_rpow`, `Real.rpow_natCast`, `Real.rpow_add`; `ring`).
5. `tsum_ofReal_mul_geometric` (M05) with `A = K 2^a ρ^{a−s} ≥ 0` and `q = 2^{a−s} ∈ [0, 1)`
   (`Real.rpow_lt_one_of_one_lt_of_neg`) gives `ofReal(A/(1 − q))`, which is the claim (`ring`).

### 2.3 `IsCarlesonOn.exists_measure_ball_inter_le` (`[Nontrivial E]`, `κ > 0`)
Let `C₀` come from `h`. Put `C := max C₀ 0 · (1 + κ⁻¹)^{n−1} ≥ 0`. Fix `x ∈ B` and `t ≥ κδ(x)`.
1. `t > 0`, since `δ(x) > 0`.
2. `B ≠ univ`: a vector of norm `2` (`exists_norm_eq`) is not in `B`. `exists_mem_frontier_dist_eq_bdist` gives
   `ξ ∈ frontier B` with `dist x ξ = δ(x)`.
3. `ball x t ⊆ ball ξ R` with `R := (1 + κ⁻¹)t`: `dist y ξ ≤ dist y x + dist x ξ < t + δ(x) ≤ t + t/κ`.
4. `ν(ball x t ∩ B) ≤ ν(ball ξ R ∩ B) ≤ ofReal(C₀ R^{n−1}) ≤ ofReal(max C₀ 0 · R^{n−1}) = ofReal(C t^{n−1})`
   (`measure_mono`, `inter_subset_inter_left`, `Real.mul_rpow`).

### 2.4 `cond3_of_isCarlesonOn` (`[Nontrivial E]`, no local finiteness needed)
Let `C_g ≥ 0` come from §2.3 with `κ = λ`. Put `C₃ := 2ⁿ C_g/λ`. Fix `x ∈ B`, with `d := δ(x) > 0` and `ρ := λd`.
1. Pull out `ofReal d` (`lintegral_const_mul'`, `ofReal d ≠ ⊤`; `mul_comm`, `mul_assoc`).
2. Let `ν' := ν.restrict B`. Then
   `∫⁻_{B ∖ ball x ρ} edist^{−n} · ofReal δ dμ = ∫⁻_{(ball x ρ)ᶜ} edist^{−n} dν'`:
   - `Measure.restrict_restrict measurableSet_ball.compl`;
   - `setLIntegral_withDensity_eq_setLIntegral_mul μ (measurable δ) (measurable edist^{−n}) (measurable set)`;
   - `(ball x ρ)ᶜ ∩ B = B ∖ ball x ρ`.
3. `ν'(ball x t) = ν(ball x t ∩ B) ≤ ofReal(C_g t^{n−1})` for `t ≥ ρ` (`Measure.restrict_apply measurableSet_ball`,
   §2.3).
4. §2.2 with `a = n − 1`, `s = n ≥ 0` gives `≤ ofReal(2^{n−1}/(1 − 2^{−1}) · C_g ρ^{−1}) = ofReal(2ⁿC_g/(λd))`.
5. `ofReal d · ofReal(2ⁿ C_g/(λd)) = ofReal C₃` (`ENNReal.ofReal_mul`, `field_simp`).

### 2.5 (3) ⇒ Carleson

**`lintegral_bdist_lt_top_of_isCarlesonOn`** (`[Nontrivial E]`).
1. Take a unit vector `ξ₀` (`exists_norm_eq`). Then `ξ₀ ∈ frontier B` (`frontier_ball 0 one_ne_zero`,
   `mem_sphere_zero_iff_norm`).
2. `B ⊆ ball ξ₀ 2`, so `B = ball ξ₀ 2 ∩ B`.
3. `∫⁻_B ofReal δ dμ = ν(ball ξ₀ 2 ∩ B)` (`withDensity_apply`, measurable set) `≤ ofReal(C 2^{n−1}) < ⊤`.

**`measure_ball_inter_le_of_cond3`** (`[Nontrivial E]`, `ξ ∈ frontier B`, `0 < r < 1`; any `C`). Let
`κ := (1 − λ)/(1 + λ) ∈ (0, 1)`, so `‖ξ‖ = 1`. Recall `ν(s) = ∫⁻_s ofReal δ dμ` (`withDensity_apply`). Put
`x := (1 − r)ξ ∈ B`, so `δ(x) = r` (`bdist_ball_zero_one`, `norm_smul`). Then
`ball ξ r ∩ B ⊆ S₁ ∪ ball x (λr)`, with `S₁ := (B ∖ ball x (λr)) ∩ ball ξ r`.
1. On `S₁`: `dist x y ≤ dist x ξ + dist ξ y < 2r`. The integrand of (3) at `x` is
   `≥ ofReal r · ofReal δ(y) · ofReal(2r)^{−n}` (`ennreal_rpow_le_rpow_of_nonpos`, M00). So
   `ofReal r · ofReal(2r)^{−n} · ν(S₁) ≤ ofReal C` (`setLIntegral_mono'`, `lintegral_mono_set`, `lintegral_const_mul'`),
   i.e. `ν(S₁) ≤ ofReal(2ⁿ C r^{n−1})`. If `C ≤ 0` both sides are `0`; otherwise divide (`ENNReal.mul_le_iff_le_inv`,
   `ENNReal.ofReal_mul`, `Real.rpow_natCast`, `Real.rpow_sub_one`).
2. On `ball x (λr) ⊆ B` (`λr < r = δ(x)`): put `x' := (1 − κr)ξ`, so `δ(x') = κr` and `dist x x' = (1 − κ)r`. For
   `y ∈ ball x (λr)`:
   - `dist x' y > (1 − κ − λ)r = λκr = λδ(x')`, using the identity `1 − κ − λ = λκ` (`field_simp; ring`). So
     `y ∈ B ∖ ball x' (λδ(x'))`.
   - `dist x' y < (1 − κ)r + λr ≤ 2r`.

   (3) at `x'` gives `ofReal(κr) ofReal(2r)^{−n} ν(ball x (λr)) ≤ ofReal C`, i.e.
   `ν(ball x (λr)) ≤ ofReal(2ⁿ κ⁻¹ C r^{n−1})`.
3. `measure_mono`, `measure_union_le`, `ENNReal.ofReal_add` (for `C ≥ 0`; for `C < 0` everything is `0`) give
   `ν(ball ξ r ∩ B) ≤ ofReal(2ⁿ(1 + κ⁻¹) C r^{n−1})`.

**`withDensity_ball_lt_top_of_cond3`** (`[Nontrivial E]`; no local finiteness of `μ`, rv6 F7: (3) alone bounds
`ν(B)`). `ν(B) ≤ ν(ball 0 λ) + ν(B ∖ ball 0 λ)` (`measure_union_le`, `B ⊆ ball 0 λ ∪ (B ∖ ball 0 λ)`).
- (3) at `0`: `δ(0) = 1` and `edist 0 y < 1` for `y ∈ B`, so the integrand is `≥ ofReal δ(y)`. Hence
  `ν(B ∖ ball 0 λ) ≤ ofReal C < ⊤` (`withDensity_apply`; `ball 0 (λ · 1) = ball 0 λ`).
- (3) at a point of depth `κ/2`. Let `κ := (1 − λ)/(1 + λ) ∈ (0, 1)`, `e` a unit vector (`Nontrivial E`,
  `exists_norm_eq E zero_le_one`) and `x₁ := (1 − κ/2) • e`. Then `‖x₁‖ = 1 − κ/2 < 1` and
  `δ(x₁) = κ/2` (`bdist_ball_zero_one`).
  - For `y ∈ ball 0 λ`: `‖x₁ − y‖ ≥ ‖x₁‖ − ‖y‖ > 1 − κ/2 − λ ≥ λκ/2 = λδ(x₁)`; the last inequality is
    `1 − λ ≥ κ(1 + λ)/2 = (1 − λ)/2` (`field_simp`, `nlinarith`). With `λ < 1`, `ball 0 λ ⊆ B ∖ ball x₁ (λδ(x₁))`.
  - For `y ∈ B`: `‖x₁ − y‖ < 2`, so `edist x₁ y ^ (−n) ≥ ofReal 2 ^ (−n)` (`ennreal_rpow_le_rpow_of_nonpos`, M00).
  - (3) at `x₁` and `lintegral_mono_set`/`lintegral_mono` give
    `ofReal(κ/2) · ofReal(2)^{−n} · ∫⁻_{ball 0 λ} ofReal δ dμ ≤ ofReal C`, i.e.
    `ν(ball 0 λ) ≤ ofReal(2^{n+1} C/κ) < ⊤` (`withDensity_apply _ measurableSet_ball`, `lintegral_const_mul'`,
    `ENNReal.le_div_iff_mul_le`).

  Hence `ν(B) ≤ ofReal C + ofReal(2^{n+1}C/κ) < ⊤`, for every `μ`. (The earlier route bounded `ν(ball 0 λ)` by
  `μ(closedBall 0 λ)` and needed `hμ`.)

**`isCarlesonOn_of_cond3`.** Obtain `C₃` from `h3` and put `C₃' := max C₃ 0`, so the hypothesis also holds with
`C₃'`. Let `N := (ν B).toReal` (finite by the previous lemma) and `C := max (2ⁿ(1 + κ⁻¹)C₃') N`. For `ξ ∈ frontier B`
and `r > 0`:
- `r < 1`: `measure_ball_inter_le_of_cond3` with `C₃'`, then `ENNReal.ofReal_le_ofReal` (`le_max_left`).
- `r ≥ 1`: `ν(ball ξ r ∩ B) ≤ ν(B) = ofReal N ≤ ofReal(C r^{n−1})` (`ENNReal.ofReal_toReal`, `Real.one_le_rpow`,
  `le_max_right`).

### 2.6 `isCarlesonOn_iff_cond3` (any `μ`)
`⟨cond3_of_isCarlesonOn · hlam, isCarlesonOn_of_cond3 hlam⟩` (no `hμ` since rv6 F7; `cond3_of_isCarlesonOn` never
needed it).

---

## 3. `Ball/Potential.lean` (sufficiency)

### 3.1 `exists_lintegral_ball_enorm_ballGreen_le` (near part; `hn`, `hμ`, `0 < λ < 1`)
Let `C` come from §1.9. Fix `x ∈ B`, with `d = δ(x)`, `ρ = λd < d`, `ρ' = (λ/2)d`.
1. For `y ∈ ball x ρ'`, `‖x − y‖ < ρ'` (`mem_ball`, `dist_eq_norm`, `norm_sub_rev`). So §1.9 bounds the integrand by
   `ofReal C · k(y)`, where `k(y) := ∫⁻_{Ioo ‖x−y‖ ρ} w`. Use `setLIntegral_mono'` (`measurableSet_ball`).
2. `∫⁻_{ball x ρ'} ofReal C · k ≤ ofReal C ∫⁻_{ball x ρ} k dμ` (`lintegral_const_mul'`, `lintegral_mono_set`,
   `ball_subset_ball`).
3. **Layer cake** (as in M02 §7). Let `μ' := μ.restrict (ball x ρ)`, a finite measure: `closedBall x ρ ⊆ B`
   (`closedBall_subset_of_lt_bdist`), it is compact, and `hμ` applies. Then `lintegral_measure_ball_mul_rpow_eq μ' x ρ`
   holds, with:
   - `μ'(ball x t) = μ(ball x t)` for `t ∈ Ioo 0 ρ` (`Measure.restrict_apply measurableSet_ball`,
     `inter_eq_left.2 (ball_subset_ball …)`, `setLIntegral_congr_fun measurableSet_Ioo`);
   - `μ'.restrict (ball x ρ) = μ'` (`Measure.restrict_restrict measurableSet_ball`, `inter_self`).

   So `∫⁻_{ball x ρ} k dμ = ∫⁻_{Ioo 0 ρ} μ(ball x t) w(t) dt`.

### 3.2 `exists_lintegral_compl_ball_enorm_ballGreen_le` (far part; `[Nontrivial E]`, Carleson)
Let `C₃` come from `cond3_of_isCarlesonOn hcarl` with `λ/2 ∈ (0,1)`. Put `C := (2/σ) C₃'` with `C₃' = max C₃ 0`.
Fix `x ∈ B`. For `y ∈ B ∖ ball x ((λ/2)δ(x))` we have `dist x y ≥ (λ/2)δ(x) > 0`, so `x ≠ y`, and §1.8 applies.
Since `1 − ‖·‖ = δ` on `B` (`bdist_ball_zero_one`):
`‖G x y‖ₑ ≤ ofReal(2/σ) · [ofReal δ(x) · ofReal δ(y) · edist x y^{−n}]`.
Integrate (`setLIntegral_mono'`, `measurableSet_ball.diff measurableSet_ball`, `lintegral_const_mul'`) and use (3):
the result is `≤ ofReal(2/σ) ofReal C₃' = ofReal C`.

### 3.3 `exists_lintegral_enorm_ballGreen_le` (bounded potential)
Let `C₂` come from `h2`, `C_n` from §3.1, `C_f` from §3.2. Put `C := max C_n 0 · max C₂ 0 + max C_f 0`. Fix `x ∈ B`.
- `B ⊆ ball x ρ' ∪ (B ∖ ball x ρ')`, so `∫⁻_B ≤ ∫⁻_{ball x ρ'} + ∫⁻_{B ∖ ball x ρ'}` (`lintegral_mono_set`,
  `lintegral_union_le`).
- The first integral is `≤ ofReal C_n · ofReal C₂` (§3.1 and `h2 x hx`), the second `≤ ofReal C_f`.
- Conclude with `ENNReal.ofReal_le_ofReal` and `ENNReal.ofReal_mul`, using `max`.

### 3.4 Integrability for Fubini

**`lintegral_closedBall_enorm_ballGreen_le`** (`η > 0`, `1 − η < ‖y‖ ≤ 1`).
- For `x ∈ closedBall 0 (1 − 2η)`: `‖x‖ ≤ 1 − 2η ≤ 1` and `dist x y ≥ ‖y‖ − ‖x‖ > η > 0`, so `x ≠ y`.
- §1.8 gives `‖G x y‖ₑ ≤ ofReal(2/σ) · ofReal(1 − ‖x‖) · ofReal(1 − ‖y‖) · edist x y^{−n}
  ≤ ofReal(2/σ) · ofReal(1 − ‖y‖) · ofReal(η)^{−n}`. Here `ofReal(1 − ‖x‖) ≤ 1`, and
  `edist x y ≥ ofReal η` gives `edist^{−n} ≤ ofReal(η)^{−n}` (`ennreal_rpow_le_rpow_of_nonpos`, M00).
- `setLIntegral_mono'` (`measurableSet_closedBall`), `setLIntegral_const`, and
  `volume (closedBall 0 (1 − 2η)) ≤ volume (closedBall 0 1)` (`measure_mono`, `closedBall_subset_closedBall`).
- If `1 − 2η < 0` the ball is empty and the integral is `0`.

**`integrable_ballGreen_mul_laplacian`** (`[Nontrivial E]`, `hμ`, Carleson, `Φ` test function on `B`). Let
`μ_B := μ.restrict B` (`σ`-finite by §2.1) and `K := tsupport Φ` (compact, `K ⊆ B`).
- `exists_pos_lt_subset_ball one_pos isClosed_tsupport hKB` gives `r' ∈ (0,1)` with `K ⊆ ball 0 r'`. Put
  `η := (1 − r')/2 > 0`, so `K ⊆ closedBall 0 (1 − 2η)`.
- Take `M_Φ` with `|ΔΦ| ≤ M_Φ` (`Continuous.bounded_above_of_compact_support`). Note `ΔΦ = 0` off `K`
  (`laplacian_eq_zero_of_notMem_tsupport`).

1. *Measurability.* `(measurable_ballGreen.mul (hΔΦcont.measurable.comp measurable_fst)).aestronglyMeasurable`.
2. *Finite integral.* `lintegral_prod_symm` gives
   `∫⁻ ‖G(x,y)ΔΦ(x)‖ₑ d(vol × μ_B) = ∫⁻_y ∫⁻_x ‖G(x,y)‖ₑ ‖ΔΦ(x)‖ₑ dx dμ_B`. Since
   `‖ΔΦ x‖ₑ ≤ (closedBall 0 (1 − 2η)).indicator (ofReal M_Φ) x`, this is `≤ ofReal M_Φ ∫⁻_y F(y) dμ_B` with
   `F(y) := ∫⁻_{x ∈ closedBall 0 (1−2η)} ‖G(x,y)‖ₑ`.
   Split `B ⊆ A₁ ∪ (B ∖ A₁)`, `A₁ := closedBall 0 (1 − η) ⊆ B` (`lintegral_union_le`).
   - On `A₁`: `F(y) ≤ ∫⁻_B ‖G(·,y)‖ₑ ≤ ofReal(9/(2n))` (§1.10, `closedBall 0 (1 − 2η) ⊆ B`). And `μ(A₁) < ∞` by `hμ`
     (`isCompact_closedBall`).
   - On `B ∖ A₁`: `F(y) ≤ volume (closedBall 0 1) · ofReal(2/σ) ofReal(η)^{−n} ofReal(1 − ‖y‖)` (`lintegral_closedBall_enorm_ballGreen_le`).
     Then `∫⁻_{B∖A₁} ofReal(1 − ‖y‖) dμ ≤ ∫⁻_B ofReal δ dμ < ⊤` (`bdist_ball_zero_one`,
     `lintegral_bdist_lt_top_of_isCarlesonOn`).
   - Hence `∫⁻_y F dμ_B < ⊤` (`ENNReal.add_lt_top`, `ENNReal.mul_lt_top`, `lintegral_const_mul'`).

### 3.5 `isWeakLaplacian_ballGreenPotential` (`[Nontrivial E]`, `hμ`, Carleson, the bound `hC`)
`haveI := sigmaFinite_restrict isOpen_ball hμ` (M00). Write `u := ballGreenPotential μ`.
1. *Bound.* For `x ∈ B`: `‖u x‖ₑ ≤ ∫⁻ ‖G x y‖ₑ dμ_B ≤ ofReal C` (`eNorm_integral_le_lintegral_eNorm`, `hC`).
2. *Measurability.* `u = fun x ↦ ∫ y, G x y ∂μ_B` is strongly measurable
   (`StronglyMeasurable.integral_prod_right measurable_ballGreen.stronglyMeasurable`).
3. *`LocallyIntegrableOn u B`.* By 1, `|u x| ≤ max C 0` on `B` (`ENNReal.ofReal_le_ofReal_iff`, `Real.eNorm_eq_ofReal_abs`).
   Then `IntegrableOn.of_bound measure_ball_lt_top` (a.e. bound via `ae_restrict_of_forall_mem measurableSet_ball`)
   and `IntegrableOn.locallyIntegrableOn`.
4. *Identity.* For a test function `Φ` on `B`:
   - `∫ u ΔΦ = ∫_x ∫_y G(x,y) ΔΦ(x) dμ_B dx` (`integral_mul_const`, pointwise);
   - `= ∫_y ∫_x G(x,y) ΔΦ(x) dx dμ_B` (`integral_integral_swap` with §3.4);
   - `= ∫_y Φ(y) dμ_B` (`integral_congr_ae`, `ae_restrict_mem measurableSet_ball` and §1.4);
   - `= ∫ Φ dμ` (`setIntegral_eq_integral_of_forall_compl_eq_zero`: `Φ = 0` off `B`, by `image_eq_zero_of_notMem_tsupport`).

---

## 4. `Ball/Necessity.lean`: Carleson necessity

### 4.1 `convexRamp`
`convexRamp t = ∫₀ᵗ smoothTransition(s − 1) ds`.
- `hasDerivAt_convexRamp`: `intervalIntegral.integral_hasDerivAt_right` (the integrand is continuous:
  `Real.smoothTransition.continuous.comp`).
- `contDiff_convexRamp`: `contDiff_infty_iff_deriv`. `convexRamp` is differentiable, and
  `deriv convexRamp = fun t ↦ smoothTransition (t − 1)` (`funext` + `HasDerivAt.deriv`), which is smooth
  (`Real.smoothTransition.contDiff.comp`).
- `convexRamp_of_le_one`: on `uIcc 0 t ⊆ (−∞, 1]` the integrand is `smoothTransition(s − 1) = 0` (`zero_of_nonpos`).
  Use `intervalIntegral.integral_congr` with `0`, then `intervalIntegral.integral_zero`.
- `convexRamp_nonneg`: for `t ≤ 1` use the previous item. For `t ≥ 0`, `intervalIntegral.integral_nonneg` with
  `Real.smoothTransition.nonneg`.
- `sub_two_le_convexRamp`: for `t ≤ 2`, `t − 2 ≤ 0 ≤ convexRamp t`. For `t ≥ 2`,
  `convexRamp t = convexRamp 2 + ∫₂ᵗ 1 ≥ t − 2`: split with `intervalIntegral.integral_add_adjacent_intervals`; on
  `[2, t]` the integrand is `1` (`one_of_one_le`), and `convexRamp 2 ≥ 0`.
- `deriv_deriv_convexRamp_nonneg`: `deriv convexRamp = smoothTransition ∘ (· − 1)` is monotone
  (`Real.smoothTransition.monotone.comp fun _ _ h ↦ sub_le_sub_right h 1`; `Monotone.sub_const` does not exist,
  rv6 F1), so `Monotone.deriv_nonneg`.

### 4.2 `laplacian_real_comp` (chain rule; `φ` `C²` at `w x`, `w` `C²` at `x`)
As in M01 §1.5–1.6. Let `b := stdOrthonormalBasis ℝ E`.
1. `φ ∘ w` is `C²` at `x` (`ContDiffAt.comp`). `laplacian_eq_sum_fderiv_fderiv b` gives
   `Δ(φ∘w)(x) = ∑ᵢ ∂_{bᵢ}(∂_{bᵢ}(φ∘w))(x)`.
2. On a neighbourhood of `x`, `w` is differentiable and `φ` is differentiable at `w y` (`ContDiffAt.eventually`, finite
   order). There `∂_v(φ ∘ w)(y) = deriv φ (w y) · ∂_v w(y)` (`HasDerivAt.comp_hasFDerivAt`), so
   `∂_v(φ∘w) =ᶠ[𝓝 x] fun y ↦ deriv φ (w y) * ∂_v w y`.
3. Differentiate at `x` in direction `v` (`Filter.EventuallyEq.fderiv_eq`, `fderiv_mul`, chain rule for `deriv φ ∘ w`):
   `∂_v∂_v(φ∘w)(x) = φ''(w x)(∂_v w(x))² + φ'(w x) ∂_v∂_v w(x)`.
   - `deriv φ` is differentiable at `w x`, since `φ` is `C²` there: `hφ.fderiv_right (m := 1) le_rfl` gives `C¹` of
     `fderiv ℝ φ`, and `deriv φ s = fderiv ℝ φ s 1`.
   - `∂_v w` is differentiable at `x`, since `w` is `C²`.
4. Sum over `i`:
   - `∑ᵢ (fderiv w x bᵢ)² = ∑ᵢ ⟪∇w(x), bᵢ⟫² = ‖∇w(x)‖²`, by `InnerProductSpace.toDual_symm_apply` (definition of
     `gradient`), `OrthonormalBasis.sum_inner_mul_inner` and `real_inner_self_eq_norm_sq`;
   - `∑ᵢ ∂_{bᵢ}∂_{bᵢ}w(x) = Δw(x)` (`laplacian_eq_sum_fderiv_fderiv b hw`).

### 4.3 `integral_laplacian_eq_zero`
`integral_mul_laplacian_eq isOpen_univ contDiffOn_const hΦ hΦc (subset_univ _)` with `f = 1` gives
`∫ 1 · ΔΦ = ∫ Δ1 · Φ = 0` (`laplacian_const`, `zero_mul`, `integral_zero`, `one_mul`).

### 4.4 `integral_abs_le_two_mul_of_integral_eq_zero`
Pointwise, `|f| = f + 2 max(−f, 0) ≤ f + 2g`: if `f ≥ 0` use `g ≥ 0`; otherwise `−f ≤ g`. So, with `integral_mono`
(integrable: `hf.abs`, `hf.add (hg.const_mul 2)`), `∫ |f| ≤ ∫ f + 2 ∫ g = 2 ∫ g` (`integral_add`, `integral_const_mul`,
`hf0`).

### 4.5 `ballPoissonLike` and its Laplacian
`w_ζ(y) = (1 − ‖y‖²) ‖y − ζ‖^{−n}`.
- `contDiffOn_ballPoissonLike`: `(1 − ‖·‖²)` is smooth (`contDiff_norm_sq`). On the open set `{ζ}ᶜ`,
  `y ↦ ‖y − ζ‖^{−n}` is smooth: `‖y − ζ‖ ≠ 0`, use `ContDiffAt.rpow_const_of_ne` (or `Real.contDiffAt_rpow_const_of_ne`)
  composed with `contDiffAt_norm` at `y − ζ ≠ 0`. Then take the product.
- `laplacian_norm_sub_rpow_neg` (`y ≠ ζ`):
  - `‖z‖^{−n} = G₂(‖z‖²)` with `G₂(t) = t^{−n/2}`, for all `z` (`← Real.rpow_natCast`, `← Real.rpow_mul (norm_nonneg _)`;
    at `z = 0` both sides are `0`, `Real.zero_rpow`).
  - `laplacian_comp_sub_right` and `laplacian_comp_normSq` at `z = y − ζ`, `t = ‖z‖² > 0`:
    `4t G₂''(t) + 2nG₂'(t)`, with `G₂' = −(n/2)t^{−n/2−1}` and `G₂'' = (n/2)(n/2 + 1)t^{−n/2−2}`. These come from
    `Real.hasDerivAt_rpow_const` twice and `Filter.EventuallyEq.deriv_eq` on `Ioi 0`.
  - So the value is `n(n + 2)t^{−n/2−1} − n²t^{−n/2−1} = 2n t^{−n/2−1} = 2n‖z‖^{−n−2}` (`Real.rpow_add`).
- `inner_gradient_ballPoissonLike_factors` (`y ≠ ζ`):
  - `fderiv (1 − ‖·‖²) y = −2⟪y, ·⟫`, from `(hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub 1`. So the gradient is
    `−2 • y` (`gradient`, `InnerProductSpace.toDual_symm_apply`; or `HasGradientAt` lemmas).
  - `fderiv ‖· − ζ‖^{−n} y = G₂'(‖y−ζ‖²) · 2⟪y − ζ, ·⟫`, so the gradient is `−n‖y − ζ‖^{−n−2} • (y − ζ)`.
  - The inner product is `2n‖y−ζ‖^{−n−2}⟪y, y − ζ⟫` (`inner_smul_left`, `inner_smul_right`, `inner_neg_left`).
- `laplacian_ballPoissonLike` (`y ≠ ζ`). Write `w_ζ = fun y ↦ f y * g y` with `f = 1 − ‖·‖²` and `g = ‖· − ζ‖^{−n}`.
  `laplacian_mul` gives `fΔg + 2⟪∇f, ∇g⟫ + gΔf`, where:
  - `Δf = −2n` (`laplacian_comp_normSq` with `t ↦ 1 − t`);
  - `Δg = 2n‖y−ζ‖^{−n−2}` (previous item);
  - the inner product is given by the previous item.

  So `Δw = 2n‖y−ζ‖^{−n−2}[(1 − ‖y‖²) + 2⟪y, y − ζ⟫ − ‖y − ζ‖²] = 2n‖y−ζ‖^{−n−2}(1 − ‖ζ‖²)`, using `‖y − ζ‖^{−n} =
  ‖y − ζ‖² · ‖y−ζ‖^{−n−2}` (`Real.rpow_add`, `Real.rpow_two`), `norm_sub_sq_real` and `inner_sub_right`. Finish with
  `ring`.
- `norm_sq_le_of_lt_ballPoissonLike` (`ζ = (1 + r)ξ`, `‖ξ‖ = 1`; `ε < w_ζ(y)`):
  - if `‖y‖ ≥ 1` then `1 − ‖y‖² ≤ 0` and `w_ζ(y) ≤ 0 < ε` (`mul_nonpos_of_nonpos_of_nonneg`, `Real.rpow_nonneg`),
    a contradiction;
  - so `‖y‖ < 1`, and `‖y − ζ‖ ≥ ‖ζ‖ − ‖y‖ ≥ (1 + r) − 1 = r` (`norm_sub_norm_le`, `norm_smul`);
  - hence `ε < w_ζ(y) ≤ (1 − ‖y‖²) r^{−n}` (`Real.rpow_le_rpow_of_nonpos`), i.e. `ε rⁿ < 1 − ‖y‖²`
    (`Real.rpow_neg`, `Real.rpow_natCast`, `lt_div_iff₀`).
- `bdist_mul_le_ballPoissonLike` (`y ∈ ball ξ r ∩ B`):
  - `0 < ‖y − ζ‖ ≤ ‖y − ξ‖ + ‖ξ − ζ‖ < r + r = 2r`, so `‖y − ζ‖^{−n} ≥ (2r)^{−n}` (`Real.rpow_le_rpow_of_nonpos`);
  - `1 − ‖y‖² ≥ 1 − ‖y‖ = δ(y) ≥ 0` (`bdist_ball_zero_one`).

  Multiply (`mul_le_mul`).

### 4.6 The test functions `Φ = ballCarlesonTest ε r ξ` (`ε, r > 0`, `‖ξ‖ = 1`, `ζ = (1 + r)ξ`)
Let `ψ(s) := ε · convexRamp(s/ε)`, so `Φ = ψ ∘ w_ζ`. Then:
- `ψ' (s) = smoothTransition(s/ε − 1) ∈ [0, 1]`, and `ψ'(s) = 0` for `s ≤ ε` (chain rule from §4.1:
  `ε · smoothTransition(s/ε − 1) · ε⁻¹`);
- `ψ'' ≥ 0`: `deriv ψ = fun s ↦ deriv convexRamp (s/ε)`, so `deriv (deriv ψ) s = ε⁻¹ · deriv (deriv convexRamp) (s/ε) ≥ 0`
  (`deriv_deriv_convexRamp_nonneg`; equivalently `Monotone.deriv_nonneg`, since `ψ'` is monotone);
- `ψ(s) = 0` for `s ≤ ε` (`convexRamp_of_le_one`).

**`isTestFunction_ballCarlesonTest`.**
- *Smoothness* (`contDiff_iff_contDiffAt`).
  - At `y ≠ ζ`: compose `contDiff_convexRamp` with `contDiffOn_ballPoissonLike.contDiffAt` (open `{ζ}ᶜ`).
  - At `ζ`: `{y | 1 < ‖y‖}` is an open neighbourhood of `ζ` (`‖ζ‖ = 1 + r`). On it `w_ζ ≤ 0`, so `Φ = 0` there.
    Conclude with `contDiffAt_const.congr_of_eventuallyEq`.
- *Support.* `Φ y ≠ 0` implies `w_ζ(y)/ε > 1` (contrapositive of `convexRamp_of_le_one`), hence
  `‖y‖² ≤ 1 − εrⁿ` (§4.5). So `tsupport Φ ⊆ S := {y | ‖y‖² ≤ 1 − εrⁿ}`, which is closed (`isClosed_le`, `closure_minimal`).
  `S ⊆ B`, since `εrⁿ > 0`. `S ⊆ closedBall 0 1` is compact (`isCompact_closedBall.of_isClosed_subset`), hence
  `HasCompactSupport`.

**`neg_le_laplacian_ballCarlesonTest`.**
- *At `y = ζ`.* `Φ =ᶠ[𝓝 ζ] 0`, so `ΔΦ(ζ) = 0` (`laplacian_congr_nhds`, `laplacian_const`). The indicator vanishes at
  `ζ ∉ B`.
- *At `y ≠ ζ`.* §4.2 gives `ΔΦ(y) = ψ''(w)‖∇w‖² + ψ'(w)Δw ≥ ψ'(w y)Δw(y)`.
  - If `w(y) ≤ ε`: `ψ'(w y) = 0`, so `ΔΦ(y) ≥ 0 ≥ −indicator`.
  - If `w(y) > ε`: `y ∈ B` (§4.5), and `Δw(y) = −2n(2r + r²)‖y − ζ‖^{−n−2} ≤ 0` (`laplacian_ballPoissonLike`,
    `‖ζ‖² − 1 = 2r + r²`). Since `0 ≤ ψ' ≤ 1`, `ψ'Δw ≥ Δw = −indicator(y)` (`Set.indicator_of_mem`).

**`integral_abs_laplacian_ballCarlesonTest_le`.**
1. `f := ΔΦ` is continuous with compact support, hence integrable. `∫ f = 0` (§4.3).
2. `g := B.indicator (2n(2r + r²)‖· − ζ‖^{−n−2}) ≥ 0`. It is integrable: on `B` it is bounded by
   `2n(2r+r²) r^{−n−2}`, since `‖y − ζ‖ ≥ r`. Use `IntegrableOn.of_bound`, then `IntegrableOn.integrable_indicator`.
3. §4.4: `∫|f| ≤ 2∫ g`.
4. `∫ g = 2n(2r+r²)∫_B ‖y − ζ‖^{−n−2}` and
   `∫_B ‖y−ζ‖^{−n−2} ≤ (∫⁻_{(ball ζ r)ᶜ} edist ζ y^{−(n+2)}).toReal = σ r^{−2}/2`:
   - `integral_eq_lintegral_of_nonneg_ae`;
   - `B ⊆ (ball ζ r)ᶜ`;
   - `lintegral_compl_ball_edist_rpow ζ hr (s := n + 2)` (M01), which gives `σ/(s − n) · r^{n−s}`.
5. `2 · 2n(2r + r²) · σ r^{−2}/2 = 2nσ(2 + r)/r` (`field_simp`, `ring`).

### 4.7 `IsWeakLaplacian.integral_le_mul_integral_abs_laplacian`
1. `∫ Φ dμ = ∫ u ΔΦ` (`hΔ.2`) `≤ ∫ |u ΔΦ|` (`integral_mono`, `le_abs_self`) `≤ ∫ M |ΔΦ|` (`integral_mono_ae`)
   `= M ∫|ΔΦ|` (`integral_const_mul`).
2. Integrability:
   - `u ΔΦ` by `integrable_mul_of_locallyIntegrableOn hΔ.1` (M02);
   - `|ΔΦ|` from continuity and compact support.
3. The a.e. inequality `|u||ΔΦ| ≤ M|ΔΦ|` (`abs_mul`):
   - on `T := tsupport Φ` (closed, `T ⊆ Ω`), `|u| ≤ M` holds `volume.restrict T`-a.e.
     (`ae_restrict_of_ae_restrict_of_subset hΦ.2.2 hM`), and `ae_restrict_iff' isClosed_tsupport.measurableSet` turns
     this into a statement about points;
   - off `T`, `ΔΦ = 0` (`laplacian_eq_zero_of_notMem_tsupport`).

   No measurability of `Ω` is needed.

### 4.8 `lintegral_ballPoissonLike_le` (`hμ`, `|u| ≤ M` a.e. on `B`, `Δu = μ`)
1. `0 ≤ M`: `volume B > 0`, so `(volume.restrict B).ae` is `NeBot` (`ae_neBot`), and `hM.exists` gives `x` with
   `0 ≤ |u x| ≤ M`.
2. Let `ε_k := 1/(k + 1)` and `Φ_k := ballCarlesonTest ε_k r ξ`, so `Φ_k ≥ 0` (`convexRamp_nonneg`).
   - `Φ_k` is `μ`-integrable (`IsTestFunction.integrable hμ`).
   - `∫⁻ ofReal Φ_k dμ = ofReal(∫ Φ_k dμ)` (`ofReal_integral_eq_lintegral_ofReal`).
   - `∫ Φ_k dμ ≤ M ∫|ΔΦ_k| ≤ 2Mnσ(2 + r)/r` (§4.7, §4.6, `mul_le_mul_of_nonneg_left`).
3. Pointwise, for every `y`: `ofReal(w_ζ y) ≤ liminf_k ofReal(Φ_k y)`.
   - `Φ_k(y) ≥ w_ζ(y) − 2ε_k` (`sub_two_le_convexRamp`, multiplied by `ε_k > 0`).
   - `ofReal(w − 2ε_k) → ofReal w` (`tendsto_one_div_add_atTop_nhds_zero_nat`, `ENNReal.continuous_ofReal`).
   - `Tendsto.liminf_eq` and `Filter.liminf_le_liminf`.
4. Fatou: `∫⁻_B ofReal w dμ ≤ ∫⁻ liminf ofReal Φ_k dμ ≤ liminf ∫⁻ ofReal Φ_k dμ ≤ ofReal(2Mnσ(2+r)/r)`:
   - `setLIntegral_le_lintegral`, `lintegral_mono`;
   - `lintegral_liminf_le` (each `ofReal ∘ Φ_k` is continuous, hence measurable);
   - `Filter.liminf_le_of_frequently_le'` (or `liminf_le_of_le`) with the uniform bound.

### 4.9 `isCarlesonOn_of_bounded`
`0 ≤ M` as in §4.8. Put `C := 2^{n+3} M n σ ≥ 0`. Let `ξ ∈ frontier B` (so `‖ξ‖ = 1`) and `r > 0`.
- *`r ≤ 2`.*
  - `ν(ball ξ r ∩ B) = ∫⁻_{ball ξ r ∩ B} ofReal δ dμ` (`withDensity_apply`).
  - That is `≤ ∫⁻_{ball ξ r ∩ B} ofReal((2r)ⁿ) ofReal(w_ζ) dμ`, since `δ ≤ (2r)ⁿ w_ζ` there (§4.5, multiplied by
    `(2r)ⁿ`; `Real.rpow_neg`, `Real.rpow_natCast`).
  - That is `≤ ofReal((2r)ⁿ) ∫⁻_B ofReal w_ζ dμ ≤ ofReal((2r)ⁿ · 2Mnσ(2+r)/r)` (§4.8).
  - Finally `(2r)ⁿ/r = 2ⁿr^{n−1}` (`Real.rpow_sub_one`, `Real.rpow_natCast`) and `2 + r ≤ 4`.
- *`r > 2`.* `B ⊆ ball ξ 2 ⊆ ball ξ r`, so `ball ξ r ∩ B = B = ball ξ 2 ∩ B`. The previous case gives
  `ν(…) ≤ ofReal(C 2^{n−1}) ≤ ofReal(C r^{n−1})` (`Real.rpow_le_rpow`, `n − 1 ≥ 0`).

---

## 5. `Ball/Necessity.lean`: necessity of (2), any `Ω`

### 5.1 `lowerSemicontinuous_lintegral_measure_ball`
`F(x) = ∫⁻ t, f x t` with `f x t := (Ioo 0 (λδ x)).indicator (fun t ↦ μ(ball x t) · ofReal(t)^{1−n}) t`
(`lintegral_indicator measurableSet_Ioo`). Apply `lowerSemicontinuous_lintegral volume f` (M00 `Basic.lean`).
- *Measurability in `t`.* `t ↦ μ(ball x t)` is monotone (`measure_mono`, `ball_subset_ball`), hence measurable
  (`Monotone.measurable`). The rpow is measurable. Take the indicator of a measurable set.
- *Lower semicontinuity in `x`*, for fixed `t`.
  - If `t ≤ 0` the function is `0`.
  - If `t > 0` it is `U_t.indicator g_t` with `U_t := {x | t < λδ(x)}`, open (`isOpen_lt continuous_const
    (continuous_const.mul (continuous_bdist Ω))`), and `g_t(x) := μ(ball x t) · c_t`, where `c_t = ofReal(t)^{1−n} ≠ ⊤`.
  - `g_t` is lsc: `(ENNReal.continuous_mul_const hc).comp_lowerSemicontinuous (lowerSemicontinuous_measure_ball μ t)`
    with the monotonicity of `· * c_t` (`gcongr`).
  - `U_t.indicator g_t = fun x ↦ g_t x ⊓ U_t.indicator (fun _ ↦ ⊤) x` (by cases). Conclude with
    `LowerSemicontinuous.inf` and `IsOpen.lowerSemicontinuous_indicator (zero_le ⊤)`.

### 5.2 `forall_le_of_ae_le_of_lowerSemicontinuous`
`S := U ∩ f⁻¹'(Ioi c)` is open (`hU.inter (hf.isOpen_preimage c)`). It is null by `h` (`ae_iff`; `not_imp`, `not_le`),
hence empty (`IsOpen.measure_eq_zero_iff volume`; `volume` is an open-positive measure). A point `x ∈ U` with
`f x > c` would lie in `S`.

### 5.3 `mollify_le_of_ae_le`
`mollify R u x = ∫ η_R(x − y) u(y) dy ≤ ∫ η_R(x − y) M dy = M` by `integral_mono_ae`:
- on `closedBall x R` a.e., `η ≥ 0` and `u ≤ M` (`mollifier_nonneg`, `mul_le_mul_of_nonneg_left`,
  `ae_restrict_iff' isClosed_ball.measurableSet`);
- off it, `η_R(x − y) = 0` (`mollifier_eq_zero`, `R ≤ ‖x − y‖`).

Integrability: `integrable_mollifier_mul hR hu` and `integrable_mollifier_mul hR (integrableOn_const …)`.
Finally `∫ η_R(x − y) dy = 1` (`MeasureTheory.integral_sub_left_eq_self`, `integral_mollifier hR`) and
`integral_mul_const`.

### 5.4 `exists_cond2_of_bounded` (`[Nontrivial E]`; any `Ω`, rv6 F8)
Let `τ := √λ ∈ (0,1)` and take `c > 0` from `exists_ae_lintegral_measure_ball_le hτ1` (M02; one argument since
rv1 F2 / rv6 F5). Put `C := 2M/c`. Write `F(x)` for the left side, and `U := {x | 0 < δ(x)}`: `U` is open
(`isOpen_lt continuous_const (continuous_bdist Ω)`) and `U ⊆ Ω` (off `Ω`, `δ = 0`: `bdist_eq_zero_of_notMem`),
so `U ⊆ interior Ω`. No openness of `Ω` is needed: for `x ∈ Ω ∖ U`, `δ(x) = 0`, `Ioo 0 0 = ∅` and `F x = 0`.
1. *A.e. bound on `U`.* `∀ᵐ x, x ∈ U → F x ≤ ofReal C`. Combine (`filter_upwards`):
   - `hM` restricted to `U` (`ae_restrict_of_ae_restrict_of_subset hUΩ hM`) and turned into
     `∀ᵐ x, x ∈ U → |u x| ≤ M` (`ae_restrict_iff' hU.measurableSet`; `U` is open, so measurable);
   - M02's statement for `Ω u μ hΔ hμ` (M02 handles arbitrary `Ω`).

   Fix `x ∈ U`.
   - Put `R := τδ(x)`. Then `closedBall x R ⊆ Ω` (`closedBall_subset_of_lt_bdist`), `τR = λδ(x)`
     (`Real.mul_self_sqrt`), and M02 gives `ofReal c · F x ≤ ofReal(u * η_R(x) − u(x))`.
   - `u * η_R(x) ≤ M`, by §5.3 with:
     - `hΔ.1.integrableOn_compact_subset hball (isCompact_closedBall x R)`;
     - the a.e. bound `u ≤ |u| ≤ M` on `closedBall x R` (`ae_restrict_of_ae_restrict_of_subset hball hM`).
   - `−u(x) ≤ M`. So `ofReal c · F x ≤ ofReal(2M)`, i.e. `F x ≤ ofReal(2M/c)` (`ENNReal.mul_le_iff_le_inv`,
     `ENNReal.ofReal_div_of_pos`; if `2M < 0` both sides are `0`).
2. *Everywhere.* §5.2 with §5.1 on the open set `U` gives `F x ≤ ofReal C` for `x ∈ U`; for `x ∈ Ω ∖ U`,
   `F x = 0 ≤ ofReal C` (`lintegral` over `Ioo 0 (λ · 0) = ∅`, `Measure.restrict_empty`).

---

## 6. `theorem3_5_ball`

`haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega)`.
- **(⇒)** Given `⟨u, ⟨M, hM⟩, hΔ⟩`, return `⟨isCarlesonOn_of_bounded hμ hΔ hM, exists_cond2_of_bounded hμ hΔ hM hlam⟩`
  (no `isOpen_ball` argument since rv6 F8).
  (`bdist (ball 0 1)` in (2) is exactly the `δ` of §5.4 with `Ω = B`.)
- **(⇐)** Given `⟨hcarl, h2⟩`:
  1. Obtain `C` from `exists_lintegral_enorm_ballGreen_le hn hμ hlam hcarl h2`.
  2. Let `⟨hb, hw⟩ := isWeakLaplacian_ballGreenPotential hμ hcarl hC`.
  3. Return `⟨ballGreenPotential μ, ⟨max C 0, _⟩, hw⟩`. The a.e. bound comes from `ae_restrict_of_forall_mem
     measurableSet_ball` and `hb`: `‖v‖ₑ ≤ ofReal C ⇒ |v| ≤ max C 0` (`Real.eNorm_eq_ofReal_abs`,
     `ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)` after `ofReal C ≤ ofReal (max C 0)`).

---

## 7. What §3.6 claims, and what is formalized

| claim (p. 581) | status |
|---|---|
| "The `L^∞`-version of Theorem 3.1 is essentially known … [Ber]" | historical remark, nothing to prove |
| `P_Ω(x,y) ∼ δ(x)/\|x−y\|ⁿ` (Poisson kernel, smooth `Ω`, [Swe]) | **not formalized** (cited; not needed: the ball proof uses no Poisson kernel) |
| `\|G_Ω(x,y)\| ∼ \|x−y\|^{2−n}` (`log` for `n = 2`) for `\|x−y\| ≤ λδ(x)`, `∼ δ(x)δ(y)/\|x−y\|ⁿ` otherwise ([Swe]) | **not formalized** for general `Ω`. For the ball: the exact kernel identity `ofReal_neg_ballGreen_eq` and the **upper** bounds `enorm_ballGreen_le_far`, `exists_enorm_ballGreen_le_near` (corrected `n = 2` form, N10-1). The lower bounds are not needed and not stated. |
| "every bounded subharmonic `u` has a Green decomposition `u = P[u] + G_Ω[μ]`; the first integral is obviously bounded" | **not formalized** (route avoids it, N10-3) |
| "the question is equivalent to … bounded Green potential" | for the ball, Carleson + (2) ⇒ `G[μ]` bounded (`exists_lintegral_enorm_ballGreen_le`) and `G[μ]` solves the problem; existence ⇒ Carleson + (2). The converse "bounded `G[μ]` ⇒ Carleson" (which needs the lower Green bound) is not stated separately. |
| "for this part an equivalent condition is (2)" | necessity of (2): **formalized on any `Ω`** (no openness, rv6 F8) (`exists_cond2_of_bounded`); sufficiency for the near part on the ball (`exists_lintegral_ball_enorm_ballGreen_le`, split at `λδ/2`, N10-2) |
| "(3) holds iff `δ dμ` is Carleson" ([Gar], doubling) | **formalized for the ball**, every `λ ∈ (0,1)` (`isCarlesonOn_iff_cond3`, N10-4). For a general `C²` domain, §2.3–2.4 work verbatim (nearest boundary points, M05). (3) ⇒ Carleson needs inner normal segments (M05 `HasUniformBalls`). Not formalized. |
| Theorem 3.5 for smooth `Ω` | **formalized for the unit ball** (`theorem3_5_ball`). For general `Ω`: (2) is necessary (formalized). Carleson necessity would need a superharmonic substitute for `w_ζ` (e.g. built from exterior balls); sufficiency needs [Swe]. Open (README §4). |

---

## 8. Lean statements (verbatim from the scaffold)

<!-- LEAN-STATEMENTS:BEGIN (generated from the scaffold; do not edit by hand) -->

### `BrunaOrtegaCerda/Ball/Green.lean`

```lean
module

public import BrunaOrtegaCerda.MeanValue
public import BrunaOrtegaCerda.Domain.Distance

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `[x, y]² = ‖x − y‖² + (1 − ‖x‖²)(1 − ‖y‖²)`. -/
def ballBracketSq (x y : E) : ℝ :=
  ‖x - y‖ ^ 2 + (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)

/-- The **Green function of the unit ball** (sign of `fundSol`: `Δ_x G(·, y) = δ_y`, `G ≤ 0`):
`G(x, y) = Γ̃(‖x − y‖²) − Γ̃([x, y]²)`.  On the diagonal it has a junk (finite) value. -/
def ballGreen (x y : E) : ℝ :=
  fundProfile E (‖x - y‖ ^ 2) - fundProfile E (ballBracketSq x y)

/-! ## Kelvin reflection and harmonicity of the regular part -/

/-- Kelvin reflection: `[x, y]² = ‖‖y‖ x − ‖y‖⁻¹ y‖²` for `y ≠ 0`. -/
theorem ballBracketSq_eq_norm_sq {y : E} (hy : y ≠ 0) (x : E) :
    ballBracketSq x y = ‖‖y‖ • x - ‖y‖⁻¹ • y‖ ^ 2 :=
  sorry

/-- `G(x, y) = Γ(x − y) − Γ̃([x, y]²)`. -/
theorem ballGreen_eq_fundSol_sub (x y : E) :
    ballGreen x y = fundSol (x - y) - fundProfile E (ballBracketSq x y) :=
  sorry

/-- The regular part `x ↦ Γ̃([x, y]²)` is harmonic on `B` for `y ∈ B` (it is `Γ(‖y‖(x − y*))`,
`y* = y/‖y‖²` outside `B̄`, for `y ≠ 0`, and constant for `y = 0`). -/
theorem harmonicOnNhd_ballGreenReg {y : E} (hy : y ∈ ball (0 : E) 1) :
    HarmonicOnNhd (fun x ↦ fundProfile E (ballBracketSq x y)) (ball (0 : E) 1) :=
  sorry

/-- **Representation formula** on the ball: `∫ G(x, y) ΔΦ(x) dx = Φ(y)` for a test function `Φ`
on `B` and `y ∈ B`. -/
theorem integral_ballGreen_mul_laplacian [Nontrivial E] {Φ : E → ℝ}
    (hΦ : IsTestFunction (ball (0 : E) 1) Φ) {y : E} (hy : y ∈ ball (0 : E) 1) :
    ∫ x, ballGreen x y * Δ Φ x = Φ y :=
  sorry

/-! ## The kernel identity and the estimates -/

/-- `Γ̃(b²) − Γ̃(a²) = σ_n⁻¹ ∫_a^b s^{1−n} ds` for `0 < a ≤ b` (`Γ̃'(t) = t^{−n/2}/(2σ_n)`). -/
theorem fundProfile_sq_sub_fundProfile_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    fundProfile E (b ^ 2) - fundProfile E (a ^ 2) =
      (sphereArea E)⁻¹ * ∫ s in a..b, s ^ (1 - (finrank ℝ E : ℝ)) :=
  sorry

/-- **The kernel identity**: for `x ≠ y` in `B̄`,
`−G(x, y) = σ_n⁻¹ ∫_{|x−y|}^{[x,y]} s^{1−n} ds` (in `ℝ≥0∞`). -/
theorem ofReal_neg_ballGreen_eq {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) :
    ENNReal.ofReal (-ballGreen x y) =
      ENNReal.ofReal (sphereArea E)⁻¹ *
        ∫⁻ s in Ioo ‖x - y‖ √(ballBracketSq x y), ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) :=
  sorry

/-- `G ≤ 0` on `B̄ × B̄` off the diagonal. -/
theorem ballGreen_nonpos {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) :
    ballGreen x y ≤ 0 :=
  sorry

/-- **Far bound**: `|G(x, y)| ≤ (2/σ_n)(1 − ‖x‖)(1 − ‖y‖)|x − y|^{−n}` for `x ≠ y` in `B̄`. -/
theorem enorm_ballGreen_le_far {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) :
    ‖ballGreen x y‖ₑ ≤
      ENNReal.ofReal (2 / sphereArea E) * ENNReal.ofReal (1 - ‖x‖) * ENNReal.ofReal (1 - ‖y‖) *
        edist x y ^ (-(finrank ℝ E : ℝ)) :=
  sorry

/-- `∫₀^ρ s^q ds = ∞` for `q ≤ −1` and `ρ > 0`.  (The same fact with the integrand
`ENNReal.ofReal (s ^ q)` is M03's `BrOC.Harmonic.lintegral_Ioo_rpow_eq_top`, in a plain file that
this module cannot import; the two integrands agree on `Ioo 0 ρ` by
`ENNReal.ofReal_rpow_of_pos`.) -/
theorem lintegral_Ioo_zero_ofReal_rpow_eq_top {q : ℝ} (hq : q ≤ -1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ s in Ioo 0 ρ, ENNReal.ofReal s ^ q = ∞ :=
  sorry

/-- Splitting the kernel: for `q ≤ 0`, `0 ≤ r < ρ/2`, `1 ≤ K` and `b ≤ Kρ`,
`∫_r^b s^q ds ≤ (2K − 1) ∫_r^ρ s^q ds` (the piece `∫_ρ^{Kρ} ≤ (K − 1)ρ^{q+1}` is at most
`2(K − 1) ∫_{ρ/2}^ρ`). -/
theorem lintegral_Ioo_rpow_le_of_le_mul {q r ρ b K : ℝ} (hq : q ≤ 0) (hr : 0 ≤ r)
    (hrρ : r < ρ / 2) (hK : 1 ≤ K) (hb : b ≤ K * ρ) :
    ∫⁻ s in Ioo r b, ENNReal.ofReal s ^ q ≤
      ENNReal.ofReal (2 * K - 1) * ∫⁻ s in Ioo r ρ, ENNReal.ofReal s ^ q :=
  sorry

/-- Near the diagonal `[x, y]` is comparable to `δ(x)`: if `‖x‖ < 1`, `0 < λ < 1` and
`‖x − y‖ < (λ/2)(1 − ‖x‖)`, then `[x, y] ≤ √(1/4 + 6/λ²) · λ(1 − ‖x‖)`. -/
theorem sqrt_ballBracketSq_le {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {x y : E} (hx : ‖x‖ < 1)
    (hxy : ‖x - y‖ < lam / 2 * (1 - ‖x‖)) :
    √(ballBracketSq x y) ≤ √(1 / 4 + 6 / lam ^ 2) * (lam * (1 - ‖x‖)) :=
  sorry

/-- **Near bound**: for `0 < λ < 1` there is `C > 0` with
`|G(x, y)| ≤ C ∫_{|x−y|}^{λδ(x)} s^{1−n} ds` whenever `x ∈ B` and `|x − y| < (λ/2) δ(x)`
(including `y = x`, where the right side is `∞` since `n ≥ 2`). -/
theorem exists_enorm_ballGreen_le_near (hn : 2 ≤ finrank ℝ E) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ ball (0 : E) 1, ∀ y : E,
      ‖x - y‖ < lam / 2 * bdist (ball (0 : E) 1) x →
        ‖ballGreen x y‖ₑ ≤
          ENNReal.ofReal C * ∫⁻ s in Ioo ‖x - y‖ (lam * bdist (ball (0 : E) 1) x),
            ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) :=
  sorry

/-- **Uniform `L¹` bound in the first variable**: `∫_B |G(x, y)| dx ≤ 9/(2n)` for `y ∈ B`. -/
theorem lintegral_enorm_ballGreen_le [Nontrivial E] {y : E} (hy : y ∈ ball (0 : E) 1) :
    ∫⁻ x in ball (0 : E) 1, ‖ballGreen x y‖ₑ ≤ ENNReal.ofReal (9 / (2 * finrank ℝ E)) :=
  sorry

/-- `G` is jointly measurable. -/
theorem measurable_ballGreen : Measurable (Function.uncurry (ballGreen (E := E))) :=
  sorry

end BrOC
```

### `BrunaOrtegaCerda/Ball/Carleson.lean`

```lean
module

public import BrunaOrtegaCerda.Basic
public import BrunaOrtegaCerda.Domain.Boundary

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Tail integral** (dyadic annuli): if `ν(B(x, t)) ≤ K t^a` for all `t ≥ ρ`, with `ρ > 0`,
`a < s`, `0 ≤ s`, `K ≥ 0`, then
`∫_{|x−y| ≥ ρ} |x − y|^{−s} dν(y) ≤ 2^a/(1 − 2^{a−s}) · K ρ^{a−s}`. -/
theorem lintegral_compl_ball_edist_rpow_le {ν : Measure E} {x : E} {ρ K a s : ℝ}
    (hρ : 0 < ρ) (hs : 0 ≤ s) (has : a < s) (hK : 0 ≤ K)
    (h : ∀ t, ρ ≤ t → ν (ball x t) ≤ ENNReal.ofReal (K * t ^ a)) :
    ∫⁻ y in (ball x ρ)ᶜ, edist x y ^ (-s) ∂ν ≤
      ENNReal.ofReal ((2 : ℝ) ^ a / (1 - (2 : ℝ) ^ (a - s)) * K * ρ ^ (a - s)) :=
  sorry

/-- Carleson bounds for balls centred at interior points: if `ν` is Carleson on `B` and
`κ > 0`, then `ν(B(x, t) ∩ B) ≤ C tⁿ⁻¹` for `x ∈ B` and `t ≥ κδ(x)`
(`B(x, t) ⊆ B(ξ, (1 + κ⁻¹) t)` for a nearest boundary point `ξ`). -/
theorem IsCarlesonOn.exists_measure_ball_inter_le [Nontrivial E] {ν : Measure E}
    (h : IsCarlesonOn (ball (0 : E) 1) ν) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ ball (0 : E) 1, ∀ t : ℝ, κ * bdist (ball (0 : E) 1) x ≤ t →
      ν (ball x t ∩ ball (0 : E) 1) ≤ ENNReal.ofReal (C * t ^ ((finrank ℝ E : ℝ) - 1)) :=
  sorry

/-- If `δ dμ` is Carleson on `B`, then `∫_B δ dμ < ∞` (`B ⊆ B(ξ, 2)` for any `ξ ∈ ∂B`). -/
theorem lintegral_bdist_lt_top_of_isCarlesonOn [Nontrivial E] {μ : Measure E}
    (h : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y))) :
    ∫⁻ y in ball (0 : E) 1, ENNReal.ofReal (bdist (ball (0 : E) 1) y) ∂μ < ∞ :=
  sorry

/-- **Carleson ⇒ (3)**: if `δ dμ` is Carleson on `B` and `0 < λ < 1`, then
`∫_{B ∖ B(x, λδ(x))} δ(x) δ(y) |x − y|^{−n} dμ(y) ≤ C` for all `x ∈ B`. -/
theorem cond3_of_isCarlesonOn [Nontrivial E] {μ : Measure E}
    (hcarl : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)))
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
          ENNReal.ofReal (bdist (ball (0 : E) 1) x) * ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
            edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C :=
  sorry

/-- (3) ⇒ Carleson for radii `r < 1`: if (3) holds with the constant `C`, then for `ξ ∈ ∂B`,
`ν(B(ξ, r) ∩ B) ≤ 2ⁿ (1 + κ⁻¹) C rⁿ⁻¹`, `κ = (1 − λ)/(1 + λ)` ((3) at `x = (1 − r)ξ` and at
`x' = (1 − κr)ξ`). -/
theorem measure_ball_inter_le_of_cond3 [Nontrivial E] {μ : Measure E} {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    (hC : ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
          ENNReal.ofReal (bdist (ball (0 : E) 1) x) * ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
            edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C)
    {ξ : E} (hξ : ξ ∈ frontier (ball (0 : E) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) (ball ξ r ∩ ball (0 : E) 1) ≤
      ENNReal.ofReal (2 ^ finrank ℝ E * (1 + ((1 - lam) / (1 + lam))⁻¹) * C *
        r ^ ((finrank ℝ E : ℝ) - 1)) :=
  sorry

/-- (3) alone gives `ν(B) < ∞` (no local finiteness of `μ`): at the centre it bounds
`ν(B ∖ B(0, λ))`, and at a point `x₁` with `δ(x₁) = κ/2`, `κ = (1 − λ)/(1 + λ)`, it bounds
`ν(B(0, λ))`, since `B(0, λ) ⊆ B ∖ B(x₁, λδ(x₁))`. -/
theorem withDensity_ball_lt_top_of_cond3 [Nontrivial E] {μ : Measure E} {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    (hC : ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
          ENNReal.ofReal (bdist (ball (0 : E) 1) x) * ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
            edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C) :
    (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) (ball (0 : E) 1) < ∞ :=
  sorry

/-- **(3) ⇒ Carleson** (the "simple doubling argument" of p. 581): for `ξ ∈ ∂B` and `r < 1`,
condition (3) at `x = (1 − r)ξ` controls `ν(B(ξ, r) ∖ B(x, λr))`, and at
`x' = (1 − κr)ξ`, `κ = (1 − λ)/(1 + λ)`, it controls `ν(B(x, λr))`. -/
theorem isCarlesonOn_of_cond3 [Nontrivial E] {μ : Measure E} {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (h3 : ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
          ENNReal.ofReal (bdist (ball (0 : E) 1) x) * ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
            edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C) :
    IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) :=
  sorry

/-- **§3.6: (3) holds iff `δ dμ` is a Carleson measure** (unit ball, any `0 < λ < 1`, any
measure `μ`). -/
theorem isCarlesonOn_iff_cond3 [Nontrivial E] {μ : Measure E} {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    IsCarlesonOn (ball (0 : E) 1)
        (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) ↔
      ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
        ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
            ENNReal.ofReal (bdist (ball (0 : E) 1) x) *
              ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
              edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C :=
  sorry

end BrOC
```

### `BrunaOrtegaCerda/Ball/Potential.lean`

```lean
module

public import BrunaOrtegaCerda.Ball.Green
public import BrunaOrtegaCerda.Ball.Carleson

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **Green potential** of `μ` on the unit ball: `G[μ](x) = ∫_B G(x, y) dμ(y)`. -/
def ballGreenPotential (μ : Measure E) (x : E) : ℝ :=
  ∫ y in ball (0 : E) 1, ballGreen x y ∂μ

/-- **Near part**: for `0 < λ < 1` there is `C` with
`∫_{B(x, (λ/2)δ(x))} |G(x, y)| dμ(y) ≤ C ∫₀^{λδ(x)} μ(B(x, t)) t^{1−n} dt` for `x ∈ B`. -/
theorem exists_lintegral_ball_enorm_ballGreen_le (hn : 2 ≤ finrank ℝ E) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball x (lam / 2 * bdist (ball (0 : E) 1) x), ‖ballGreen x y‖ₑ ∂μ ≤
        ENNReal.ofReal C *
          ∫⁻ t in Ioo 0 (lam * bdist (ball (0 : E) 1) x),
            μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) :=
  sorry

/-- **Far part**: if `δ dμ` is Carleson on `B` and `0 < λ < 1`, there is `C` with
`∫_{B ∖ B(x, (λ/2)δ(x))} |G(x, y)| dμ(y) ≤ C` for `x ∈ B`. -/
theorem exists_lintegral_compl_ball_enorm_ballGreen_le [Nontrivial E] {μ : Measure E}
    (hcarl : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)))
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1 \ ball x (lam / 2 * bdist (ball (0 : E) 1) x),
        ‖ballGreen x y‖ₑ ∂μ ≤ ENNReal.ofReal C :=
  sorry

/-- **The Green potential is bounded**: under Carleson and (2),
`∫_B |G(x, y)| dμ(y) ≤ C` for all `x ∈ B`. -/
theorem exists_lintegral_enorm_ballGreen_le (hn : 2 ≤ finrank ℝ E) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hcarl : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)))
    (h2 : ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ r in Ioo 0 (lam * bdist (ball (0 : E) 1) x),
        μ (ball x r) * ENNReal.ofReal r ^ (1 - (finrank ℝ E : ℝ)) ≤ ENNReal.ofReal C) :
    ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1, ‖ballGreen x y‖ₑ ∂μ ≤ ENNReal.ofReal C :=
  sorry

/-- Away from the support of a test function: for `η > 0` and `1 − η < ‖y‖ ≤ 1`,
`∫_{B̄(0, 1 − 2η)} |G(x, y)| dx ≤ |B̄₁| (2/σ_n) η^{−n} (1 − ‖y‖)` (far bound with
`|x − y| ≥ η`). -/
theorem lintegral_closedBall_enorm_ballGreen_le {η : ℝ} (hη : 0 < η) {y : E} (hy1 : ‖y‖ ≤ 1)
    (hyη : 1 - η < ‖y‖) :
    ∫⁻ x in closedBall (0 : E) (1 - 2 * η), ‖ballGreen x y‖ₑ ≤
      volume (closedBall (0 : E) 1) * ENNReal.ofReal (2 / sphereArea E) *
        ENNReal.ofReal η ^ (-(finrank ℝ E : ℝ)) * ENNReal.ofReal (1 - ‖y‖) :=
  sorry

/-- **Integrability for Fubini**: if `δ dμ` is Carleson and `μ` is finite on the compact subsets
of `B`, then `(x, y) ↦ G(x, y) ΔΦ(x)` is integrable for `dx × μ|_B`, for every test function `Φ`
on `B` (split `y` into `|y| ≤ 1 − η`, where `μ` is finite and `∫|G(·, y)| ≤ 9/(2n)`, and
`|y| > 1 − η`, where `|G(x, y)| ≲ δ(y)` on `supp Φ ⊆ B̄(0, 1 − 2η)`). -/
theorem integrable_ballGreen_mul_laplacian [Nontrivial E] {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞)
    (hcarl : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)))
    {Φ : E → ℝ} (hΦ : IsTestFunction (ball (0 : E) 1) Φ) :
    Integrable (Function.uncurry fun x y ↦ ballGreen x y * Δ Φ x)
      (volume.prod (μ.restrict (ball (0 : E) 1))) :=
  sorry

/-- **The Green potential solves `Δ G[μ] = μ`** on `B`, and it is bounded there, provided
`δ dμ` is Carleson and `x ↦ ∫_B |G(x, ·)| dμ` is bounded on `B`. -/
theorem isWeakLaplacian_ballGreenPotential [Nontrivial E] {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞)
    (hcarl : IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)))
    {C : ℝ} (hC : ∀ x ∈ ball (0 : E) 1,
      ∫⁻ y in ball (0 : E) 1, ‖ballGreen x y‖ₑ ∂μ ≤ ENNReal.ofReal C) :
    (∀ x ∈ ball (0 : E) 1, ‖ballGreenPotential μ x‖ₑ ≤ ENNReal.ofReal C) ∧
      IsWeakLaplacian (ball (0 : E) 1) (ballGreenPotential μ) μ :=
  sorry

end BrOC
```

### `BrunaOrtegaCerda/Ball/Necessity.lean`

```lean
module

public import BrunaOrtegaCerda.MeanValue
public import BrunaOrtegaCerda.Domain.Distance

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

/-! ## A convex smooth ramp -/

/-- `convexRamp t = ∫₀ᵗ smoothTransition(s − 1) ds`: smooth, convex, `0` on `(−∞, 1]`, with
slope in `[0, 1]` and slope `1` on `[2, ∞)`. -/
def convexRamp (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition (s - 1)

theorem hasDerivAt_convexRamp (t : ℝ) :
    HasDerivAt convexRamp (Real.smoothTransition (t - 1)) t :=
  sorry

theorem contDiff_convexRamp : ContDiff ℝ (⊤ : ℕ∞) convexRamp :=
  sorry

theorem convexRamp_of_le_one {t : ℝ} (ht : t ≤ 1) : convexRamp t = 0 :=
  sorry

theorem convexRamp_nonneg (t : ℝ) : 0 ≤ convexRamp t :=
  sorry

theorem sub_two_le_convexRamp (t : ℝ) : t - 2 ≤ convexRamp t :=
  sorry

/-- Convexity: `convexRamp'' ≥ 0` (`smoothTransition` is monotone). -/
theorem deriv_deriv_convexRamp_nonneg (t : ℝ) : 0 ≤ deriv (deriv convexRamp) t :=
  sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Calculus -/

/-- **Chain rule for the Laplacian**: `Δ(φ ∘ w) = φ''(w) |∇w|² + φ'(w) Δw`. -/
theorem laplacian_real_comp {φ : ℝ → ℝ} {w : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 2 φ (w x))
    (hw : ContDiffAt ℝ 2 w x) :
    Δ (fun y ↦ φ (w y)) x =
      deriv (deriv φ) (w x) * ‖gradient w x‖ ^ 2 + deriv φ (w x) * Δ w x :=
  sorry

/-- `∫ ΔΦ = 0` for `Φ ∈ C²_c(E)` (Green's identity with `f = 1`). -/
theorem integral_laplacian_eq_zero {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hΦc : HasCompactSupport Φ) :
    ∫ x, Δ Φ x = 0 :=
  sorry

/-- If `∫ f = 0` and `f ≥ −g` with `g ≥ 0` integrable, then `∫ |f| ≤ 2 ∫ g`. -/
theorem integral_abs_le_two_mul_of_integral_eq_zero {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hf0 : ∫ x, f x ∂ν = 0) (hg0 : ∀ x, 0 ≤ g x) (hfg : ∀ x, -g x ≤ f x) :
    ∫ x, |f x| ∂ν ≤ 2 * ∫ x, g x ∂ν :=
  sorry

/-! ## The superharmonic function `w_ζ` -/

/-- `w_ζ(y) = (1 − ‖y‖²) ‖y − ζ‖^{−n}` (for `ζ` on the unit sphere, the Poisson kernel times
`σ_n`; for `‖ζ‖ > 1`, superharmonic). -/
def ballPoissonLike (ζ y : E) : ℝ :=
  (1 - ‖y‖ ^ 2) * ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ))

theorem contDiffOn_ballPoissonLike (ζ : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ballPoissonLike ζ) {ζ}ᶜ :=
  sorry

/-- `Δ ‖y − ζ‖^{−n} = 2n ‖y − ζ‖^{−n−2}` for `y ≠ ζ` (radial formula with `t ↦ t^{−n/2}`). -/
theorem laplacian_norm_sub_rpow_neg {ζ y : E} (hy : y ≠ ζ) :
    Δ (fun y ↦ ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ))) y =
      2 * finrank ℝ E * ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2) :=
  sorry

/-- `⟪∇(1 − ‖·‖²), ∇‖· − ζ‖^{−n}⟫(y) = 2n ‖y − ζ‖^{−n−2} ⟪y, y − ζ⟫` for `y ≠ ζ`. -/
theorem inner_gradient_ballPoissonLike_factors {ζ y : E} (hy : y ≠ ζ) :
    inner ℝ (gradient (fun y : E ↦ 1 - ‖y‖ ^ 2) y)
        (gradient (fun y ↦ ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ))) y) =
      2 * finrank ℝ E * ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2) * inner ℝ y (y - ζ) :=
  sorry

/-- `Δw_ζ(y) = −2n(‖ζ‖² − 1)‖y − ζ‖^{−n−2}` for `y ≠ ζ`. -/
theorem laplacian_ballPoissonLike {ζ y : E} (hy : y ≠ ζ) :
    Δ (ballPoissonLike ζ) y =
      -(2 * finrank ℝ E) * (‖ζ‖ ^ 2 - 1) * ‖y - ζ‖ ^ (-(finrank ℝ E : ℝ) - 2) :=
  sorry

/-- Where `w_ζ > ε` (`ζ = (1 + r)ξ`, `‖ξ‖ = 1`), `‖y‖² ≤ 1 − ε rⁿ`. -/
theorem norm_sq_le_of_lt_ballPoissonLike {ξ : E} (hξ : ‖ξ‖ = 1) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) {y : E} (hy : ε < ballPoissonLike ((1 + r) • ξ) y) :
    ‖y‖ ^ 2 ≤ 1 - ε * r ^ finrank ℝ E :=
  sorry

/-- Lower bound on `B(ξ, r) ∩ B`: `δ(y) (2r)^{−n} ≤ w_ζ(y)`, `ζ = (1 + r)ξ`. -/
theorem bdist_mul_le_ballPoissonLike [Nontrivial E] {ξ : E} (hξ : ‖ξ‖ = 1) {r : ℝ}
    (hr : 0 < r) {y : E} (hy : y ∈ ball ξ r ∩ ball (0 : E) 1) :
    bdist (ball (0 : E) 1) y * (2 * r) ^ (-(finrank ℝ E : ℝ)) ≤
      ballPoissonLike ((1 + r) • ξ) y :=
  sorry

/-! ## The test functions -/

/-- `Φ_{ε,r,ξ}(y) = ε · convexRamp(w_ζ(y)/ε)`, `ζ = (1 + r)ξ`. -/
def ballCarlesonTest (ε r : ℝ) (ξ y : E) : ℝ :=
  ε * convexRamp (ballPoissonLike ((1 + r) • ξ) y / ε)

theorem isTestFunction_ballCarlesonTest {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {ξ : E}
    (hξ : ‖ξ‖ = 1) : IsTestFunction (ball (0 : E) 1) (ballCarlesonTest ε r ξ) :=
  sorry

/-- `ΔΦ ≥ φ'(w)Δw ≥ −1_B |Δw|` (convexity of `convexRamp`, `0 ≤ convexRamp' ≤ 1`, and
`convexRamp' (w/ε) = 0` where `w ≤ ε`, in particular off `B`). -/
theorem neg_le_laplacian_ballCarlesonTest {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {ξ : E}
    (hξ : ‖ξ‖ = 1) (y : E) :
    -(ball (0 : E) 1).indicator (fun y ↦ 2 * finrank ℝ E * (2 * r + r ^ 2) *
        ‖y - (1 + r) • ξ‖ ^ (-(finrank ℝ E : ℝ) - 2)) y ≤
      Δ (ballCarlesonTest ε r ξ) y :=
  sorry

/-- `∫ |ΔΦ_{ε,r,ξ}| ≤ 2nσ_n(2 + r)/r`. -/
theorem integral_abs_laplacian_ballCarlesonTest_le [Nontrivial E] {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) {ξ : E} (hξ : ‖ξ‖ = 1) :
    ∫ y, |Δ (ballCarlesonTest ε r ξ) y| ≤ 2 * finrank ℝ E * sphereArea E * (2 + r) / r :=
  sorry

/-! ## Carleson necessity -/

/-- `∫ Φ dμ ≤ M ∫ |ΔΦ|` for a test function `Φ` on `Ω`, when `Δu = μ` weakly on `Ω` and
`|u| ≤ M` a.e. on `Ω`. -/
theorem IsWeakLaplacian.integral_le_mul_integral_abs_laplacian {Ω : Set E} {u : E → ℝ}
    {μ : Measure E} (hΔ : IsWeakLaplacian Ω u μ) {M : ℝ}
    (hM : ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ M) {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ) :
    ∫ x, Φ x ∂μ ≤ M * ∫ x, |Δ Φ x| :=
  sorry

/-- `∫_B w_ζ dμ ≤ 2Mnσ_n(2 + r)/r` (Fatou along `ε_k = 1/(k + 1)`). -/
theorem lintegral_ballPoissonLike_le [Nontrivial E] {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {u : E → ℝ}
    (hΔ : IsWeakLaplacian (ball (0 : E) 1) u μ) {M : ℝ}
    (hM : ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), |u x| ≤ M) {r : ℝ} (hr : 0 < r) {ξ : E}
    (hξ : ‖ξ‖ = 1) :
    ∫⁻ y in ball (0 : E) 1, ENNReal.ofReal (ballPoissonLike ((1 + r) • ξ) y) ∂μ ≤
      ENNReal.ofReal (2 * M * finrank ℝ E * sphereArea E * (2 + r) / r) :=
  sorry

/-- **Carleson necessity**: if `Δu = μ` weakly on the unit ball with `|u| ≤ M` a.e., then
`δ dμ` is a Carleson measure (constant `2^{n+3} M n σ_n`). -/
theorem isCarlesonOn_of_bounded [Nontrivial E] {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {u : E → ℝ}
    (hΔ : IsWeakLaplacian (ball (0 : E) 1) u μ) {M : ℝ}
    (hM : ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), |u x| ≤ M) :
    IsCarlesonOn (ball (0 : E) 1)
      (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) :=
  sorry

/-! ## Necessity of condition (2) (any set `Ω`) -/

/-- `x ↦ ∫₀^{λδ(x)} μ(B(x, t)) t^{1−n} dt` is lower semicontinuous (any `Ω`, `λ`, `μ`). -/
theorem lowerSemicontinuous_lintegral_measure_ball (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    LowerSemicontinuous fun x ↦
      ∫⁻ t in Ioo 0 (lam * bdist Ω x), μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) :=
  sorry

/-- A lower semicontinuous function bounded a.e. on an open set is bounded everywhere there. -/
theorem forall_le_of_ae_le_of_lowerSemicontinuous {f : E → ℝ≥0∞} (hf : LowerSemicontinuous f)
    {U : Set E} (hU : IsOpen U) {c : ℝ≥0∞} (h : ∀ᵐ x, x ∈ U → f x ≤ c) : ∀ x ∈ U, f x ≤ c :=
  sorry

/-- `u * η_R(x) ≤ M` if `u ≤ M` a.e. on `B̄(x, R)` (`η_R ≥ 0`, `∫ η_R = 1`). -/
theorem mollify_le_of_ae_le {R : ℝ} (hR : 0 < R) {u : E → ℝ} {x : E}
    (hu : IntegrableOn u (closedBall x R)) {M : ℝ}
    (hM : ∀ᵐ y ∂(volume.restrict (closedBall x R)), u y ≤ M) : mollify R u x ≤ M :=
  sorry

/-- **Necessity of (2)** (any `Ω`, open or not): if `Δu = μ` weakly on `Ω` with `|u| ≤ M` a.e.,
then `∫₀^{λδ(x)} μ(B(x, t)) t^{1−n} dt ≤ C` for every `x ∈ Ω` (`C = 2M/c(√λ)`). -/
theorem exists_cond2_of_bounded [Nontrivial E] {Ω : Set E} {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {u : E → ℝ} (hΔ : IsWeakLaplacian Ω u μ)
    {M : ℝ} (hM : ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ M) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ x ∈ Ω,
      ∫⁻ t in Ioo 0 (lam * bdist Ω x), μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) ≤
        ENNReal.ofReal C :=
  sorry

end BrOC
```

### `BrunaOrtegaCerda/Theorem35.lean`

```lean
module

public import BrunaOrtegaCerda.Ball.Potential
public import BrunaOrtegaCerda.Ball.Necessity

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Theorem 3.5** for the unit ball `B` of `E` (`n = finrank ℝ E ≥ 2`): for `0 < λ < 1` and `μ`
finite on the compact subsets of `B`, there is a bounded `u` with `Δu = μ` weakly on `B` if and
only if `δ(y) dμ(y)` is a Carleson measure on `B` and
`∫₀^{λδ(x)} μ(B(x, r)) / r^{n−1} dr ≤ C` for all `x ∈ B` (condition (2)). -/
theorem theorem3_5_ball (hn : 2 ≤ finrank ℝ E) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    (∃ u : E → ℝ, (∃ C : ℝ, ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), |u x| ≤ C) ∧
        IsWeakLaplacian (ball (0 : E) 1) u μ) ↔
      IsCarlesonOn (ball (0 : E) 1)
          (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) ∧
        ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
          ∫⁻ r in Ioo 0 (lam * bdist (ball (0 : E) 1) x),
              μ (ball x r) * ENNReal.ofReal r ^ (1 - (finrank ℝ E : ℝ)) ≤ ENNReal.ofReal C :=
  sorry

end BrOC
```

<!-- LEAN-STATEMENTS:END -->

---

## 9. NOTEBOOK candidates

**N10-1 (= E-20 of `fixed/SOURCE_DIFFERENCES.md`; E, harmless; p. 581, TeX l. 593–595).** Printed:
`|G_Ω(x,y)| ∼ |x−y|^{2−n} (log(λδ(x)/|x−y|) if n = 2)` for `|x−y| ≤ λδ(x)`.
- For `n = 2` this fails near `|x − y| = λδ(x)`: the right side tends to `0`, but `|G_Ω|` stays bounded below.
- Check on the unit ball with the exact identity `−G(x,y) = σ_n⁻¹ ∫_{|x−y|}^{[x,y]} s^{1−n} ds` (`ofReal_neg_ballGreen_eq`)
  and `[x,y]² = |x−y|² + (1−|x|²)(1−|y|²)`. At `|x − y| = λδ(x)`:
  - `1 − |x|² ≥ δ(x)` and `1 − |y|² ≥ δ(y) ≥ (1 − λ)δ(x)`;
  - so `[x,y]²/|x−y|² ≥ 1 + (1 − λ)/λ²`;
  - for `n = 2`, `|G| = (1/2π) log([x,y]/|x−y|) ≥ (1/4π) log(1 + (1−λ)/λ²) > 0`, while `log(λδ(x)/|x−y|) = 0`.
- Correct form for `n = 2`: `|G| ≃ 1 + log(λδ(x)/|x−y|)`. For `n ≥ 3` the printed `|x−y|^{2−n}` is right.
- Formalized: the upper bound `exists_enorm_ballGreen_le_near`,
  `|G(x,y)| ≤ C ∫_{|x−y|}^{λδ(x)} s^{1−n} ds` on `|x − y| < (λ/2)δ(x)`. For `n = 2` its right side is
  `C log(λδ(x)/|x−y|) ≥ C log 2`.

**N10-2 (S, route; p. 581, TeX l. 608–616).** "Using the estimate for `G_Ω(x,y)` in `B(x, λδ(x))` it is easy to check
that for this part an equivalent condition is (2)." By N10-1 the near part of `G[μ]` also contains
`δ(x)^{2−n} μ(B(x, λδ(x)))` (resp. `μ(B(x,λδ(x)))` for `n = 2`). (2) controls this only through a covering argument
(as E-20 notes). The formalization splits at `|x − y| = (λ/2)δ(x)` instead:
- on `B(x, (λ/2)δ(x))`, the part `∫_{λδ}^{[x,y]} s^{1−n}` of the kernel is at most `2(K − 1)` times
  `∫_{|x−y|}^{λδ} s^{1−n}` (§1.9), so the near part is `≤ C ·` (2) by the layer-cake identity;
- the annulus `(λ/2)δ ≤ |x−y| < λδ` goes into the far part, controlled by (3) at `λ/2`, hence by Carleson.

No covering argument is needed.

**N10-3 (D, route; p. 581, TeX l. 602–610).** The paper reduces Theorem 3.5 to the boundedness of the Green potential,
via the Green decomposition `u = P_Ω[u] + G_Ω[μ]` of a bounded subharmonic function. The formalization never uses this
decomposition (Riesz decomposition and boundary values of bounded subharmonic functions are not available):
- necessity of (2): M02's a.e. mean-value inequality with `R = √λ δ(x)` and lower semicontinuity (on any `Ω`, via the
  open set `{δ > 0}`);
- necessity of Carleson: the test functions `Φ_ε = ε · convexRamp(w_ζ/ε)`, `w_ζ(y) = (1 − |y|²)|y − ζ|^{−n}`,
  `ζ = (1 + r)ξ`. They are superharmonic-based and convex-composed, so `∫|ΔΦ_ε| ≤ 2∫_B|Δw_ζ| ≲ 1/r`;
- sufficiency: the explicit Green potential `G[μ]` of the ball (Kelvin reflection), with `Δ G[μ] = μ` by Fubini.

`Δu = μ` is distributional and `u` bounded a.e. (README §2.3).

**N10-4 (G; p. 581, TeX l. 617–632).** "A simple doubling argument (see details in [Gar] for the unit disk) shows that (3)
holds if and only if `dν = δ(y)dμ(y)` is a Carleson measure."
- Carleson ⇒ (3): dyadic annuli around `x`, plus `B(x, t) ⊆ B(ξ, (1 + λ⁻¹)t)` for `t ≥ λδ(x)`, where `ξ` is a nearest
  boundary point.
- (3) ⇒ Carleson: (3) at `x = (1 − r)ξ` excludes `B(x, λδ(x))` and therefore does not control `ν(B(x, λr))`. One needs
  (3) at a second point `x' = (1 − κr)ξ`, `κ = (1 − λ)/(1 + λ)`, for which `B(x, λr) ⊆ Ω ∖ B(x', λδ(x'))`.
- Large `r` also needs `ν(Ω) < ∞`. It follows from (3) alone, with no local finiteness of `μ` (rv6 F7): (3) at the
  centre bounds `ν(B ∖ B(0, λ))`, and (3) at a second point `x₁` of depth `κ/2` bounds `ν(B(0, λ))`, since
  `B(0, λ) ⊆ B ∖ B(x₁, λδ(x₁))`. So `isCarlesonOn_iff_cond3` holds for every `μ`, as printed.

Not an error; the argument is more than "doubling". Formalized on the ball: `isCarlesonOn_iff_cond3`
(`cond3_of_isCarlesonOn`, `isCarlesonOn_of_cond3`).

**N10-5 (D, formulation; p. 581, TeX l. 634–637).** Theorem 3.5 is formalized for the unit ball of `E`, every
`n ≥ 2` (README §1).
- "There exists a bounded subharmonic function `u` with `Δu = μ`" becomes `∃ u, (∃ C, |u| ≤ C a.e. on B) ∧
  IsWeakLaplacian B u μ` (README §2.3).
- `μ` is finite on the compact subsets of `B` (README §2.4).
- `λ ∈ (0,1)` is arbitrary but fixed, as in "Fixed `λ < 1`".
- `δ dμ` is `μ.withDensity (ofReal ∘ bdist B)`.

The proof uses `n ≥ 2` only to get `Nontrivial E` and `∫₀ s^{1−n} ds = ∞` at the diagonal. The statement keeps the
paper's `n ≥ 2`.

**N10-6 (D, sign; p. 572 vs p. 578).** The Green function is taken with the sign of `fundSol` (`ΔΓ = δ₀`), so
`G(x, y) ≤ 0`, `Δ_x G(·, y) = δ_y`, and the solution is `u = +G[μ] ≤ 0`. §3.6 only uses `|G_Ω|`, so the sign
convention (E-19) does not matter there.

## 10. Requests

- **Root file / README owner.**
  - Done: `BrunaOrtegaCerda.lean` imports `BrunaOrtegaCerda.Theorem35` (which imports `Ball.Potential`,
    `Ball.Necessity`, `Ball.Green`, `Ball.Carleson`).
  - README §3, row M10: the files are `Ball/Green.lean`, `Ball/Carleson.lean`, `Ball/Potential.lean`,
    `Ball/Necessity.lean`, `Theorem35.lean`.
  - README "Main results": `theorem3_5_ball` as planned. Suggested additions for the unnumbered claims of §3.6:
    `isCarlesonOn_iff_cond3` ("(3) ⟺ Carleson", unit ball, any `μ`) and `exists_cond2_of_bounded` ("(2) is necessary",
    any `Ω`). Both are listed in README; their hypotheses were reduced before the freeze (rv6 F7: no `hμ` in
    `isCarlesonOn_iff_cond3`; rv6 F8: no `IsOpen Ω` in `exists_cond2_of_bounded`); `comparator/statements.lean`
    must follow.
  - README §5: pin `theorem3_5_ball` exactly as in `Theorem35.lean` (it matches the plan of the task).
- **M00, M01, M02, M05.** Nothing requested: every lemma used is in their scaffolds (list in the header). (M00 now
  hosts the shared `sigmaFinite_restrict` and `ennreal_rpow_le_rpow_of_nonpos`, rv6 F4.)
- **M09.** M00's `sigmaFinite_restrict` and `lintegral_compl_ball_edist_rpow_le` (general measure) may be useful for
  §3.5's Fubini and Schur-type estimates.
