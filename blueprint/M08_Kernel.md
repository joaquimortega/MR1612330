# M08 — The kernel `k(x, y)`, Theorems 3.3 and 3.4, the solution operators

**Paper pages.** §3.4–§3.5, journal pp. 577–580 (PDF pp. 8–11): Theorem 3.3 and its proof (p. 578,
TeX l. 365–441), the duality argument of §3.4 (pp. 577–578, l. 359–398), Theorem 3.4 and its proof
(p. 580, l. 531–568), and the statement "given `f` (`= R(μ)`) with `δ²f ∈ L^p(Ω)` there is
`u ∈ L^p(Ω)` with `Δu = f`, `∫|u|^p ≤ M ∫ δ^{2p}|f|^p`" (p. 580, l. 529–538).

**Lean files.**
- `BrunaOrtegaCerda/Kernel.lean` (`module`): reflection data, the Taylor polynomial `h_x`, the
  kernel `reflKernel`, the representation formula, the pointwise bounds, the majorant `kerBound`
  and its three integrals.
- `BrunaOrtegaCerda/Theorem33.lean` (`module`): `theorem3_3`; the solution operators `solFun`,
  `solMeasure`, their weak identities and `L¹` bounds.
- `BrunaOrtegaCerda/Theorem34.lean` (**plain**, because it imports `BrunaOrtegaCerda.Disc.Projection`
  for `BrOC.Disc.schur_test_weighted`): the two Schur bounds, `theorem3_4`, the `L^p` bound of
  `solFun`, `exists_solution_of_memLp`.

Import graph: `WeakLaplacian, Domain.Boundary ← Kernel ← Theorem33 ← Theorem34`, `Disc.Projection ←
Theorem34`.

**Depends on.**
- M00 (`Defs.lean`): `bdist`, `IsC2Domain`, `IsTestFunction`, `IsWeakLaplacian`.
- M01: `fundSol`, `fundSol_of_finrank_eq_two`, `fundSol_sub_comm`, `contDiffOn_fundSol`,
  `laplacian_fundSol`, `locallyIntegrable_fundSol`, `norm_fderiv_fundSol`,
  `exists_norm_iteratedFDeriv_fundSol_le`, `integral_fundSol_mul_laplacian`, `sphereArea`,
  `sphereArea_pos`, `sphereArea_of_finrank_eq_two`, `laplacian_eq_zero_of_notMem_tsupport`,
  `laplacian_comp_sub_left`, `laplacian_eq_sum_fderiv_fderiv`, `iteratedFDeriv_two_apply_same`,
  `abs_sub_taylor_two_le`, `integrable_mul_of_continuousOn`, `lintegral_ball_edist_rpow`,
  `lintegral_compl_ball_edist_rpow`.
- M02: `IsTestFunction.contDiff`, `.hasCompactSupport`, `.tsupport_subset`, `.mono`, `.laplacian`,
  `isWeakLaplacian_zero_of_harmonicOnNhd`.
- M05: `bdist_pos`, `bdist_nonneg`, `bdist_le_bdist_add_dist`, `bdist_eq_zero_of_notMem`,
  `bdist_le_diam`, `measurable_bdist`, `continuous_bdist`, `IsC2Domain.isOpen`, `.isBounded`,
  `.ne_univ`, `IsC2Domain.exists_reflection`, `IsC2Domain.lintegral_ball_edist_le`,
  `IsC2Domain.lintegral_compl_ball_le`.
- M12: `BrOC.Disc.schur_test_weighted` (weighted Schur test on any s-finite measure space).
- Mathlib (main): `ContDiffAt.isSymmSndFDerivAt`, `fderiv_clm_apply`, `Filter.EventuallyEq.fderiv_eq`,
  `fderiv_sum`, `ContDiffOn.fderiv_of_isOpen`, `ContDiffOn.clm_apply`, `laplacian_congr_nhds`,
  `fderiv_comp_sub`, `iteratedFDeriv_comp_sub`, `iteratedFDeriv_two_apply`,
  `segment_subset_closedBall_right`, `measurable_fderiv`, `ContinuousLinearMap.measurable_apply₂`,
  `measurable_of_continuousOn_compl_singleton`, `Measurable.ite`, `measurableSet_le`,
  `MeasureTheory.Integrable.comp_sub_left`,
  `LocallyIntegrable.integrable_smul_right_of_hasCompactSupport`, `eNorm_integral_le_lintegral_eNorm`,
  `lintegral_lintegral_swap`, `integral_integral_swap`, `integrable_prod_iff`,
  `AEStronglyMeasurable.integral_prod_right'`, `AEStronglyMeasurable.comp_snd`,
  `lintegral_add_compl`, `lintegral_inter_add_sdiff`, `setLIntegral_mono'`, `setLIntegral_le_lintegral`,
  `setLIntegral_eq_of_support_subset`, `lintegral_const_mul'`, `setIntegral_congr_fun`,
  `setIntegral_eq_integral_of_forall_compl_eq_zero`, `Measure.sigmaFinite_of_countable`,
  `exists_nat_one_div_lt`, `eLpNorm_one_eq_lintegral_eNorm`, `eLpNorm_eq_lintegral_rpow_eNorm_toReal`,
  `eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top`, `lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top`,
  `MemLp.integrable`, `isFiniteMeasure_restrict`, `Real.HolderConjugate.conjExponent`,
  `Continuous.bounded_above_of_compact_support`, `Real.log_le_sub_one_of_pos`, `Real.log_le_rpow_div`,
  `Real.rpow_le_rpow_of_nonpos`, `ENNReal.rpow_add`, `ENNReal.rpow_mul`, `ENNReal.mul_rpow_of_nonneg`,
  `ENNReal.ofReal_rpow_of_pos`, `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.zero_rpow_of_neg`,
  `Real.eNorm_eq_ofReal_abs`, `eNorm_mul`, `Metric.dist_le_diam_of_mem`. (`if_pos`/`if_neg` are deprecated
  in this Mathlib: use `ite_eq_left`/`ite_eq_right`, or `simp`; rv8 F1.)

**Provides** (used by M09, and available to M10, M14, M15):
- `Kernel.lean`: `IsReflection` (structure), `IsC2Domain.exists_isReflection`, `IsReflection.notMem`,
  `fderiv_fderiv_apply_comm`, `fderiv_apply_harmonic`, `fundSolTaylor`, `contDiffOn_fundSolTaylor`,
  `harmonicOnNhd_fundSolTaylor`, `integral_fundSolTaylor_mul_laplacian`, `reflKernel`,
  `measurable_fundSol`, `measurable_reflKernel`, `IsReflection.integral_reflKernel_mul_laplacian`,
  `kerBound`, `measurable_kerBound`, `kerBound_eq_far`, `kerBound_eq_near`, `kerBound_self`,
  `IsReflection.exists_abs_reflKernel_le_far`,
  `IsReflection.exists_abs_reflKernel_le_near_of_three_le`,
  `IsReflection.exists_abs_reflKernel_le_near_of_two`, `exists_abs_reflKernel_le_interior`,
  `IsReflection.exists_abs_reflKernel_le`, `lintegral_kerBound_le`,
  `IsC2Domain.exists_lintegral_kerBound_mul_rpow_le`, `kerBound_mul_rpow_le`,
  `exists_lintegral_kerBound_mul_rpow_le'`.
- `Theorem33.lean`: `sigmaFinite_restrict_of_lintegral_bdist_sq_lt_top`,
  `aestronglyMeasurable_of_bdist_sq_mul`, `IsReflection.exists_lintegral_abs_reflKernel_le`,
  **`theorem3_3`**, `solFun`, `solMeasure`, `IsReflection.aestronglyMeasurable_solFun`,
  `IsReflection.memLp_one_solFun`, `IsReflection.integrable_reflKernel_mul_laplacian`,
  `IsReflection.integral_integral_reflKernel_mul_laplacian`, `IsReflection.integral_solFun_mul_laplacian`,
  `IsReflection.integrable_solMeasure`, `IsReflection.isWeakLaplacian_solMeasure`.
- `Theorem34.lean`: `IsC2Domain.exists_lintegral_kerBound_rpow_le`,
  `IsC2Domain.exists_lintegral_kerBound_rpow_le'`, `IsReflection.exists_abs_mul_rpow_le`,
  **`theorem3_4`**, `IsReflection.exists_lintegral_enorm_solFun_rpow_le`, `IsReflection.memLp_solFun`,
  `exists_solution_of_memLp`.

**Notation.** `n = finrank ℝ E ≥ 2`, `σ = sphereArea E` (`σ = 2π` for `n = 2`), `δ = bdist Ω`,
`Γ = fundSol` (`Γ(w) = −c_n|w|^{2−n}`, `c_n = ((n − 2)σ)⁻¹`, for `n ≥ 3`; `Γ(w) = log|w|/2π` for
`n = 2`; `Γ(0) = 0`), `B(x, r) = ball x r`, `r = |x − y| = dist x y`. In `ℝ≥0∞`,
`edist x y ^ s` with `s < 0` is `∞` at `y = x`. All constants are real, chosen `≥ 0` (replace `C` by
`max C 0`, which does not change `ENNReal.ofReal C`).

---

## 0. Overview

The paper proves Theorem 3.3 with the kernel `G(x, y) − h(y)`, `h` the second-order Taylor
polynomial of `G(·, y)` at the reflected point `z = 2p(x) − x`, evaluated at `x` (p. 578), and
derives "(d) ⇒ (a) for `p = 1`" from Theorem 3.3 by Hahn–Banach and Riesz (pp. 577–578). Theorem 3.4
is proved in tubular coordinates with Hardy's inequality and the Calderón–Zygmund bound
`‖∇²Φ‖_q ≲ ‖ΔΦ‖_q` (p. 580), and "(b) ⇒ (a) for `p > 1`" is reduced to Theorem 3.4 "in the same way"
(duality, p. 580). Formalization (README §2.7):

1. **One kernel for both theorems.** For reflection data `(R₁, z)` (M05) we set
   `k(x, y) = Γ(x − y) − h_x(y)` if `δ(x) ≤ R₁` and `k(x, y) = Γ(x − y)` otherwise
   (`reflKernel`), `h_x(y) = fundSolTaylor (z x) x y`. Since `y ↦ h_x(y)` is harmonic off
   `z(x) ∉ Ω`, `Φ(x) = ∫ k(x, y) ΔΦ(y) dy` (`integral_reflKernel_mul_laplacian`).
2. **Pointwise bounds**, as in the paper (p. 578): `|k| ≲ δ(x)³|x − y|^{−n−1}` for
   `|x − y| ≥ 3δ(x)`; `|k| ≲ |x − y|^{2−n}` (`n ≥ 3`) resp. `≲ 1 + log(3δ(x)/|x − y|)` (`n = 2`)
   for `|x − y| < 3δ(x)`; the trivial bound for `δ(x) > R₁`. They are unified into
   `|k(x, y)| ≤ C kerBound(x, y)` with `kerBound = δ(x)³|x−y|^{−n−1}` (far) and
   `δ(x)^{1/2}|x−y|^{3/2−n}` (near), valid for all `n ≥ 2` and `x, y ∈ Ω`.
3. **Theorem 3.3** from `∫ kerBound(x, ·) ≲ δ(x)²` (polar coordinates).
4. **Theorem 3.4** (D/S): Schur test for the kernel `K(x, y) = δ(x)^{−2} kerBound(x, y)` on `L^q(Ω)`
   with the weight `h = δ^{−a}`, `a = 1/(q q')`. The two Schur integrals are
   `∫_Ω K(x, y) δ(y)^{−b} dy ≲ δ(x)^{−b}` (`0 ≤ b < 1`, needs M05's boundary integrability) and
   `∫_Ω K(x, y) δ(x)^{−c} dx ≲ δ(y)^{−c}` (`0 < c < 1`, elementary). No Hardy inequality, no tubular
   coordinates, no Calderón–Zygmund theory.
5. **Duality replaced by explicit solution operators** (D/S): `S f(y) = ∫_Ω k(x, y) f(x) dx` and
   `S μ(y) = ∫_Ω k(x, y) dμ(x)`. Fubini and item 1 give `∫ (Sf) ΔΦ = ∫_Ω f Φ`, `Δ(Sμ) = μ`; Tonelli
   and item 3 give `‖Sf‖₁ ≲ ‖δ²f‖₁`, `‖Sμ‖₁ ≲ ∫ δ² dμ`; the transposed Schur test gives
   `‖Sf‖_p ≲ ‖δ²f‖_p`, `p > 1`.

---

## 1. `Kernel.lean`

### 1.1 `fderiv_apply_harmonic`

Statement: `U` open, `f` `C^∞` on `U` with `Δf = 0` on `U`, `v : E` ⇒ `g := fun w ↦ fderiv ℝ f w v`
is `C^∞` on `U` and `Δg = 0` on `U`.

Proof.
1. Smoothness: `(hf.fderiv_of_isOpen hU (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) h).clm_apply contDiffOn_const`,
   where `h : ↑(⊤ : ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞)` (`by simp`/`norm_cast`; `⊤ + 1 = ⊤` in `ℕ∞`).
2. **Symmetry** (`fderiv_fderiv_apply_comm`, stated separately in a section with only
   `[NormedSpace ℝ E]`): for `h : E → ℝ` with `ContDiffAt ℝ 2 h y` and `u a : E`,
   `fderiv ℝ (fun y ↦ fderiv ℝ h y u) y a = fderiv ℝ (fun y ↦ fderiv ℝ h y a) y u`.
   Proof: `fderiv_clm_apply` (with `c := fderiv ℝ h`, differentiable at `y` since
   `hh.fderiv_right le_rfl : ContDiffAt ℝ 1 (fderiv ℝ h) y`, and `u` constant) gives
   `fderiv ℝ (fun y ↦ fderiv ℝ h y u) y a = fderiv ℝ (fderiv ℝ h) y a u`; then
   `(hh.isSymmSndFDerivAt (by simp [minSmoothness])).eq a u` swaps `a` and `u`, and
   `fderiv_clm_apply` again rewrites back.
3. Fix `w ∈ U`; `b := stdOrthonormalBasis ℝ E`. By M01 `laplacian_eq_sum_fderiv_fderiv b`
   (needs `ContDiffAt ℝ 2 g w`, from step 1 and `hU.mem_nhds hw`):
   `Δg(w) = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) w (b i)`.
4. For each `i`, on `U` (a neighbourhood of `w`): `fderiv ℝ g y (b i) = fderiv ℝ (D_{b i} f) y v`
   (step 2 with `h = f`, `u = v`, `a = b i`), where `D_a f := fun y ↦ fderiv ℝ f y a`. Hence by
   `Filter.EventuallyEq.fderiv_eq`:
   `fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) w (b i) = fderiv ℝ (fun y ↦ fderiv ℝ (D_{b i} f) y v) w (b i)`,
   and by step 2 with `h = D_{b i} f` (`C^∞` on `U` by step 1) this equals
   `fderiv ℝ (fun y ↦ fderiv ℝ (D_{b i} f) y (b i)) w v`.
5. Sum: `∑ i, fderiv ℝ (T i) w v = fderiv ℝ (fun y ↦ ∑ i, T i y) w v` with
   `T i y := fderiv ℝ (D_{b i} f) y (b i)` (`fderiv_sum`, each `T i` differentiable at `w` since
   `C^∞` on `U`; then `sum_apply`, the root name; `ContinuousLinearMap.sum_apply` is deprecated). On `U`,
   `∑ i, T i y = Δf y = 0`
   (`laplacian_eq_sum_fderiv_fderiv b` at `y ∈ U`), so the function is `=ᶠ[𝓝 w] 0` and its
   derivative at `w` is `0` (`Filter.EventuallyEq.fderiv_eq`, `fderiv_const`). ∎ (~60 lines)

### 1.2 `IsReflection`, `IsC2Domain.exists_isReflection`, `IsReflection.notMem`

`IsReflection Ω R₁ z` bundles `0 < R₁`, `Measurable z`, and for `x ∈ Ω` with `δ(x) ≤ R₁`:
`dist x (z x) = 2δ(x)` and `∀ y ∈ Ω, δ(x) ≤ dist (z x) y`. It is stated in a section with only
`[NormedAddCommGroup E] [MeasurableSpace E]`.

- `exists_isReflection`: `obtain ⟨R₁, hR₁, z, hzm, hz⟩ := hΩ.exists_reflection` (M05);
  `⟨R₁, z, hR₁, hzm, fun x hx h ↦ (hz x hx h).1, fun x hx h ↦ (hz x hx h).2⟩`.
- `notMem`: if `z x ∈ Ω` then `hz.le_dist x hx hxR (z x) hzx : δ(x) ≤ dist (z x) (z x) = 0`,
  contradicting `bdist_pos hΩo hne hx`.

### 1.3 `fundSolTaylor`, `contDiffOn_fundSolTaylor`, `harmonicOnNhd_fundSolTaylor`, `integral_fundSolTaylor_mul_laplacian`

`fundSolTaylor c x y = Γ(c − y) + DΓ(c − y)(x − c) + 2⁻¹ D²Γ(c − y)(x − c, x − c)` (with
`iteratedFDeriv ℝ 2 fundSol (c − y) (fun _ ↦ x − c)`, the literal shape of M01's
`abs_sub_taylor_two_le` after `iteratedFDeriv_comp_sub`). This is the paper's
`h(y) = G(z, y) + 2δ ∂_n G(z, y) + 2δ² ∂²_n G(z, y)` with `x − z = 2δ n`.

Fix `c x`, `v := x − c`, `U₀ := {0}ᶜ` (open: `isOpen_compl_singleton`). Put `g₀ := fundSol`,
`g₁ w := fderiv ℝ fundSol w v`, `g₂ w := iteratedFDeriv ℝ 2 fundSol w (fun _ ↦ v)`,
`g₁' w := fderiv ℝ g₁ w v`. Then `fundSolTaylor c x y = g₀(c − y) + g₁(c − y) + 2⁻¹ g₂(c − y)`.

1. `g₀` is `C^∞` on `U₀` with `Δg₀ = 0` there (`contDiffOn_fundSol`, `laplacian_fundSol`).
2. 1.1 with `f = g₀`: `g₁` `C^∞`, `Δg₁ = 0` on `U₀`. 1.1 with `f = g₁`: same for `g₁'`.
3. `g₂ = g₁'` on `U₀`: for `w ≠ 0`, `iteratedFDeriv_two_apply_same` (M01, `hg : ContDiffAt ℝ 2 fundSol w`)
   gives `iteratedFDeriv ℝ 2 fundSol w ![v, v] = g₁' w`, and `(fun _ ↦ v) = ![v, v]`
   (`funext i; fin_cases i <;> rfl`). Hence `g₂` is `C^∞` on `U₀` (`ContDiffOn.congr`) and
   `Δg₂ w = Δg₁' w = 0` (`laplacian_congr_nhds`, the two functions agree on the open set `U₀ ∋ w`).
4. Composition with `y ↦ c − y`: maps `{c}ᶜ` into `U₀` (`sub_ne_zero.2`); smoothness by
   `ContDiffOn.comp` with `(contDiff_const.sub contDiff_id).contDiffOn`; Laplacian by M01
   `laplacian_comp_sub_left` (`Δ (fun y ↦ f (c − y)) y = Δ f (c − y)`, no regularity needed).
5. Sum: `ContDiffAt.laplacian_add` twice and `laplacian_smul` for the factor `2⁻¹` (write
   `fun y ↦ 2⁻¹ * g y = (2⁻¹ : ℝ) • g`). This gives `contDiffOn_fundSolTaylor` and `Δ = 0` on `{c}ᶜ`.
6. `harmonicOnNhd_fundSolTaylor`: for `y ∈ {c}ᶜ`, `ContDiffAt ℝ 2` (from 5, open set) and
   `Δ h =ᶠ[𝓝 y] 0` (`Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hy)`).
7. `integral_fundSolTaylor_mul_laplacian`: `Ω ⊆ {c}ᶜ` (since `c ∉ Ω`), so
   `hΦ' := hΦ.mono _ : IsTestFunction {c}ᶜ Φ`; M02 `isWeakLaplacian_zero_of_harmonicOnNhd
   isOpen_compl_singleton (harmonicOnNhd_fundSolTaylor c x)` and `.integral_mul_laplacian hΦ'` give
   `∫ h ΔΦ = ∫ Φ ∂0 = 0` (`integral_zero_measure`).

### 1.4 `reflKernel`, `measurable_fundSol`, `measurable_reflKernel`

`reflKernel Ω R₁ z x y = Γ(x − y) − (if δ(x) ≤ R₁ then fundSolTaylor (z x) x y else 0)`.

- `measurable_fundSol`: `measurable_of_continuousOn_compl_singleton 0 contDiffOn_fundSol.continuousOn`.
- `measurable_reflKernel (hz : Measurable z)`: on `E × E`, with `p = (x, y)`:
  - `Γ(p.1 − p.2)`: `measurable_fundSol.comp (measurable_fst.sub measurable_snd)`;
  - the `if`: `Measurable.ite (measurableSet_le ((measurable_bdist Ω).comp measurable_fst)
    measurable_const) hT measurable_const` where `hT` is the measurability of
    `p ↦ fundSolTaylor (z p.1) p.1 p.2`;
  - in `hT`: with `w p := z p.1 − p.2`, `v p := p.1 − z p.1` (measurable),
    `fderiv ℝ fundSol (w p) (v p)` is `ContinuousLinearMap.measurable_apply₂.comp
    (((measurable_fderiv ℝ fundSol).comp hw).prodMk hv)` (`E` is second countable);
    rewrite `iteratedFDeriv ℝ 2 fundSol w (fun _ ↦ v) = fderiv ℝ (fderiv ℝ fundSol) w v v`
    (`iteratedFDeriv_two_apply`) and use `measurable_fderiv ℝ (fderiv ℝ fundSol)` (codomain
    `E →L[ℝ] ℝ` is complete) and `measurable_apply₂` twice; then `Measurable.add`, `.const_mul`.

### 1.5 `IsReflection.integral_reflKernel_mul_laplacian`

Hypotheses `[Nontrivial E]`, `hΩ : IsC2Domain Ω`, `hz`, `hΦ : IsTestFunction Ω Φ`, `x ∈ Ω`.
- Case `δ(x) > R₁`: `reflKernel x y = Γ(x − y)` (`ite_eq_right`, `sub_zero`); conclude by M01
  `integral_fundSol_mul_laplacian (hΦ.contDiff) hΦ.hasCompactSupport x`.
- Case `δ(x) ≤ R₁`: `c := z x ∉ Ω` (1.2 with `hΩ.isOpen`, `hΩ.ne_univ`).
  `∫ (Γ(x − y) − h(y)) ΔΦ(y) dy = ∫ Γ(x − y) ΔΦ(y) dy − ∫ h ΔΦ` by `integral_sub` with
  - `Integrable (fun y ↦ Γ(x − y) * ΔΦ y)`: it is `(fun w ↦ Γ w * ΔΦ (x − w)) ∘ (x − ·)`; the inner
    function is integrable by `locallyIntegrable_fundSol.integrable_smul_right_of_hasCompactSupport`
    (`ΔΦ(x − ·)` is continuous with compact support: `HasCompactSupport.comp_homeomorph` with
    `Homeomorph.subLeft x`), and `Integrable.comp_sub_left` transports it;
  - `Integrable (fun y ↦ h y * ΔΦ y)`: M01 `integrable_mul_of_continuousOn` with `U = {c}ᶜ`,
    `contDiffOn_fundSolTaylor c x |>.continuousOn`, `ΔΦ` continuous with compact support and
    `tsupport ΔΦ ⊆ tsupport Φ ⊆ Ω ⊆ {c}ᶜ`.
  Then `integral_fundSol_mul_laplacian` and 1.3 (7) give `Φ x − 0`.

### 1.6 `kerBound`, `measurable_kerBound`

`kerBound Ω x y = ofReal(δ x)^(3:ℝ) * edist x y ^ (−(n + 1))` if `3δ(x) ≤ dist x y`, and
`ofReal(δ x)^(1/2) * edist x y ^ (3/2 − n)` otherwise. Measurability: `Measurable.ite` with the
closed set `{p | 3 * δ p.1 ≤ dist p.1 p.2}` (`measurableSet_le`, `continuous_dist.measurable`), and
both branches products of `(ENNReal.measurable_ofReal.comp ((measurable_bdist Ω).comp
measurable_fst)).pow_const _` and `measurable_edist.pow_const _`.

Branch identities (stated lemmas, used repeatedly; `r := dist x y`, `δ := δ(x) ≥ 0`):
- (K1) `kerBound_eq_far` (`3δ ≤ r`, `r > 0`): `kerBound = ofReal(δ³ r^{−(n+1)})`, and
  `kerBound_eq_near` (`r < 3δ`, `r > 0`): `kerBound = ofReal(δ^{1/2} r^{3/2−n})`. Proof: `ite_eq_left`/`ite_eq_right`,
  `ENNReal.ofReal_rpow_of_nonneg` (`δ ≥ 0`; `Real.rpow_natCast` for the exponent `3`),
  `edist_dist`, `ENNReal.ofReal_rpow_of_pos` (`r > 0`), `ENNReal.ofReal_mul`.
- (K1), (K2) and `kerBound_mul_rpow_le` are pure `ℝ≥0∞` algebra: they carry
  `omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in` (rv8 F9), so the unused section
  instances are not auto-included (the `unusedSectionVars` linter would fire once the proofs are written).
- (K2) `kerBound_self` (`n ≥ 2`, `δ > 0`): `kerBound Ω x x = ∞`: `3δ > 0 = dist x x`, near branch,
  `ofReal(δ)^{1/2} > 0` (`ENNReal.rpow_pos`) and `edist x x ^ (3/2 − n) = 0 ^ (3/2 − n) = ∞`
  (`ENNReal.zero_rpow_of_neg`, `3/2 − n < 0`), product `= ∞` (`ENNReal.mul_top`).

### 1.7 `IsReflection.exists_abs_reflKernel_le_far`

No hypothesis on `Ω` and no `[Nontrivial E]` (rv8 F5: both were used only to get `δ(x) > 0`).
`C₃` from M01 `exists_norm_iteratedFDeriv_fundSol_le (k := 3)`; `C := (4/3)·3^{n+1}·max C₃ 0`.
Fix `x ∈ Ω`, `δ := δ(x) ≤ R₁`, `y` with `3δ ≤ r := dist x y`; `c := z x`, `‖x − c‖ = 2δ`
(`hz.dist_eq`, `dist_eq_norm`). `rcases (bdist_nonneg Ω x).eq_or_lt`:

*Case `δ = 0`.* Then `dist x (z x) = 0`, so `z x = x` (`dist_eq_zero`), and
`fundSolTaylor x x y = Γ(x − y) + DΓ(x − y) 0 + 2⁻¹ D²Γ(x − y)(fun _ ↦ 0) = Γ(x − y)`
(`sub_self`, `ContinuousLinearMap.map_zero`, `ContinuousMultilinearMap.map_zero` (the index type `Fin 2` is
nonempty; `fun _ ↦ 0 = 0`), `mul_zero`, `add_zero`). Hence `reflKernel x y = Γ(x − y) − Γ(x − y) = 0`
(`ite_eq_left` with `δ ≤ R₁`, `sub_self`), and the right side is `C · 0³ · r^{−n−1} = 0` (`zero_pow`,
`mul_zero`, `zero_mul`; any `r`, including `r = 0`). Both sides vanish.

*Case `δ > 0`* (then `r ≥ 3δ > 0`):
1. `f w := Γ(w − y)`, `U := {y}ᶜ`; `hf : ContDiffOn ℝ 3 f U` from `contDiffOn_fundSol` composed with
   `w ↦ w − y` and `.of_le` (`3 ≤ ⊤`).
2. For `w ∈ segment ℝ c x`: `dist w x ≤ dist c x = 2δ` (`segment_subset_closedBall_right c x`), so
   `dist w y ≥ r − 2δ ≥ r − 2r/3 = r/3 > 0`; thus `segment ⊆ U` and
   `‖D³f(w)‖ = ‖D³Γ(w − y)‖` (`iteratedFDeriv_comp_sub`) `≤ C₃ ‖w − y‖^{−n−1} ≤ C₃ 3^{n+1} r^{−n−1}`
   (`Real.rpow_le_rpow_of_nonpos`, exponent `2 − n − 3 = −(n + 1)`).
3. M01 `abs_sub_taylor_two_le hU hf hseg (M := C₃3^{n+1}r^{−n−1})`:
   `|f x − f c − Df(c)(x − c) − 2⁻¹D²f(c)(x−c, x−c)| ≤ M/6 · ‖x − c‖³ = (4/3) M δ³`.
4. `fderiv ℝ f c = fderiv ℝ fundSol (c − y)` (`fderiv_comp_sub`), `iteratedFDeriv ℝ 2 f c =
   iteratedFDeriv ℝ 2 fundSol (c − y)` (`iteratedFDeriv_comp_sub`), so the left side is
   `|Γ(x − y) − fundSolTaylor c x y| = |reflKernel x y|` (`ite_eq_left`). ∎

### 1.8 `IsReflection.exists_abs_reflKernel_le_near_of_three_le` (`n ≥ 3`)

Constants: `c_n = ((n − 2)σ)⁻¹`; `‖DΓ(w)‖ = σ⁻¹‖w‖^{1−n}` (`norm_fderiv_fundSol`); `C₂` from
`exists_norm_iteratedFDeriv_fundSol_le (k := 2)` (`‖D²Γ(w)‖ ≤ C₂‖w‖^{−n}`).
`C := c_n + 3^{n−2}(c_n + 2σ⁻¹ + 2 max C₂ 0)`.
Fix `x ∈ Ω`, `δ ≤ R₁`, `y ∈ Ω`, `y ≠ x`, `r := dist x y < 3δ`; then `δ > r/3 > 0` (no hypothesis on
`Ω` is needed; `Nontrivial E` follows from `3 ≤ n`, resp. `n = 2`, via `Module.finrank_pos_iff`);
`c := z x`, `ρ := dist c y ≥ δ` (`hz.le_dist`), `v := x − c`, `‖v‖ = 2δ`.
1. Triangle inequality: `|k| ≤ |Γ(x − y)| + |Γ(c − y)| + ‖DΓ(c − y)‖‖v‖ + 2⁻¹‖D²Γ(c − y)‖‖v‖²`
   (`ContinuousLinearMap.le_opNorm`; `ContinuousMultilinearMap.le_opNorm` with
   `∏ i : Fin 2, ‖v‖ = ‖v‖²`, `Fin.prod_const`).
2. `|Γ(w)| = c_n‖w‖^{2−n}` (unfold `fundSol`, `ite_eq_right` since `n ≠ 2`; `(n − 2)σ > 0`).
3. `ρ ≥ δ > 0` and negative exponents: `ρ^{2−n} ≤ δ^{2−n}`, `ρ^{1−n} ≤ δ^{1−n}`, `ρ^{−n} ≤ δ^{−n}`
   (`Real.rpow_le_rpow_of_nonpos`). Hence
   `|k| ≤ c_n r^{2−n} + c_n δ^{2−n} + 2σ⁻¹δ^{2−n} + 2C₂δ^{2−n}` (`δ^{1−n}δ = δ^{2−n}`,
   `δ^{−n}δ² = δ^{2−n}`: `Real.rpow_add`, `Real.rpow_natCast`).
4. `r < 3δ` ⇒ `δ > r/3 > 0` ⇒ `δ^{2−n} ≤ (r/3)^{2−n} = 3^{n−2} r^{2−n}` (`Real.div_rpow`). ∎

### 1.9 `IsReflection.exists_abs_reflKernel_le_near_of_two` (`n = 2`)

Here `σ = 2π`, `Γ(w) = log‖w‖/2π` (`fundSol_of_finrank_eq_two`), `‖DΓ(w)‖ = (2π)⁻¹‖w‖⁻¹`,
`‖D²Γ(w)‖ ≤ C₂‖w‖^{−2}`. `C := 2π⁻¹ + 2 max C₂ 0`. Same setting as 1.8; put `L := log(3δ/r) ≥ 0`
(`3δ/r > 1`).
1. `ρ = dist c y ∈ [δ, 5δ)`: `ρ ≤ dist c x + dist x y < 2δ + 3δ`.
2. `|Γ(x − y) − Γ(c − y)| = |log r − log ρ|/2π ≤ (log 3 + L)/2π`: if `r ≤ ρ`,
   `log ρ − log r ≤ log(5δ/r) = log(5/3) + L ≤ log 3 + L`; if `r > ρ`,
   `log r − log ρ ≤ log(3δ/δ) = log 3 ≤ log 3 + L`. And `log 3 ≤ 2` (`Real.log_le_sub_one_of_pos`),
   so `|…| ≤ (2 + L)/2π ≤ π⁻¹(1 + L)`.
3. `‖DΓ(c − y)‖‖v‖ = 2δ/(2πρ) ≤ π⁻¹ ≤ π⁻¹(1 + L)`; `2⁻¹‖D²Γ(c − y)‖‖v‖² ≤ 2C₂δ²ρ^{−2} ≤ 2C₂(1 + L)`.
4. Sum: `|k| ≤ (2π⁻¹ + 2C₂)(1 + L)`. ∎

### 1.10 `exists_abs_reflKernel_le_interior` (`δ(x) > R₁`)

Hypotheses `hn`, `hΩb : Bornology.IsBounded Ω`, `hR₁ : 0 < R₁` (`z` arbitrary; boundedness is
needed: for unbounded `Ω` the far bound fails as `|x − y| → ∞`). `reflKernel x y = Γ(x − y)`
(`ite_eq_right`). `D := diam Ω`; for `x, y ∈ Ω`: `r ≤ D` (`Metric.dist_le_diam_of_mem hΩb`), `δ(x) ≤ D`
(`bdist_le_diam hΩb`); `y ≠ x` ⇒ `r > 0`. Let `L₁ := |log(3R₁)| + |log(3D)|`, `L₂ := |log(3R₁)| + |log D|`.
Constants (all `≥ 0`): `C_a := √3·c_n` (`n ≥ 3`), `C_b := √3(2 + L₁)/2π` (`n = 2`),
`C_c := c_n (3R₁)^{2−n} R₁^{−3} D^{n+1}` (`n ≥ 3`), `C_d := L₂ R₁^{−3} D³/2π` (`n = 2`);
`C := C_a + C_b + C_c + C_d`. By (K1), `kerBound` equals `ofReal` of the displayed real expression.
- Near (`r < 3δ`), `n ≥ 3`: `|Γ| = c_n r^{2−n} = c_n r^{1/2} r^{3/2−n} ≤ c_n (3δ)^{1/2} r^{3/2−n}`.
- Near, `n = 2`: `|log r| ≤ log(3δ/r) + |log(3δ)|`; `log(3δ/r) ≤ 2(3δ/r)^{1/2}`
  (`Real.log_le_rpow_div` with `ε = 1/2`); `|log 3δ| ≤ L₁` (`3R₁ < 3δ ≤ 3D`, `log` monotone) and
  `1 ≤ (3δ/r)^{1/2}`; so `|Γ| ≤ (2 + L₁)√3 δ^{1/2} r^{−1/2}/2π`, and `r^{−1/2} = r^{3/2−n}`.
- Far (`r ≥ 3δ > 3R₁`, `r ≤ D`): `δ³ r^{−n−1} ≥ R₁³ D^{−n−1}` (so `1 ≤ R₁^{−3}D^{n+1}·δ³r^{−n−1}`).
  `n ≥ 3`: `|Γ| = c_n r^{2−n} ≤ c_n (3R₁)^{2−n}`. `n = 2`: `|log r| ≤ L₂` (`3R₁ < r ≤ D`).
Conclude with `ENNReal.ofReal_le_ofReal` and `ENNReal.ofReal_mul`.

### 1.11 `IsReflection.exists_abs_reflKernel_le` (unified)

**Order of the constant choice** (rv8 F2: `C_3` comes from a lemma with hypothesis `3 ≤ n`, `C_2` from one with
`n = 2`, so both cannot be obtained in the same branch). Obtain `C_f` from 1.7
(`hz.exists_abs_reflKernel_le_far`, no `hΩ` argument since rv8 F5) and `C_i` from 1.10. Then
`rcases hn.eq_or_lt with h2 | h3` **first**:
- `n = 2`: obtain `C_2` from 1.9 (`h2.symm`) and take `C := 1 + max C_f 0 + 2√3 max C_2 0 + max C_i 0`;
- `n ≥ 3`: obtain `C_3` from 1.8 (`h3`, as `3 ≤ n`) and take `C := 1 + max C_f 0 + √3 max C_3 0 + max C_i 0`.

In both branches `C ≥ 1 > 0`, and each constant used below is `≤ C` (`le_max_left`, `le_max_right`, the other
summands `≥ 0`). (Alternatively state 1.8 and 1.9 with the unified right side `C δ^{1/2} r^{3/2−n}`.) Fix
`x, y ∈ Ω`, `δ := δ(x) > 0`, `r := dist x y`.
- `y = x`: (K2) gives `kerBound = ∞`, and `ofReal C * ∞ = ∞` (`C > 0`).
- `δ > R₁`: 1.10 (with `hΩ.isBounded`, `hz.pos`).
- `δ ≤ R₁`, `r ≥ 3δ`: 1.7 and (K1).
- `δ ≤ R₁`, `r < 3δ`, `y ≠ x`; split `hn.eq_or_lt` (`n = 2` or `3 ≤ n`):
  `n ≥ 3`: `|k| ≤ C_3 r^{2−n} = C_3 r^{1/2} r^{3/2−n} ≤ √3 C_3 δ^{1/2} r^{3/2−n}`;
  `n = 2`: `|k| ≤ C_2(1 + log t)`, `t := 3δ/r ≥ 1`, and `1 + log t ≤ 2√t` (`log t = 2 log √t ≤
  2(√t − 1)`, `Real.log_le_sub_one_of_pos`), so `|k| ≤ 2√3 C_2 δ^{1/2} r^{−1/2}`. Then (K1).

### 1.12 `lintegral_kerBound_le` (`[Nontrivial E]`; constant `C = σ(1/3 + 2√3)`, independent of `Ω`)

Fix `Ω`, `x` with `δ := δ(x) > 0`; `B := ball x (3δ)`. `lintegral_add_compl _ measurableSet_ball`:
`∫⁻ kerBound = ∫⁻_B + ∫⁻_{Bᶜ}`. On `Bᶜ` (`y ∉ B ⇔ 3δ ≤ dist y x = dist x y`, `mem_ball`,
`dist_comm`) `kerBound = ofReal(δ)^3 edist^{−(n+1)}`; by `setLIntegral_congr_fun`,
`lintegral_const_mul'` and M01 `lintegral_compl_ball_edist_rpow x (r := 3δ) (s := n + 1)`
(`∫⁻_{Bᶜ} edist x y ^ (−(n+1)) = ofReal(σ/((n+1) − n) (3δ)^{n−(n+1)})`), this part is
`ofReal(δ³ · σ (3δ)^{−1}) = ofReal(σδ²/3)`. On `B`, `kerBound = ofReal(δ)^{1/2} edist^{3/2−n}`
and M01 `lintegral_ball_edist_rpow x (r := 3δ) (s := n − 3/2)` (`s < n`; note `3/2 − n = −s`) gives
`ofReal(σ/(3/2)·(3δ)^{3/2})`; times `δ^{1/2}`: `ofReal(2√3 σ δ²)`. Sum `= ofReal(σ(1/3 + 2√3)δ²)`.

### 1.13 `IsC2Domain.exists_lintegral_kerBound_mul_rpow_le` (Schur integral in `y`)

Fix `0 ≤ b < 1`. `C_N` from M05 `IsC2Domain.lintegral_ball_edist_le hΩ (s := b) (γ := 3/2)`
(`hsγ : b < 3/2`, `hγn : 3/2 ≤ n` from `hn`), `C_F` from M05 `IsC2Domain.lintegral_compl_ball_le hΩ
(s := b) (β := 1)`. `A := max C_N 0 · 3^{3/2−b} + max C_F 0 · 3^{−1−b}`.
Fix `x ∈ Ω`, `D := δ(x) > 0`, `B := ball x (3D)`. Split `∫⁻_Ω = ∫⁻_{Ω∩B} + ∫⁻_{Ω\B}`
(`lintegral_inter_add_sdiff _ Ω measurableSet_ball`). Write `w(y) := ofReal(δ y)^{−b}`.
- On `Ω ∩ B` (near branch): integrand `= ofReal(D)^{−2}ofReal(D)^{1/2} · edist^{3/2−n} w(y) =
  ofReal(D)^{−3/2}·(edist^{3/2−n} w)` (`ENNReal.rpow_add`, `ofReal D ≠ 0, ∞`). Pull the constant
  out (`lintegral_const_mul'`); M05 with `ρ = 3D` (its integration set is `ball x ρ ∩ Ω`; use
  `Set.inter_comm`): `≤ ofReal(D)^{−3/2}·ofReal(C_N (3D)^{3/2−b}) = ofReal(C_N 3^{3/2−b})·ofReal(D)^{−b}`.
- On `Ω \ B` (far branch): integrand `= ofReal(D)·(edist^{−(n+1)} w)`; M05 with `ρ = 3D`, `β = 1`:
  `≤ ofReal(D)·ofReal(C_F (3D)^{−(1+b)}) = ofReal(C_F 3^{−1−b})·ofReal(D)^{−b}`.
Add. (Use `setLIntegral_congr_fun` to replace `kerBound` by the branch on each piece.)

### 1.14 `exists_lintegral_kerBound_mul_rpow_le'` (Schur integral in `x`; `[Nontrivial E]`, `0 < c < 1`)

`B := σ((4/3)^c/c + (2/3)·4^{3/2+c} + 3^{3/2+c}/c)`. Fix `Ω`, `y` with `d := δ(y) > 0`. Let
`I(x) := ofReal(δx)^{−2} kerBound x y ofReal(δx)^{−c}` and
`F(x) := 1_{(ball y (3d/4))ᶜ} edist x y^{−(n+c)} + 4^{3/2+c} ofReal(d)^{−3/2−c} 1_{ball y d} edist x y^{3/2−n}
+ 3^{3/2+c} 1_{(ball y d)ᶜ} edist x y^{−(n+c)}` (measurable).
**Pointwise `I(x) ≤ F(x)` for all `x`** — this is the stated lemma `kerBound_mul_rpow_le` (for
`0 ≤ c < 1`; it needs no hypothesis on `Ω` or `n`) (`r := dist x y`):
1. `δ(x) = 0` (whether or not `x ∈ Ω`): then `x ≠ y` (as `δ(y) > 0`), far branch, `kerBound = 0 · edist^{−(n+1)} = 0` (finite power since
   `edist ≠ 0`), and `I = ∞·0·∞ = 0` (`zero_mul`, `mul_zero` in this order).
2. `δ(x) > 0`, far branch (`3δ(x) ≤ r`): `I = ofReal(δx)^{1−c} edist^{−(n+1)}`
   (`−2 + 3 − c = 1 − c`); `δ(x) ≤ r/3 ≤ r`, `1 − c > 0` ⇒ `ofReal(δx)^{1−c} ≤ edist^{1−c}`, so
   `I ≤ edist^{−(n+c)}`; and `r ≥ 3d/4` (`d ≤ δ(x) + r ≤ 4r/3`, `bdist_le_bdist_add_dist`), i.e.
   `x ∉ ball y (3d/4)`.
3. `δ(x) > 0`, near branch (`r < 3δ(x)`). If `r = 0` (`x = y ∈ ball y d`): either `3/2 − n ≥ 0` and
   `I = 0`, or both `I` and the second term of `F` are `∞` (coefficient `> 0`). If `r > 0`:
   `I = ofReal(δx)^{−3/2−c} edist^{3/2−n}`, and
   `4δ(x) > d` (`d ≤ δ(x) + r < 4δ(x)`), `3δ(x) > r`. If `r < d`: `ofReal(δx)^{−3/2−c} ≤
   ofReal(d/4)^{−3/2−c} = 4^{3/2+c} ofReal(d)^{−3/2−c}`. If `r ≥ d`: `ofReal(δx)^{−3/2−c} ≤
   ofReal(r/3)^{−3/2−c} = 3^{3/2+c} edist^{−3/2−c}`, so `I ≤ 3^{3/2+c} edist^{−(n+c)}`.
   (Negative-exponent monotonicity in `ℝ≥0∞`: pass to `ℝ` via (K1)-type identities and
   `Real.rpow_le_rpow_of_nonpos`, all quantities being positive and finite.)
**Integration** (`lintegral_mono` with `kerBound_mul_rpow_le` for every `x`, after
`setLIntegral_le_lintegral`; `lintegral_add_left`, `lintegral_const_mul`, `lintegral_indicator`):
with `edist x y = edist y x`,
M01 gives `∫⁻_{(ball y (3d/4))ᶜ} edist^{−(n+c)} = ofReal(σ/c·(3d/4)^{−c})`,
`∫⁻_{ball y d} edist^{3/2−n} = ofReal(σ/(3/2)·d^{3/2})`, `∫⁻_{(ball y d)ᶜ} edist^{−(n+c)} =
ofReal(σ/c·d^{−c})`. Total `= ofReal(B)·ofReal(d)^{−c}`.

---

## 2. `Theorem33.lean`

### 2.1 `sigmaFinite_restrict_of_lintegral_bdist_sq_lt_top`

`S := range (fun k : ℕ ↦ Ωᶜ ∪ A k)`, `A k := {x | ((k:ℝ)+1)⁻¹ < δ(x)}` (open, `⊆ Ω` since `δ = 0`
off `Ω`). Apply `Measure.sigmaFinite_of_countable (countable_range _)`:
- `(μ.restrict Ω)(Ωᶜ ∪ A k) = μ(A k)` (`Measure.restrict_apply`, measurable set); and
  `1_{A k} ≤ (k+1)² ofReal(δ²)` pointwise, so `μ(A k) ≤ (k+1)² ∫⁻ ofReal(δ²) dμ < ∞`
  (`lintegral_indicator_one`, `lintegral_mono`, `lintegral_const_mul'`).
- `⋃₀ S = univ`: `x ∉ Ω` lies in the `k = 0` set; for `x ∈ Ω`, `δ(x) > 0` (`bdist_pos hΩo hne`) and
  `exists_nat_one_div_lt` gives `k`.

### 2.2 `aestronglyMeasurable_of_bdist_sq_mul`

`g x := (δ x ^ 2)⁻¹ * (δ x ^ 2 * f x)` is a.e.-strongly measurable
(`((measurable_bdist Ω).pow_const 2).inv.aestronglyMeasurable.mul hf`) and `g = f` on `Ω`
(`δ > 0`, `inv_mul_cancel_left₀`); conclude with `AEStronglyMeasurable.congr` and
`(ae_restrict_iff' hΩo.measurableSet).2`.

### 2.3 `IsReflection.exists_lintegral_abs_reflKernel_le`

`(C_k, -, h)` from 1.11, `C₃` from 1.12; `C := C_k C₃`. For `x ∈ Ω`: `∫⁻_Ω ofReal|k| ≤
∫⁻_Ω ofReal C_k · kerBound` (`setLIntegral_mono'`, pointwise 1.11 for `y ∈ Ω`) `≤ ofReal C_k ·
∫⁻ kerBound(x, ·)` (`lintegral_const_mul'`, `setLIntegral_le_lintegral`) `≤ ofReal C_k · ofReal C₃ ·
ofReal(δ²)` (1.12, `δ(x) > 0`).

### 2.4 `theorem3_3`

`Nontrivial E` from `hn` (`Module.finrank_pos_iff.1`). `obtain ⟨R₁, z, hz⟩ :=
hΩ.exists_isReflection`; `C₀` from 2.3; `C := max C₀ 0`. Given `Φ`, `M`, `hM`, `x ∈ Ω`:
1. `M ≥ 0` (`(abs_nonneg _).trans (hM x)`).
2. `ofReal|Φ x| = ‖∫ k(x,y) ΔΦ(y) dy‖ₑ` (1.5, `Real.eNorm_eq_ofReal_abs`) `≤ ∫⁻ ‖k ΔΦ‖ₑ`
   (`eNorm_integral_le_lintegral_eNorm`) `= ∫⁻_Ω ofReal|k|·‖ΔΦ‖ₑ` (`eNorm_mul`; the integrand
   vanishes off `Ω` because `ΔΦ y = 0` for `y ∉ tsupport Φ`, M01
   `laplacian_eq_zero_of_notMem_tsupport`; `setLIntegral_eq_of_support_subset`) `≤ ofReal M ·
   ∫⁻_Ω ofReal|k|` (`‖ΔΦ y‖ₑ ≤ ofReal M`) `≤ ofReal M · ofReal C · ofReal(δ²)`.
3. Back to `ℝ`: `ENNReal.ofReal_le_ofReal_iff` (right side `≥ 0`), `ENNReal.ofReal_mul`. ∎

### 2.5 `solFun`, `solMeasure`, `IsReflection.aestronglyMeasurable_solFun`

`solFun Ω R₁ z f y = ∫ x in Ω, k(x, y) f(x)`, `solMeasure Ω R₁ z μ y = ∫ x in Ω, k(x, y) ∂μ`.
`aestronglyMeasurable_solFun`: `AEStronglyMeasurable.integral_prod_right'` (outer measure
`volume.restrict Ω` in `y`, inner `volume.restrict Ω` in `x`) applied to
`F (y, x) := k(x, y) * f x`, a.e.-strongly measurable on the product
(`(measurable_reflKernel hz.measurable).comp measurable_swap` and `hf.comp_snd`).

### 2.6 `IsReflection.memLp_one_solFun`

`C := C₀` (2.3). Let `f` with `δ²f ∈ L¹(Ω)`; `f` is a.e.-strongly measurable (2.2 with
`hΩ.isOpen`, `hΩ.ne_univ`), hence so is `S f` (2.5).
`∫⁻_Ω ‖Sf(y)‖ₑ dy ≤ ∫⁻_Ω ∫⁻_Ω ofReal|k(x,y)| ‖f x‖ₑ dx dy` (`eNorm_integral_le_lintegral_eNorm`)
`= ∫⁻_Ω ‖f x‖ₑ (∫⁻_Ω ofReal|k(x,y)| dy) dx` (`lintegral_lintegral_swap`, a.e.-measurability from
`measurable_reflKernel` and `hf`; `lintegral_const_mul''`) `≤ ∫⁻_Ω ‖f x‖ₑ ofReal C₀ ofReal(δ(x)²) dx
= ofReal C₀ ∫⁻_Ω ‖δ²f‖ₑ` (`eNorm_mul`, `Real.eNorm_eq_ofReal_abs`, `δ² ≥ 0`). With
`eLpNorm_one_eq_lintegral_eNorm` this is both `MemLp _ 1` (finite) and the norm bound.

### 2.7a `IsReflection.integrable_reflKernel_mul_laplacian` (general `ν`, `g`)

`ν` s-finite, `g` a.e.-strongly measurable on `ν|_Ω` with `∫⁻_Ω ofReal(δ²)‖g‖ₑ dν < ∞`;
`F(y, x) := k(x, y) g(x) ΔΦ(y)` on `volume.prod (ν.restrict Ω)`.
1. A.e.-strong measurability: `(measurable_reflKernel hz.measurable).comp measurable_swap`,
   `hg.comp_snd`, and `ΔΦ ∘ fst` continuous.
2. `M_Φ` with `|ΔΦ| ≤ M_Φ` (`Continuous.bounded_above_of_compact_support`, `hΦ.laplacian`).
3. Finiteness: `lintegral_prod_symm` (Tonelli, integrate in `y` first):
   `∫⁻ ‖F‖ = ∫⁻_x ‖g x‖ₑ ∫⁻_y ofReal|k(x,y)| ‖ΔΦ y‖ₑ dy dν|_Ω ≤ ofReal M_Φ ∫⁻_Ω ‖g x‖ₑ ∫⁻_Ω ofReal|k(x,y)| dy dν`
   (`ΔΦ y = 0` off `Ω`, M01 `laplacian_eq_zero_of_notMem_tsupport`; `setLIntegral_eq_of_support_subset`)
   `≤ ofReal(M_Φ C₀) ∫⁻_Ω ofReal(δ²)‖g‖ₑ dν < ∞` (2.3 for `x ∈ Ω`).

### 2.7b `IsReflection.integral_integral_reflKernel_mul_laplacian`

With 2.7a, `integral_integral_swap` gives
`∫_y ∫_x k(x,y) g(x) ΔΦ(y) dν|_Ω dy = ∫_x ∫_y k(x,y) g(x) ΔΦ(y) dy dν|_Ω`. Left side:
`∫_y (∫_x k g dν|_Ω) ΔΦ(y) dy` (`integral_mul_const`). Right side: `∫_x g(x) (∫_y k(x,y) ΔΦ(y) dy) dν|_Ω`
(`integral_const_mul` after `mul_comm`/`mul_assoc` under `integral_congr_ae`), and for `x ∈ Ω` the
inner integral is `Φ x` (1.5); `setIntegral_congr_fun hΩ.isOpen.measurableSet`.

### 2.7 `IsReflection.integral_solFun_mul_laplacian`

2.7b with `ν := volume`, `g := f`: `f` is a.e.-strongly measurable on `Ω` (2.2 with
`hf.aestronglyMeasurable`), and `∫⁻_Ω ofReal(δ²)‖f‖ₑ = ∫⁻_Ω ‖δ²f‖ₑ < ∞` (`eNorm_mul`,
`hf.hasFiniteIntegral`).

### 2.8 `IsReflection.integrable_solMeasure`

`C := C₀` (2.3). Given `μ` with `∫⁻ ofReal(δ²) dμ < ∞`: `SFinite (μ.restrict Ω)` (2.1 with
`hΩ.isOpen`, `hΩ.ne_univ`). A.e.-strong measurability: `AEStronglyMeasurable.integral_prod_right'`
with inner measure `μ.restrict Ω` and `F (y, x) := k(x, y)` (measurable). Then
`∫⁻_Ω ‖Sμ‖ₑ ≤ ∫⁻_Ω ∫⁻_Ω ofReal|k(x,y)| dμ(x) dy = ∫⁻_Ω (∫⁻_Ω ofReal|k(x,y)| dy) dμ(x)`
(`lintegral_lintegral_swap`) `≤ ∫⁻_Ω ofReal C₀ ofReal(δ²) dμ ≤ ofReal C₀ ∫⁻ ofReal(δ²) dμ`
(`setLIntegral_le_lintegral`). `Integrable` = measurability + `HasFiniteIntegral` (finite bound).

### 2.9 `IsReflection.isWeakLaplacian_solMeasure`

1. `LocallyIntegrableOn (Sμ) Ω`: 2.8 gives `IntegrableOn _ Ω`; `IntegrableOn.locallyIntegrableOn`.
2. Test function `Φ`: 2.7b with `ν := μ.restrict Ω` (s-finite by 2.1), `g := 1`
   (`∫⁻_Ω ofReal(δ²) d(μ|_Ω) ≤ ∫⁻ ofReal(δ²) dμ < ∞`); `(μ.restrict Ω).restrict Ω = μ.restrict Ω`
   (`Measure.restrict_restrict_of_subset subset_rfl`), so `∫ Sμ ΔΦ = ∫_Ω Φ dμ = ∫ Φ dμ`
   (`setIntegral_eq_integral_of_forall_compl_eq_zero`, `Φ = 0` off `tsupport Φ ⊆ Ω`,
   `image_eq_zero_of_notMem_tsupport`).

---

## 3. `Theorem34.lean`

### 3.1 `IsC2Domain.exists_lintegral_kerBound_rpow_le` (Schur bound, `1 < q`)

`q' := Real.conjExponent q` (`hpq := Real.HolderConjugate.conjExponent hq`), `a := 1/(q q')`,
`b := a q' = 1/q ∈ (0, 1)`, `c := a q = 1/q' ∈ (0, 1)` (`1/q + 1/q' = 1`, both positive). `A` from
1.13 with `b`, `B` from 1.14 with `c`; `M := max A 0 ^ (q/q') · max B 0`.
Apply `Disc.schur_test_weighted` with `X := E`, `ν := volume.restrict Ω` (s-finite),
`k x y := ofReal(δx)^{−2} kerBound x y`, `h x := ofReal(δx)^{−a}`, `p := q`, `q := q'`:
- `hk`: product of `(ENNReal.measurable_ofReal.comp (measurable_bdist Ω)).pow_const _ ∘ fst` and
  `measurable_kerBound`; `hh` similar.
- `h0`, `htop`: `ae_restrict_of_forall_mem hΩ.isOpen.measurableSet`; for `x ∈ Ω`, `ofReal(δx) ∈ (0, ∞)`
  so its `(−a)`-power is `≠ 0` (`ENNReal.rpow_pos`) and `≠ ∞` (`ENNReal.rpow_ne_top_of_ne_zero`).
- `hA`: `h y ^ q' = ofReal(δy)^{−b}` (`← ENNReal.rpow_mul`, `−a q' = −b`), and 1.13 for `x ∈ Ω`.
- `hB`: `h x ^ q = ofReal(δx)^{−c}`, and 1.14 for `y ∈ Ω` (`δ(y) > 0`).
- Conclusion `∫⁻(∫⁻ k F)^q ≤ ofReal(A)^{q/q'} ofReal(B) ∫⁻ F^q`; `ofReal(A)^{q/q'} =
  ofReal(A^{q/q'})` (`ENNReal.ofReal_rpow_of_nonneg`).

### 3.2 `IsC2Domain.exists_lintegral_kerBound_rpow_le'` (transposed, `1 < p`)

Same with the kernel `k' y x := ofReal(δx)^{−2} kerBound x y` (measurable via `measurable_swap`),
`a := 1/(p p')`: `hA'` is 1.14 with `c := a p' = 1/p`, `hB'` is 1.13 with `b := a p = 1/p'`.
`M := max B 0 ^ (p/p') · max A 0`.

### 3.3 `IsReflection.exists_abs_mul_rpow_le`

`C := C_k` (1.11). For `x ∈ Ω`: `ofReal(|Φ x| δ^{−2}) = ofReal|Φ x| · ofReal(δ)^{−2}`
(`ENNReal.ofReal_mul`, `ENNReal.ofReal_rpow_of_pos`); `ofReal|Φ x| ≤ ∫⁻_Ω ofReal|k(x,y)| ‖ΔΦ y‖ₑ`
(as in 2.4) `≤ ofReal C_k ∫⁻_Ω kerBound x y ‖ΔΦ y‖ₑ`; move `ofReal(δx)^{−2}` inside
(`lintegral_const_mul'`, it is `≠ ∞`).

### 3.4 `theorem3_4`

`Nontrivial E`; reflection data; `C` from 3.3, `M₀` from 3.1; `M := max C 0 ^ q · M₀`.
For `x ∈ Ω`: `|Φ|^q δ^{−2q} = (|Φ| δ^{−2})^q` (`Real.mul_rpow`, `Real.rpow_mul`, `δ > 0`), so
`ofReal(|Φ|^qδ^{−2q}) = ofReal(|Φ|δ^{−2})^q` (`ENNReal.ofReal_rpow_of_nonneg`)
`≤ (ofReal C · ∫⁻_Ω K(x,y) F(y) dy)^q` with `F := ‖ΔΦ‖ₑ` (`ENNReal.rpow_le_rpow`, `q ≥ 0`)
`= ofReal(C)^q (∫⁻ K F)^q` (`ENNReal.mul_rpow_of_nonneg`). Integrate over `Ω`
(`setLIntegral_mono'`, `lintegral_const_mul'`), apply 3.1 (`F` measurable: `Δ Φ` continuous), and
`F^q = ofReal(|ΔΦ|^q)` (`Real.eNorm_eq_ofReal_abs`, `ENNReal.ofReal_rpow_of_nonneg`).

### 3.5 `IsReflection.exists_lintegral_enorm_solFun_rpow_le` (`1 < p`)

`C_k` (1.11), `M₁` (3.2); `C := max C_k 0 ^ p · M₁`. For `y ∈ Ω`:
`‖Sf(y)‖ₑ ≤ ∫⁻_Ω ofReal|k(x,y)| ‖f x‖ₑ dx ≤ ofReal C_k ∫⁻_Ω ofReal(δx)^{−2} kerBound x y G(x) dx`
with `G := ‖δ²f‖ₑ` (for `x ∈ Ω`: `‖f x‖ₑ = ofReal(δx)^{−2}·G x`, since `ofReal(δx)^{−2}·ofReal(δx²) = 1`).
Raise to `p`, integrate over `Ω`, apply 3.2 (`G` a.e.-measurable from `hf`).

### 3.6 `IsReflection.memLp_solFun` (`1 ≤ p`)

- `p = 1`: `ENNReal.ofReal 1 = 1`; this is 2.6.
- `p > 1`: `P := ENNReal.ofReal p` (`≠ 0, ≠ ∞`, `P.toReal = p`). `f` a.e.-strongly measurable (2.2
  with `hf.1`), `Sf` too (2.5). From `hf`, `∫⁻_Ω ‖δ²f‖ₑ^p < ∞`
  (`lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top`); by 3.5 `∫⁻_Ω ‖Sf‖ₑ^p < ∞`, so `MemLp`
  (`eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top`). Norm bound with constant `C^{1/p}`:
  `eLpNorm g P ν = (∫⁻ ‖g‖ₑ^p)^{1/p}` (`eLpNorm_eq_lintegral_rpow_eNorm_toReal`), `ENNReal.rpow_le_rpow`
  (`1/p ≥ 0`), `ENNReal.mul_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_nonneg`.
  The final constant: `max (C₁) (C^{1/p})` covering both cases (or a `by_cases` before `refine`).

### 3.7 `exists_solution_of_memLp`

`Nontrivial E`; reflection data; `C` from 3.6; `M := max C 0 ^ p`. Given `f`, `u := solFun Ω R₁ z f`:
`MemLp` by 3.6; the weak identity by 2.7, whose hypothesis `IntegrableOn (δ²f) Ω` follows from
`hf.integrable (by simpa using hp : 1 ≤ ENNReal.ofReal p)` with `IsFiniteMeasure (volume.restrict Ω)`
(`isFiniteMeasure_restrict.2 hΩ.isBounded.measure_lt_top.ne`); the lintegral bound from
`∫⁻_Ω ‖u‖ₑ^p = eLpNorm(u)^p ≤ ofReal(C)^p eLpNorm(δ²f)^p = ofReal(C^p) ∫⁻_Ω ‖δ²f‖ₑ^p`.

---

## 4. Lean statements

(Verbatim from the scaffold files; `sorry` bodies omitted.)

### `BrunaOrtegaCerda/Kernel.lean`

```lean
open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

/-! ## Directional derivatives of harmonic functions -/

section Symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symmetry of second derivatives in directional form: `∂_a(∂_u h)(y) = ∂_u(∂_a h)(y)` for `h`
`C²` at `y`. -/
theorem fderiv_fderiv_apply_comm {h : E → ℝ} {y : E} (hh : ContDiffAt ℝ 2 h y) (u a : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ h y u) y a = fderiv ℝ (fun y ↦ fderiv ℝ h y a) y u :=

end Symm

section Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A directional derivative `w ↦ Df(w) v` of a smooth function with `Δf = 0` on an open set `U`
is smooth with vanishing Laplacian on `U` (`Δ` commutes with `∂_v`, by the symmetry of second
derivatives). -/
theorem fderiv_apply_harmonic {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hΔ : ∀ w ∈ U, Δ f w = 0) (v : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ fderiv ℝ f w v) U ∧
      ∀ w ∈ U, Δ (fun w ↦ fderiv ℝ f w v) w = 0 :=

end Harmonic

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {Ω : Set E} {R₁ : ℝ} {z : E → E}

/-! ## Reflection data -/

/-- **Reflection data** for `Ω` (M05, `IsC2Domain.exists_reflection`): a radius `R₁ > 0` and a
measurable map `z` such that for `x ∈ Ω` with `δ(x) ≤ R₁`, `|x − z(x)| = 2δ(x)` and
`|z(x) − y| ≥ δ(x)` for every `y ∈ Ω` (`z(x) = 2p(x) − x` is the reflected point of p. 578). -/
structure IsReflection (Ω : Set E) (R₁ : ℝ) (z : E → E) : Prop where
  pos : 0 < R₁
  measurable : Measurable z
  dist_eq : ∀ x ∈ Ω, bdist Ω x ≤ R₁ → dist x (z x) = 2 * bdist Ω x
  le_dist : ∀ x ∈ Ω, bdist Ω x ≤ R₁ → ∀ y ∈ Ω, bdist Ω x ≤ dist (z x) y

/-- The reflected point lies outside `Ω` (for `Ω` open, `Ω ≠ univ`, so that `δ > 0` on `Ω`). -/
theorem IsReflection.notMem (hz : IsReflection Ω R₁ z) (hΩo : IsOpen Ω) (hne : Ω ≠ univ)
    {x : E} (hx : x ∈ Ω) (hxR : bdist Ω x ≤ R₁) : z x ∉ Ω :=

end Reflection

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {R₁ : ℝ} {z : E → E}

/-- A bounded `C²` domain has reflection data. -/
theorem IsC2Domain.exists_isReflection [Nontrivial E] (hΩ : IsC2Domain Ω) :
    ∃ R₁ z, IsReflection Ω R₁ z :=

/-! ## The Taylor polynomial `h_x` and the kernel -/

/-- The second-order Taylor polynomial of `w ↦ Γ(w − y)` at `w = c`, evaluated at `w = x`
(p. 578): `Γ(c − y) + DΓ(c − y)(x − c) + ½ D²Γ(c − y)(x − c, x − c)`. -/
def fundSolTaylor (c x y : E) : ℝ :=
  fundSol (c - y) + fderiv ℝ fundSol (c - y) (x - c) +
    2⁻¹ * iteratedFDeriv ℝ 2 fundSol (c - y) (fun _ ↦ x - c)

theorem contDiffOn_fundSolTaylor (c x : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ fundSolTaylor c x y) {c}ᶜ :=

/-- `y ↦ h(c, x, y)` is harmonic off `c` ("one can subtract to `G(x, y)` any harmonic function",
p. 578). -/
theorem harmonicOnNhd_fundSolTaylor (c x : E) :
    HarmonicOnNhd (fun y ↦ fundSolTaylor c x y) {c}ᶜ :=

/-- The Taylor polynomial annihilates `ΔΦ` when the base point `c` is outside `Ω`. -/
theorem integral_fundSolTaylor_mul_laplacian {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ) {c : E}
    (hc : c ∉ Ω) (x : E) : ∫ y, fundSolTaylor c x y * Δ Φ y = 0 :=

/-- **The kernel of Theorems 3.3 and 3.4** (p. 578):
`k(x, y) = Γ(x − y) − h_x(y)` for `δ(x) ≤ R₁`, `k(x, y) = Γ(x − y)` otherwise. -/
def reflKernel (Ω : Set E) (R₁ : ℝ) (z : E → E) (x y : E) : ℝ :=
  fundSol (x - y) - if bdist Ω x ≤ R₁ then fundSolTaylor (z x) x y else 0

/-- `Γ` is Borel measurable (continuous off `0`). -/
theorem measurable_fundSol : Measurable (fundSol (E := E)) :=

theorem measurable_reflKernel (hz : Measurable z) :
    Measurable (Function.uncurry (reflKernel Ω R₁ z)) :=

/-- **Representation formula** with the corrected kernel: `Φ(x) = ∫ k(x, y) ΔΦ(y) dy` for
`x ∈ Ω` (p. 578). -/
theorem IsReflection.integral_reflKernel_mul_laplacian [Nontrivial E] (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ) {x : E} (hx : x ∈ Ω) :
    ∫ y, reflKernel Ω R₁ z x y * Δ Φ y = Φ x :=

/-! ## Pointwise bounds -/

/-- The majorant of `|k(x, y)|`: `δ(x)³ |x − y|^{−n−1}` if `|x − y| ≥ 3δ(x)`,
`δ(x)^{1/2} |x − y|^{3/2−n}` otherwise. -/
def kerBound (Ω : Set E) (x y : E) : ℝ≥0∞ :=
  if 3 * bdist Ω x ≤ dist x y then
    ENNReal.ofReal (bdist Ω x) ^ (3 : ℝ) * edist x y ^ (-((finrank ℝ E : ℝ) + 1))
  else ENNReal.ofReal (bdist Ω x) ^ ((1 : ℝ) / 2) * edist x y ^ ((3 : ℝ) / 2 - finrank ℝ E)

theorem measurable_kerBound : Measurable (Function.uncurry (kerBound (E := E) Ω)) :=

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The far branch of `kerBound` as a real expression (`x ≠ y`). -/
theorem kerBound_eq_far {x y : E} (h : 3 * bdist Ω x ≤ dist x y) (hxy : 0 < dist x y) :
    kerBound Ω x y =
      ENNReal.ofReal (bdist Ω x ^ 3 * dist x y ^ (-((finrank ℝ E : ℝ) + 1))) :=

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The near branch of `kerBound` as a real expression (`x ≠ y`). -/
theorem kerBound_eq_near {x y : E} (h : dist x y < 3 * bdist Ω x) (hxy : 0 < dist x y) :
    kerBound Ω x y =
      ENNReal.ofReal (bdist Ω x ^ ((1 : ℝ) / 2) * dist x y ^ ((3 : ℝ) / 2 - finrank ℝ E)) :=

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `kerBound Ω x x = ∞` when `δ(x) > 0` and `n ≥ 2` (`0 ^ (3/2 − n) = ∞`). -/
theorem kerBound_self (hn : 2 ≤ finrank ℝ E) {x : E} (hx : 0 < bdist Ω x) :
    kerBound Ω x x = ∞ :=

/-- **Far field** (p. 578, Taylor's formula): `|k(x, y)| ≤ C δ(x)³ |x − y|^{−n−1}` for
`|x − y| ≥ 3δ(x)`, `δ(x) ≤ R₁` (any `y`).  No hypothesis on `Ω`: if `δ(x) = 0` then `z(x) = x`,
`k(x, ·) = 0` and both sides vanish. -/
theorem IsReflection.exists_abs_reflKernel_le_far (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ x ∈ Ω, bdist Ω x ≤ R₁ → ∀ y, 3 * bdist Ω x ≤ dist x y →
      |reflKernel Ω R₁ z x y| ≤ C * bdist Ω x ^ 3 * dist x y ^ (-((finrank ℝ E : ℝ) + 1)) :=

/-- **Near field, `n ≥ 3`** (p. 578): `|k(x, y)| ≤ C |x − y|^{2−n}` for `y ∈ Ω`, `y ≠ x`,
`|x − y| < 3δ(x)`, `δ(x) ≤ R₁`. -/
theorem IsReflection.exists_abs_reflKernel_le_near_of_three_le (hn : 3 ≤ finrank ℝ E)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ x ∈ Ω, bdist Ω x ≤ R₁ → ∀ y ∈ Ω, y ≠ x → dist x y < 3 * bdist Ω x →
      |reflKernel Ω R₁ z x y| ≤ C * dist x y ^ (2 - (finrank ℝ E : ℝ)) :=

/-- **Near field, `n = 2`** (p. 578): `|k(x, y)| ≤ C (1 + log(3δ(x)/|x − y|))` for `y ∈ Ω`,
`y ≠ x`, `|x − y| < 3δ(x)`, `δ(x) ≤ R₁`. -/
theorem IsReflection.exists_abs_reflKernel_le_near_of_two (h2 : finrank ℝ E = 2)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ x ∈ Ω, bdist Ω x ≤ R₁ → ∀ y ∈ Ω, y ≠ x → dist x y < 3 * bdist Ω x →
      |reflKernel Ω R₁ z x y| ≤ C * (1 + Real.log (3 * bdist Ω x / dist x y)) :=

/-- **Interior points** (`δ(x) > R₁`, where `k(x, y) = Γ(x − y)`; p. 578: "it is enough to prove
the inequality for points `x` close to `∂Ω`"). -/
theorem exists_abs_reflKernel_le_interior (hn : 2 ≤ finrank ℝ E)
    (hΩb : Bornology.IsBounded Ω) (hR₁ : 0 < R₁) :
    ∃ C : ℝ, ∀ x ∈ Ω, R₁ < bdist Ω x → ∀ y ∈ Ω, y ≠ x →
      ENNReal.ofReal |reflKernel Ω R₁ z x y| ≤ ENNReal.ofReal C * kerBound Ω x y :=

/-- **Unified pointwise bound** `|k(x, y)| ≤ C · kerBound Ω x y` for `x, y ∈ Ω`. -/
theorem IsReflection.exists_abs_reflKernel_le (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ω, ∀ y ∈ Ω,
      ENNReal.ofReal |reflKernel Ω R₁ z x y| ≤ ENNReal.ofReal C * kerBound Ω x y :=

/-! ## Integrals of the majorant -/

/-- `∫ kerBound(x, y) dy ≤ C δ(x)²` (`C = σ_n (1/3 + 2√3)`): the estimate behind Theorem 3.3. -/
theorem lintegral_kerBound_le [Nontrivial E] :
    ∃ C : ℝ, ∀ (Ω : Set E) (x : E), 0 < bdist Ω x →
      ∫⁻ y, kerBound Ω x y ≤ ENNReal.ofReal C * ENNReal.ofReal (bdist Ω x ^ 2) :=

/-- **Schur integral in `y`** (weights `δ(y)^{−b}`, `0 ≤ b < 1`; uses the boundary estimates of
M05): `∫_Ω δ(x)^{−2} kerBound(x, y) δ(y)^{−b} dy ≤ A δ(x)^{−b}`. -/
theorem IsC2Domain.exists_lintegral_kerBound_mul_rpow_le (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∃ A : ℝ, ∀ x ∈ Ω,
      ∫⁻ y in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y *
          ENNReal.ofReal (bdist Ω y) ^ (-b) ≤
        ENNReal.ofReal A * ENNReal.ofReal (bdist Ω x) ^ (-b) :=

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise majorant for the Schur integral in `x` (`0 ≤ c < 1`, `δ(y) > 0`): on
`|x − y| < 3δ(x)` one only has `δ(x) > max(|x − y|/3, δ(y)/4)`, hence the split at `|x − y| = δ(y)`;
on `|x − y| ≥ 3δ(x)` one has `|x − y| ≥ 3δ(y)/4`. -/
theorem kerBound_mul_rpow_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {y : E} (hy : 0 < bdist Ω y)
    (x : E) :
    ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y * ENNReal.ofReal (bdist Ω x) ^ (-c) ≤
      (ball y (3 / 4 * bdist Ω y))ᶜ.indicator
          (fun x ↦ edist x y ^ (-((finrank ℝ E : ℝ) + c))) x +
        ENNReal.ofReal (4 ^ ((3 : ℝ) / 2 + c) * bdist Ω y ^ (-((3 : ℝ) / 2 + c))) *
          (ball y (bdist Ω y)).indicator (fun x ↦ edist x y ^ ((3 : ℝ) / 2 - finrank ℝ E)) x +
        ENNReal.ofReal (3 ^ ((3 : ℝ) / 2 + c)) *
          (ball y (bdist Ω y))ᶜ.indicator (fun x ↦ edist x y ^ (-((finrank ℝ E : ℝ) + c))) x :=

/-- **Schur integral in `x`** (weights `δ(x)^{−c}`, `0 < c < 1`; no boundary estimate needed):
`∫_Ω δ(x)^{−2} kerBound(x, y) δ(x)^{−c} dx ≤ B δ(y)^{−c}`. -/
theorem exists_lintegral_kerBound_mul_rpow_le' [Nontrivial E] {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) :
    ∃ B : ℝ, ∀ (Ω : Set E) (y : E), 0 < bdist Ω y →
      ∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y *
          ENNReal.ofReal (bdist Ω x) ^ (-c) ≤
        ENNReal.ofReal B * ENNReal.ofReal (bdist Ω y) ^ (-c) :=

end Kernel

end BrOC
```

### `BrunaOrtegaCerda/Theorem33.lean`

```lean
open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

section SigmaFinite

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Ω : Set E}

/-- A measure with `∫ δ² dμ < ∞` is `σ`-finite on `Ω` (`Ω` open, `Ω ≠ univ`): the sets
`{δ > 1/(k+1)}` exhaust `Ω` and have finite measure. -/
theorem sigmaFinite_restrict_of_lintegral_bdist_sq_lt_top (hΩo : IsOpen Ω) (hne : Ω ≠ univ)
    {μ : Measure E} (hμ : ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞) :
    SigmaFinite (μ.restrict Ω) :=

/-- If `δ² f` is a.e. strongly measurable on `Ω` (`Ω` open, `Ω ≠ univ`), so is `f`
(`f = δ⁻² · δ² f` on `Ω`). -/
theorem aestronglyMeasurable_of_bdist_sq_mul (hΩo : IsOpen Ω) (hne : Ω ≠ univ) {ν : Measure E}
    {f : E → ℝ} (hf : AEStronglyMeasurable (fun x ↦ bdist Ω x ^ 2 * f x) (ν.restrict Ω)) :
    AEStronglyMeasurable f (ν.restrict Ω) :=

end SigmaFinite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {R₁ : ℝ} {z : E → E}

/-! ## Theorem 3.3 -/

/-- `∫_Ω |k(x, y)| dy ≤ C δ(x)²` for `x ∈ Ω` (p. 578). -/
theorem IsReflection.exists_lintegral_abs_reflKernel_le (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ x ∈ Ω, ∫⁻ y in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y| ≤
      ENNReal.ofReal C * ENNReal.ofReal (bdist Ω x ^ 2) :=

/-- **Theorem 3.3** (p. 577). For a bounded `C²` domain there is `C` such that every test function
`Φ` on `Ω` satisfies `|Φ(x)| ≤ C δ(x)² ‖ΔΦ‖_∞` for `x ∈ Ω` (here `‖ΔΦ‖_∞ ≤ M`). -/
theorem theorem3_3 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) :
    ∃ C : ℝ, ∀ Φ : E → ℝ, IsTestFunction Ω Φ → ∀ M : ℝ, (∀ y, |Δ Φ y| ≤ M) →
      ∀ x ∈ Ω, |Φ x| ≤ C * bdist Ω x ^ 2 * M :=

/-! ## The solution operators -/

/-- The solution operator for functions: `S f (y) = ∫_Ω k(x, y) f(x) dx`. -/
def solFun (Ω : Set E) (R₁ : ℝ) (z : E → E) (f : E → ℝ) (y : E) : ℝ :=
  ∫ x in Ω, reflKernel Ω R₁ z x y * f x

/-- The solution operator for measures: `S μ (y) = ∫_Ω k(x, y) dμ(x)`. -/
def solMeasure (Ω : Set E) (R₁ : ℝ) (z : E → E) (μ : Measure E) (y : E) : ℝ :=
  ∫ x in Ω, reflKernel Ω R₁ z x y ∂μ

theorem IsReflection.aestronglyMeasurable_solFun (hz : IsReflection Ω R₁ z) {f : E → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    AEStronglyMeasurable (solFun Ω R₁ z f) (volume.restrict Ω) :=

/-- `S f ∈ L¹(Ω)` with `‖S f‖₁ ≤ C ‖δ² f‖₁` (Tonelli and `∫_Ω |k(x, y)| dy ≲ δ(x)²`). -/
theorem IsReflection.memLp_one_solFun (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ f : E → ℝ, MemLp (fun x ↦ bdist Ω x ^ 2 * f x) 1 (volume.restrict Ω) →
      MemLp (solFun Ω R₁ z f) 1 (volume.restrict Ω) ∧
        eLpNorm (solFun Ω R₁ z f) 1 (volume.restrict Ω) ≤
          ENNReal.ofReal C * eLpNorm (fun x ↦ bdist Ω x ^ 2 * f x) 1 (volume.restrict Ω) :=

/-- **Fubini integrability** for the solution operators: for an s-finite `ν` and `g` with
`∫_Ω δ² |g| dν < ∞`, `(y, x) ↦ k(x, y) g(x) ΔΦ(y)` is integrable on `volume × ν|_Ω`. -/
theorem IsReflection.integrable_reflKernel_mul_laplacian (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) (hz : IsReflection Ω R₁ z) {ν : Measure E} [SFinite ν] {g : E → ℝ}
    (hg : AEStronglyMeasurable g (ν.restrict Ω))
    (hgδ : ∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x ^ 2) * ‖g x‖ₑ ∂ν < ∞) {Φ : E → ℝ}
    (hΦ : IsTestFunction Ω Φ) :
    Integrable (fun q : E × E ↦ reflKernel Ω R₁ z q.2 q.1 * g q.2 * Δ Φ q.1)
      (volume.prod (ν.restrict Ω)) :=

/-- **The weak identity for the solution operators** (Fubini and the representation formula):
`∫ (∫_Ω k(x, y) g(x) dν(x)) ΔΦ(y) dy = ∫_Ω g Φ dν`. -/
theorem IsReflection.integral_integral_reflKernel_mul_laplacian (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) (hz : IsReflection Ω R₁ z) {ν : Measure E} [SFinite ν] {g : E → ℝ}
    (hg : AEStronglyMeasurable g (ν.restrict Ω))
    (hgδ : ∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x ^ 2) * ‖g x‖ₑ ∂ν < ∞) {Φ : E → ℝ}
    (hΦ : IsTestFunction Ω Φ) :
    ∫ y, (∫ x in Ω, reflKernel Ω R₁ z x y * g x ∂ν) * Δ Φ y = ∫ x in Ω, g x * Φ x ∂ν :=

/-- **`Δ (S f) = f`** in the sense of distributions on `Ω`: `∫ (S f) ΔΦ = ∫_Ω f Φ` for every test
function `Φ` (Fubini and the representation formula), whenever `δ² f ∈ L¹(Ω)`. -/
theorem IsReflection.integral_solFun_mul_laplacian (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) {f : E → ℝ}
    (hf : IntegrableOn (fun x ↦ bdist Ω x ^ 2 * f x) Ω) {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ) :
    ∫ y, solFun Ω R₁ z f y * Δ Φ y = ∫ x in Ω, f x * Φ x :=

/-- `S μ ∈ L¹(Ω)` with `‖S μ‖₁ ≤ C ∫ δ² dμ` (p. 577: "`‖u‖₁ ≤ CM`"). -/
theorem IsReflection.integrable_solMeasure (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ μ : Measure E, ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞ →
      Integrable (solMeasure Ω R₁ z μ) (volume.restrict Ω) ∧
        ∫⁻ y in Ω, ‖solMeasure Ω R₁ z μ y‖ₑ ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ :=

/-- **`Δ (S μ) = μ`** weakly on `Ω` when `∫ δ² dμ < ∞` (replaces Hahn–Banach and Riesz, p. 578). -/
theorem IsReflection.isWeakLaplacian_solMeasure (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) {μ : Measure E}
    (hμ : ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞) :
    IsWeakLaplacian Ω (solMeasure Ω R₁ z μ) μ :=

end BrOC
```

### `BrunaOrtegaCerda/Theorem34.lean`

```lean
open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {R₁ : ℝ} {z : E → E}

/-! ## The Schur bounds for the kernel `δ(x)^{−2} kerBound(x, y)` -/

/-- **Schur bound** (weights `δ^{−a}`, `a = 1/(q q')`): the kernel `δ(x)^{−2} kerBound(x, y)` is
bounded on `L^q(Ω)`, `1 < q < ∞`. -/
theorem IsC2Domain.exists_lintegral_kerBound_rpow_le (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) {q : ℝ} (hq : 1 < q) :
    ∃ M : ℝ, ∀ F : E → ℝ≥0∞, AEMeasurable F (volume.restrict Ω) →
      ∫⁻ x in Ω, (∫⁻ y in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y * F y) ^ q ≤
        ENNReal.ofReal M * ∫⁻ x in Ω, F x ^ q :=

/-- **Transposed Schur bound**: the kernel `(y, x) ↦ δ(x)^{−2} kerBound(x, y)` is bounded on
`L^p(Ω)`, `1 < p < ∞` (same weight, exponents exchanged). -/
theorem IsC2Domain.exists_lintegral_kerBound_rpow_le' (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) {p : ℝ} (hp : 1 < p) :
    ∃ M : ℝ, ∀ G : E → ℝ≥0∞, AEMeasurable G (volume.restrict Ω) →
      ∫⁻ y in Ω, (∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y * G x) ^ p ≤
        ENNReal.ofReal M * ∫⁻ x in Ω, G x ^ p :=

/-! ## Theorem 3.4 -/

/-- Pointwise domination: `|Φ(x)| δ(x)^{−2} ≤ C ∫_Ω δ(x)^{−2} kerBound(x, y) |ΔΦ(y)| dy`. -/
theorem IsReflection.exists_abs_mul_rpow_le (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ Φ : E → ℝ, IsTestFunction Ω Φ → ∀ x ∈ Ω,
      ENNReal.ofReal (|Φ x| * bdist Ω x ^ (-2 : ℝ)) ≤
        ENNReal.ofReal C *
          ∫⁻ y in Ω, ENNReal.ofReal (bdist Ω x) ^ (-2 : ℝ) * kerBound Ω x y * ‖Δ Φ y‖ₑ :=

/-- **Theorem 3.4** (p. 580). For `1 < q < ∞` there is `M` (depending on `q` and `Ω`) such that
every test function `Φ` on `Ω` satisfies `∫_Ω |Φ|^q δ^{−2q} ≤ M ∫_Ω |ΔΦ|^q`. -/
theorem theorem3_4 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {q : ℝ} (hq : 1 < q) :
    ∃ M : ℝ, ∀ Φ : E → ℝ, IsTestFunction Ω Φ →
      ∫⁻ x in Ω, ENNReal.ofReal (|Φ x| ^ q * bdist Ω x ^ (-2 * q)) ≤
        ENNReal.ofReal M * ∫⁻ x in Ω, ENNReal.ofReal (|Δ Φ x| ^ q) :=

/-! ## The solution operator in `L^p` -/

/-- `‖S f‖_p ≤ C ‖δ² f‖_p` for `1 < p < ∞` (transposed Schur bound). -/
theorem IsReflection.exists_lintegral_enorm_solFun_rpow_le (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) (hz : IsReflection Ω R₁ z) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, ∀ f : E → ℝ, AEStronglyMeasurable f (volume.restrict Ω) →
      ∫⁻ y in Ω, ‖solFun Ω R₁ z f y‖ₑ ^ p ≤
        ENNReal.ofReal C * ∫⁻ x in Ω, ‖bdist Ω x ^ 2 * f x‖ₑ ^ p :=

/-- `S f ∈ L^p(Ω)` with `‖S f‖_p ≤ C ‖δ² f‖_p`, `1 ≤ p < ∞`. -/
theorem IsReflection.memLp_solFun (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, ∀ f : E → ℝ,
      MemLp (fun x ↦ bdist Ω x ^ 2 * f x) (ENNReal.ofReal p) (volume.restrict Ω) →
        MemLp (solFun Ω R₁ z f) (ENNReal.ofReal p) (volume.restrict Ω) ∧
          eLpNorm (solFun Ω R₁ z f) (ENNReal.ofReal p) (volume.restrict Ω) ≤
            ENNReal.ofReal C *
              eLpNorm (fun x ↦ bdist Ω x ^ 2 * f x) (ENNReal.ofReal p) (volume.restrict Ω) :=

/-- **The `L^p` solution of `Δu = f`** (p. 580: "given a function `f` (`= R(μ)`) with
`δ² f ∈ L^p(Ω)` there is `u ∈ L^p(Ω)` such that `Δu = f` in the distribution sense, with
`∫_Ω |u|^p ≤ M ∫_Ω δ^{2p} |f|^p`"), `1 ≤ p < ∞`; here `u = S f`. -/
theorem exists_solution_of_memLp (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {p : ℝ}
    (hp : 1 ≤ p) :
    ∃ M : ℝ, ∀ f : E → ℝ,
      MemLp (fun x ↦ bdist Ω x ^ 2 * f x) (ENNReal.ofReal p) (volume.restrict Ω) →
        ∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧
          (∀ Φ : E → ℝ, IsTestFunction Ω Φ → ∫ y, u y * Δ Φ y = ∫ x in Ω, f x * Φ x) ∧
          ∫⁻ y in Ω, ‖u y‖ₑ ^ p ≤ ENNReal.ofReal M * ∫⁻ x in Ω, ‖bdist Ω x ^ 2 * f x‖ₑ ^ p :=

end BrOC
```

---

## 5. NOTEBOOK candidates

Checked against the renders of PDF pp. 8–11 (journal pp. 577–580).

1. **D/S — duality replaced by explicit solution operators (pp. 577–578, TeX l. 365–398).** The paper
   derives "(d) ⇒ (a), `p = 1`" from Theorem 3.3 by Hahn–Banach on `C_c(Ω)`, Riesz representation, and
   "`Δσ = μ` in the weak sense, and then `σ` must be in fact absolutely continuous". Formalization:
   `u = S μ`, `S μ(y) = ∫_Ω k(x, y) dμ(x)`, with `Δ(Sμ) = μ` by Fubini and the representation formula
   (`IsReflection.isWeakLaplacian_solMeasure`) and `‖Sμ‖₁ ≤ C ∫ δ² dμ`
   (`IsReflection.integrable_solMeasure`), the same bound as the paper's `‖u‖₁ ≤ CM`. The step
   "`σ` must be absolutely continuous" is not justified in the paper (it is the fact that a measure
   whose distributional Laplacian is a positive measure is given by an `L¹_loc` function); the
   formalization does not need it. (G, minor + D.)
2. **Verified (no entry; the former G candidate is dropped, rv8 F3) — the near-field bound uses
   `|z − y| ≥ δ(x)` for `y ∈ Ω` (p. 578, l. 409–414, 435–439).** "This is bounded by `c|x − y|^{2−n}`… and by
   `c + log(3δ(x)/|x − y|)`" needs `|∇^j_z G(z, y)| ≲ δ(x)^{2−n−j}`, i.e. `dist(z, Ω) ≳ δ(x)`. The paper
   states this property itself right after the proof of Theorem 3.3 (p. 579, TeX l. 442–445: "…a point `z`
   outside `Ω` such that the distance of `z` to the boundary of `Ω` is comparable to `|z − x|`"). M05's
   construction gives `dist(z, Ω) ≥ δ(x) = |z − x|/2` for `δ(x) ≤ R₁` (`IsC2Domain.exists_reflection`).
3. **Verified (no entry) — the constants `3δ(x)`, `5δ(x)²` of p. 578, l. 435.** With `|x − z| = 2δ(x)`
   the Taylor terms are `≤ 2δ|∇G|` and `½(2δ)²|∇²G| = 2δ²|∇²G|`; the printed `3δ`, `5δ²` are larger, so
   the inequality is correct (not sharp). The far bound `|G − h| ≲ δ³/|x − y|^{n+1}` holds with
   constant `(4/3)3^{n+1}C₃` (`‖D³Γ(w)‖ ≤ C₃|w|^{−n−1}`, `|w − y| ≥ |x − y|/3` on `[z, x]`), and
   `∫_{|x−y|≥3δ} δ³|x−y|^{−n−1} = σ_n δ²/3`.
4. **E-19 (cross-reference) — sign of `c₂` (p. 578, l. 399).** `Φ(x) = ∫ G(x, y)ΔΦ(y)` with
   `G = c₂ log|x − y|` forces `c₂ = +1/2π` (the formalization's `fundSol`), while §2 uses `c₂ < 0`.
   Already in `fixed/SOURCE_DIFFERENCES.md` §4 (E-19).
5. **S/D — Theorem 3.4 by a weighted Schur test (p. 580, l. 545–568).** Shared with M05 (S/D 2). The
   paper uses tubular coordinates, Hardy's inequality and `‖∇²Φ‖_q ≃ ‖ΔΦ‖_q` ([Ste, p. 59],
   Calderón–Zygmund). Formalization: `|Φ(x)|δ(x)^{−2} ≤ C ∫_Ω δ(x)^{−2} kerBound(x, y)|ΔΦ(y)| dy`
   and the Schur test with weight `δ^{−a}`, `a = 1/(q q')`; the two Schur integrals are
   `∫_Ω δ(x)^{−2}kerBound(x,y)δ(y)^{−b}dy ≲ δ(x)^{−b}` (`b = 1/q`, uses
   `∫_{B(x,r)∩Ω} δ^{−s} ≲ r^{n−s}`) and `∫_Ω δ(x)^{−2−c}kerBound(x,y)dx ≲ δ(y)^{−c}` (`c = 1/q'`,
   elementary: on `|x − y| < 3δ(x)` one only has `δ(x) > max(|x − y|/3, δ(y)/4)`).
6. **E-15 (verified) — the Taylor weight in the proof of Theorem 3.4 (p. 580, l. 553).** With `t`
   measured from `p(x)` and `Φ = ∂_nΦ = 0` at `p(x)`, Taylor's formula gives
   `Φ(x) = ∫₀^{δ(x)} (δ(x) − t) ∂²_nΦ(p(x) + tn(x)) dt`: the weight is `δ(x) − t`, not `t`. Already in
   `fixed/SOURCE_DIFFERENCES.md` (E-15, with a counterexample). Not used by the formalization.
7. **S/D — "In the same way as before it is enough to prove the dual statement" (p. 580,
   l. 529–537).** Replaced by `exists_solution_of_memLp`: `u = S f` with `‖Sf‖_p ≲ ‖δ²f‖_p` (transposed
   Schur test for `p > 1`, Tonelli for `p = 1`) and `∫ (Sf)ΔΦ = ∫_Ω fΦ`. Holds for `1 ≤ p < ∞`.
8. **B-01 (verified).** p. 580, l. 529: the printed "`f (= R(μ))`" is the correct reading (the TeX's
   `K(μ)` is a slip); `exists_solution_of_memLp` is applied to `f = R(μ)` in M09.
9. **D — statement forms.** Theorem 3.3: `‖ΔΦ‖_∞` is written as a bound hypothesis
   `∀ y, |ΔΦ y| ≤ M`; Theorem 3.4: the inequality is stated with `lintegral`s in `ℝ≥0∞` (so that it
   also asserts finiteness); both for bounded `C²` domains (the paper: "smooth").
10. **E-23 (cross-reference).** Theorem 3.4: "for any test function in `Ω`" lacks "`Φ`" (p. 580).

## 6. Requests

1. **M12 / README §2.9 (supported by rv8 F8; for the M12 owner):** `BrOC.Disc.schur_test_weighted` lives in the plain file
   `Disc/Projection.lean` (which imports the vendored `OC` library). Please move it (it is not about
   the disc) to a `module` file, e.g. `Harmonic/Schur.lean`; then `Theorem34.lean` (and M09's
   `Section35.lean`, `Theorem31.lean`) can become `module`s and stop importing disc files. Until then
   these three files are plain.
2. **M01:** `measurable_fundSol` is declared in `Kernel.lean` (M01 has no measurability lemma for
   `fundSol`); if M01 adds one, delete it here.
3. **Root file:** done (the root imports `Kernel`, `Theorem33`, `Theorem34`, `Section35`, `Theorem31`).
4. **README §3:** M08 files `Kernel.lean`, `Theorem33.lean` (modules), `Theorem34.lean` (plain);
   dependency graph `M08 ◄─ M01 M02 M05 M12` (M02 for test functions and
   `isWeakLaplacian_zero_of_harmonicOnNhd`, M12 for the Schur test).
5. No change to `Defs.lean` requested.
