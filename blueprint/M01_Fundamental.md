# M01 — Radial calculus, mollifiers and the fundamental solution on `E`

**Paper pages.** No numbered statement. The module supplies the tools that the paper uses without proof:
- the Green functions and the Newtonian kernel on pp. 572–573;
- `σ_n`, the surface measure of the unit sphere, on p. 576;
- the fundamental solution `G(x, y)` and `Φ(x) = ∫ G(x, y) ΔΦ(y) dA(y)` on p. 578;
- the "computation in polar coordinates" on p. 580.

**Files** (all under `BrunaOrtegaCerda/Foundations/`). The README plans two files. The module is split into
four, so that each stays under ~1000 lines of eventual proof:

| file | content |
|---|---|
| `Calculus.lean` | Laplacian calculus (support, regularity, composition with affine maps, radial formula, product rule), Green's symmetric identity, Taylor's formula of order 2 |
| `Radial.lean` | `σ_n = sphereArea E`, polar coordinates, standard radial integrals, local integrability of `‖x‖^{-s}` and `log ‖x‖` |
| `Mollifier.lean` | the radial mollifier `η_R = mollifier R`, `mollify R u = u * η_R`, Lebesgue differentiation, smoothness and `Δ` of convolutions, `L^p` decay as `R → ∞` |
| `Fundamental.lean` | the radial ODE (`radialAvg`), `Γ = fundSol`, `Γ_ε = fundSolReg ε`, the master formula, the representation formula `Φ = Γ * ΔΦ`, derivative bounds of `Γ` |

**Depends on.**
- Mathlib. The main entry points are:
  - `InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis`, `laplacian_congr_nhds`, `ContDiffAt.laplacian_add/sub`;
  - `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`;
  - `integral_fun_norm_addHaar`, `Measure.measurePreserving_homeomorphUnitSphereProd`, `Measure.toSphere_apply_univ`;
  - `ContDiff.parametric_intervalIntegral`, `hasFDerivAt_integral_of_contDiffOn` (interval version);
  - `HasCompactSupport.contDiff_convolution_right`, `HasCompactSupport.hasFDerivAt_convolution_right`, `convolution_precompR_apply`;
  - `tendsto_integral_smul_of_tendsto_average_norm_sub`, `VitaliFamily.ae_tendsto_average_norm_sub` (`Besicovitch.vitaliFamily`), `Besicovitch.tendsto_filterAt`;
  - `map_add_eq_sum_add_integral_iteratedFDeriv` (Taylor with integral remainder);
  - `Real.integral_rpow_mul_exp_neg_mul_Ioi`, `lintegral_image_eq_lintegral_abs_deriv_mul`.
- M00 (`BrunaOrtegaCerda.Basic`) only through its import; no lemma of M00 is used.

**Provides.** Every declaration listed in §8. The ones used by other modules:

| Lean name | used by |
|---|---|
| `sphereArea`, `sphereArea_pos`, `sphereArea_of_finrank_eq_two`, `volume_real_ball_eq` | M02, M04, M05, M07–M11 |
| `integral_comp_norm`, `lintegral_comp_norm`, `lintegral_ball_comp_norm_sub`, `lintegral_compl_ball_comp_norm_sub` | M02, M04, M05, M08, M09, M10 |
| `lintegral_ball_edist_rpow` (`∫_{B(x,r)} \|x−y\|^{-s} = σ_n r^{n−s}/(n−s)`) | M05, M07, M08, M09 |
| `lintegral_compl_ball_edist_rpow` (`∫_{\|x−y\| ≥ r} \|x−y\|^{-s} = σ_n r^{n−s}/(s−n)`) | M08 (`δ³/\|x−y\|^{n+1}`), M09 |
| `lintegral_ball_log_rpow` (`∫_{B(x,r)} log(r/\|x−y\|)^p = σ_n Γ(p+1) n^{-p-1} rⁿ`) | M08, M09 (`n = 2`, p. 580), M10 |
| `locallyIntegrable_norm_rpow`, `locallyIntegrable_log_norm` | M08, M11 |
| `laplacian_comp_sub_left/right`, `laplacian_comp_smul`, `laplacian_comp_normSq`, `laplacian_mul` | M02, M08, M09 (`Δ[Φ((x−y)/τδ(y)) K(x,y)]`), M10 (Kelvin) |
| `laplacian_eq_zero_of_notMem_tsupport`, `tsupport_laplacian_subset`, `hasCompactSupport_laplacian`, `contDiff_laplacian`, `continuousOn_laplacian` | everyone |
| `integral_mul_laplacian_eq` (Green's identity), `integrable_mul_of_continuousOn` | M02, M08, M10, M12, M13 |
| `abs_sub_taylor_two_le` | M08 (the Taylor polynomial `h_x` of §3.4) |
| `mollifier`, `mollify` and their API (`integral_mollifier`, `mollifier_le`, `mollifier_eq_max`, `enorm_mollify_le`, `ae_tendsto_mollify`, `tendsto_mollify_of_continuousAt`, `contDiffAt_mollify`, `laplacian_mollify`, `mollify_congr_ae`, `tendsto_mollify_atTop_of_memLp`) | M02, M07, M10, M11, M12 |
| `contDiff_integral_kernel_mul`, `fderiv_integral_kernel_mul_apply`, `laplacian_integral_kernel_mul` | M02, M09, M12 |
| `fundSol` (`Γ`), `fundSol_of_finrank_eq_two`, `fundSol_neg`, `fundSol_sub_comm`, `fundSol_smul_of_ne_two`, `fundSol_smul_of_eq_two`, `contDiffOn_fundSol`, `laplacian_fundSol`, `harmonicOnNhd_fundSol`, `locallyIntegrable_fundSol`, `norm_fderiv_fundSol` | M08, M09, M10, M11 |
| `exists_norm_iteratedFDeriv_fundSol_le` (`‖D^kΓ(x)‖ ≤ C_k ‖x‖^{2−n−k}`) | M08, M10 |
| `integral_fundSol_mul_laplacian` (`Φ(x) = ∫ Γ(x − y) ΔΦ(y) dy`) | M08, M09, M10, M11 |
| `fundSolReg` (`Γ_ε`) and its API (`laplacian_fundSolReg`, `fundSolReg_eq_fundSol`, `fundSol_le_fundSolReg`, `fundSolReg_le`, `fundSolReg_mono`, `fundSolReg_sub_fundSol_eq`, `fundSolReg_sub_fundSol_smul`) | M02 (radial test functions), M11 |

---

## 0. Overview and route

Notation: `n = finrank ℝ E` and `σ_n = sphereArea E = n · vol(B(0,1))`.

**Radial calculus.**
- Mathlib has `Δ`, but no chain rule for it. We prove:
  - its behaviour under `y ↦ x − y`, `y ↦ y − x` and `y ↦ c y`;
  - the radial formula in the variable `t = ‖x‖²`: `Δ[g(‖·‖²)] = 4t g''(t) + 2n g'(t)`;
  - the product rule.
- Green's symmetric identity is integration by parts twice in each direction of an orthonormal basis.

**Mollifiers.**
- Mathlib's `ContDiffBump` is built from `someContDiffBumpBase E := Nonempty.some …`, so it is **not provably
  radial**. We therefore use the explicit profile `radialCut t = 1 − smoothTransition((4t − 1)/3)` in the
  variable `t = ‖x‖²`.
- `radialCut` is smooth and antitone, `= 1` on `t ≤ 1/4`, `= 0` on `t ≥ 1`, and `> 0` on `t < 1`.
- The mollifier is `η_R(x) = c_E R^{−n} radialCut(‖x‖²/R²)`, with `c_E = 1/∫ radialCut(‖x‖²) dx`.
- Lebesgue differentiation is obtained from `tendsto_integral_smul_of_tendsto_average_norm_sub`, exactly as in
  `OC.ae_tendsto_integral_bumpKernel_mul` (vendored `OrtegaCerdaMultipliers/Potential/Weyl.lean`).

**The radial ODE and `Γ`** (README §2.7). The fundamental solution is not obtained by computing a Newtonian
potential. Instead:
1. For a smooth profile `p`, `radialAvg n p t = ½ ∫₀¹ σ^{n−1} p(tσ²) dσ` solves `4t h' + 2n h = p` on all of `ℝ`,
   and it is smooth by `ContDiff.parametric_intervalIntegral`. Using the variable `t = ‖x‖²` makes smoothness at
   the origin free.
2. Hence `G_ε(t) = G(ε²) − ∫_t^{ε²} radialAvg n h_ε`, with `h_ε` the profile of `η_ε`, gives
   `Γ_ε = G_ε(‖·‖²)`, which is smooth with `ΔΓ_ε = η_ε`.
3. Everything else follows from the **master formula** (`fundSolReg_sub_fundSol_eq`), for `x ≠ 0`:

   `Γ_ε(x) − Γ(x) = σ_n⁻¹ ∫_{‖x‖}^{ε} s^{1−n} (1 − m_ε(s)) ds`, where `m_ε(s) = ∫_{B(0,s)} η_ε ∈ [0,1]` and `m_ε(s) = 1` for `s ≥ ε`.

   The consequences are:
   - `Γ_ε = Γ` off `B(0, ε)`;
   - `Γ ≤ Γ_ε`;
   - monotonicity in `ε`;
   - scaling;
   - in M02, the lower bounds of the mean-value kernel.
4. The representation formula `Φ = Γ * ΔΦ` follows from Green's identity
   (`∫ Γ_ε(x − y) ΔΦ(y) dy = Φ * η_ε(x)`), from `‖Γ_ε − Γ‖₁ ≤ ε²`, and from `Φ * η_ε → Φ`.

**Normalisation.** `Γ(x) = log‖x‖/σ₂ = log‖x‖/(2π)` for `n = 2`, and `Γ(x) = −‖x‖^{2−n}/((n−2)σ_n)` for `n ≠ 2`
(`= ‖x‖/2` for `n = 1`). This is the sign convention of §3.4 (p. 578, `Φ = ∫ G ΔΦ`), with `c₂ = +1/2π` and
`c_n = −1/((n−2)σ_n)`. See NOTEBOOK candidate N1-1 (= E-19).

**Dimension.** The statements use `[Nontrivial E]` (that is, `n ≥ 1`) exactly where a proof needs it: the ODE
uses `n > 0`, `σ_n > 0`, `NoAtoms volume`, and the existence of unit vectors. Dimension `n = 1` is allowed
throughout. Users with `2 ≤ finrank ℝ E` obtain the instance by
`haveI := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega : 0 < finrank ℝ E)`.

**Junk values.**
- `Γ(0) = 0`: `log 0 = 0` and `0 ^ (2 − n) = 0` for `n ≠ 2`.
- `Γ_ε(x)` is meaningful for every `x`.
- For `ε ≤ 0`, `η_ε` and `Γ_ε` are junk, but still smooth; every quantitative lemma assumes `0 < ε`.

---

## 1. `Calculus.lean`

Throughout, `b := stdOrthonormalBasis ℝ E`, indexed by `Fin n`. For `g : E → ℝ` and `v : E` write
`∂_v g := fun y ↦ fderiv ℝ g y v`.

**Basic identity (B).** If `g` is `C²` at `x` (`ContDiffAt ℝ 2 g x`), then

`iteratedFDeriv ℝ 2 g x ![v, v] = fderiv ℝ (∂_v g) x v = fderiv ℝ (fderiv ℝ g) x v v`.

Proof. Mathlib's `iteratedFDeriv_two_apply` gives `iteratedFDeriv 𝕜 2 f z m = fderiv 𝕜 (fderiv 𝕜 f) z (m 0) (m 1)`.
Then apply `fderiv_clm_apply` with `c := fderiv ℝ g`, which is differentiable at `x` since `g` is `C²` there,
and with the constant `u := v`.

Consequently `Δ g x = ∑ i, fderiv ℝ (∂_{b i} g) x (b i)` (`laplacian_eq_iteratedFDeriv_orthonormalBasis`).

### 1.1 `laplacian_eq_zero_of_notMem_tsupport`, `tsupport_laplacian_subset`, `hasCompactSupport_laplacian`

- If `x ∉ tsupport f`, then `f =ᶠ[𝓝 x] 0` (`notMem_tsupport_iff_eventuallyEq`). Hence
  `Δ f x = Δ 0 x = 0` by `InnerProductSpace.laplacian_congr_nhds`. The Laplacian of `0` is `0` because
  `iteratedFDeriv ℝ 2 0 = 0`.
- So `support (Δ f) ⊆ tsupport f`, and `closure_minimal … (isClosed_tsupport f)` gives `tsupport (Δ f) ⊆ tsupport f`.
- For compact support use `HasCompactSupport.mono'` (or `IsCompact.of_isClosed_subset` applied to
  `tsupport (Δ f) ⊆ tsupport f`).

### 1.2 `contDiff_laplacian` (`C^{k+2} → C^k`)

Rewrite `Δ f = fun x ↦ ∑ i, iteratedFDeriv ℝ 2 f x ![b i, b i]`. Then:
- `ContDiff.sum`;
- each term is `(hf.iteratedFDeriv_right (i := 2) (m := k) le_rfl).continuousMultilinear_apply_const _`, using
  `ContDiff.iteratedFDeriv_right` and `ContDiff.continuousMultilinear_apply_const`.

The side condition is `(k : WithTop ℕ∞) + 2 ≤ k + 2`.

### 1.3 `continuousOn_laplacian`

- On the open set `U`, `iteratedFDerivWithin ℝ 2 f U = iteratedFDeriv ℝ 2 f` (`iteratedFDerivWithin_of_isOpen`).
- `hf.continuousOn_iteratedFDerivWithin (le_refl _) hU.uniqueDiffOn` gives continuity of the second derivative on `U`.
- Evaluation at the fixed vectors `![b i, b i]` is continuous linear, and the sum is continuous.

### 1.4 `laplacian_comp_sub_right`, `laplacian_comp_smul`, `laplacian_comp_sub_left` (no regularity needed)

**`laplacian_comp_sub_right`.** `iteratedFDeriv_comp_sub` gives
`iteratedFDeriv ℝ 2 (fun z ↦ f (z − x)) y = iteratedFDeriv ℝ 2 f (y − x)`. Sum over `b`.

**`laplacian_comp_smul`.**
- Case `c = 0`. The function is constant, so its second derivative vanishes: `iteratedFDeriv_const_of_ne`, or
  `contDiff_const.iteratedFDeriv…`. Both sides are `0`.
- Case `c ≠ 0`. Let `A := c • ContinuousLinearMap.id`, a `ContinuousLinearEquiv` (`ContinuousLinearEquiv.smulLeft`,
  or `(LinearEquiv.smulOfNeZero …).toContinuousLinearEquiv`).
  - `ContinuousLinearEquiv.iteratedFDerivWithin_comp_right` (with `s = univ`, no smoothness needed) gives
    `iteratedFDeriv ℝ 2 (f ∘ A) y = (iteratedFDeriv ℝ 2 f (A y)).compContinuousLinearMap (fun _ ↦ A)`.
  - Evaluated at `![e, e]`, this is `D²f(c y)(c e, c e) = c² D²f(c y)(e, e)` by multilinearity
    (`ContinuousMultilinearMap.map_smul` twice, or `map_smul_univ`).
  - Sum over `b`.

**`laplacian_comp_sub_left`.** Write `f (x − y) = h ((−1) • y)` with `h z := f (x + z)`.
- `laplacian_comp_smul` with `c = −1` gives `Δ (h ∘ (−1)•) y = (−1)² Δ h (−y)`.
- `iteratedFDeriv_comp_add_left` gives `Δ h z = Δ f (x + z)`.
- Hence `Δ (fun y ↦ f (x − y)) y = Δ f (x − y)`.

### 1.5 `laplacian_comp_normSq` (radial formula)

Set `t := ‖x‖²` and `F y := g (‖y‖²)`, where `g` is `C²` at `t`.
- `HasFDerivAt.norm_sq` and the chain rule give, for `y` near `x`: `fderiv ℝ F y v = g'(‖y‖²) · 2⟪y, v⟫`.
  Indeed `fderiv (‖·‖²) y = 2 • innerSL ℝ y`, by `hasStrictFDerivAt_norm_sq`.
- Hence `∂_v F = fun y ↦ 2 g'(‖y‖²) ⟪y, v⟫` near `x`, with `g' = deriv g`; this equality holds on a
  neighbourhood of `x` because `g` is differentiable near `t`.
- Differentiate again at `x` in direction `v`, using the product and chain rules: the derivative of `y ↦ ⟪y, v⟫`
  is `⟪·, v⟫`. This gives
  `fderiv (∂_v F) x v = 4 g''(t) ⟪x, v⟫² + 2 g'(t) ‖v‖²`, where `g'' = deriv (deriv g)` is differentiable at `t`
  because `g` is `C²` there.
- Sum over `v = b i`:
  - `∑ ⟪x, b i⟫² = ‖x‖²`, by `OrthonormalBasis.sum_inner_mul_inner b x x` and `real_inner_self_eq_norm_sq`;
  - `∑ ‖b i‖² = card (Fin n) = n`.
- The total is `4 t g''(t) + 2 n g'(t)`. Use (B) for `F`, which is `C²` at `x` by composition.

### 1.6 `laplacian_mul` (product rule)

- `∂_v (f g) = ∂_v f · g + f · ∂_v g` near `x`.
- Differentiating again gives `∂_v∂_v(fg)(x) = ∂²_v f g + 2 ∂_v f ∂_v g + f ∂²_v g`.
- Sum over `b`. The middle term is `2 ∑ i, fderiv f x (b i) * fderiv g x (b i) = 2 ⟪∇f x, ∇g x⟫`. This uses:
  - `fderiv f x w = ⟪gradient f x, w⟫`, which holds because `gradient f x = (toDual ℝ E).symm (fderiv ℝ f x)`;
    use `InnerProductSpace.toDual_symm_apply`;
  - `OrthonormalBasis.sum_inner_mul_inner`.

### 1.7 `integrable_mul_of_continuousOn`

This is the `E`-version of `OC.integrable_mul_of_tsupport_subset_real` (`OrtegaCerdaMultipliers/Potential/Fundamental.lean`,
line 382), with the same proof:
- `x ↦ f x * φ x` is continuous everywhere:
  - at `x ∈ U` by `ContinuousOn.continuousAt`;
  - at `x ∉ U` because `x ∉ tsupport φ`, so the product is eventually `0`.
- It has compact support, by `HasCompactSupport.mul_left`.
- Conclude with `Continuous.integrable_of_hasCompactSupport`.

### 1.8 `integral_mul_laplacian_eq` (Green's symmetric identity)

Hypotheses: `U` is open, `f` is `C²` on `U`, `Φ ∈ C²(E)` has compact support, and `tsupport Φ ⊆ U`.

Fix `v`. Apply Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` (volume is an add-Haar measure)
twice.

**Step 1.** `∫ f · ∂_v(∂_vΦ) = − ∫ ∂_v f · ∂_vΦ`. Use the Mathlib lemma with its `f := f` and `g := ∂_vΦ`.
Side conditions:
- *differentiability*:
  - `f` is differentiable at every point of `tsupport (∂_vΦ) ⊆ tsupport Φ ⊆ U` (open, `C²`);
  - `∂_vΦ` is differentiable everywhere, since `Φ` is `C²`;
- *integrability* of `∂_v f · ∂_vΦ`, `f · ∂_v∂_vΦ` and `f · ∂_vΦ`: use §1.7 with continuous functions on `U`
  (`∂_v f` and `f` are continuous on `U`) times continuous functions with compact support inside `U`
  (`∂_vΦ` and `∂_v∂_vΦ` are continuous, with `tsupport ⊆ tsupport Φ`).

**Step 2.** `∫ ∂_v f · ∂_vΦ = − ∫ ∂_v∂_v f · Φ`. Use the same lemma with `f := ∂_v f` and `g := Φ`.
Side conditions:
- `∂_v f` is differentiable on `U ⊇ tsupport Φ`;
- `Φ` is differentiable everywhere;
- the products are integrable as in Step 1.

**Conclusion.**
- `∫ f ∂_v∂_vΦ = ∫ ∂_v∂_v f Φ`.
- By (B), `ΔΦ x = ∑ i, ∂_{b i}∂_{b i}Φ x` for all `x`, and `Δ f x = ∑ i, ∂_{b i}∂_{b i} f x` for `x ∈ U`.
- For `x ∉ U`, `Φ x = 0`, so `Δ f x * Φ x = (∑ …) * Φ x = 0`.
- Sum over `i` (`integral_finset_sum`, each term integrable by Step 1).

### 1.9 `abs_sub_taylor_two_le` (Taylor, order 2)

Put `y := b − a`. For `t ∈ [0,1]`, `a + t • y ∈ segment ℝ a b ⊆ U`, and `U` is open, so `f` is `ContDiffAt ℝ 3`
there.

Mathlib's `map_add_eq_sum_add_integral_iteratedFDeriv` with `n := 2` gives
`f (a + y) = ∑_{k ≤ 2} (k!)⁻¹ D^k f(a)(y,…,y) + (2!)⁻¹ ∫₀¹ (1 − t)² D³f(a + t y)(y,y,y) dt`.

- The `k = 0` term is `f a` (`iteratedFDeriv_zero_apply`).
- The `k = 1` term is `fderiv ℝ f a y` (`iteratedFDeriv_one_apply`).
- The `k = 2` term is `2⁻¹ * iteratedFDeriv ℝ 2 f a (fun _ ↦ y)`.

The remainder is bounded by
`½ ∫₀¹ (1 − t)² ‖D³f(a + ty)‖ ‖y‖³ dt ≤ ½ · M ‖y‖³ · ∫₀¹ (1 − t)² dt = M ‖y‖³ / 6`
(`ContinuousMultilinearMap.le_opNorm`, `intervalIntegral.norm_integral_le_of_norm_le`, `∫₀¹ (1−t)² = 1/3`).
Also `a + y = b`.

---

## 2. `Radial.lean`

### 2.1 `sphereArea_pos`, `sphereArea_of_finrank_eq_two`, `volume_real_ball_eq`

**`sphereArea_pos`.**
- `0 < n` by `Module.finrank_pos`.
- `0 < volume (ball 0 1) < ∞` by `Metric.measure_ball_pos` and `measure_ball_lt_top`, so
  `0 < volume.real (ball 0 1)` (`ENNReal.toReal_pos`).

**`sphereArea_of_finrank_eq_two`.**
- `Nontrivial E` follows from `n = 2 > 0`.
- `InnerProductSpace.volume_ball_of_dim_even (k := 1)` gives `vol(ball 0 1) = ofReal 1 ^ 2 * ofReal (π¹/1!) = ofReal π`.
- So `σ₂ = 2 · π`.

**`volume_real_ball_eq`.**
- `Measure.addHaar_ball volume x hr`: `volume (ball x r) = ofReal (r ^ n) * volume (ball 0 1)`.
- Take `toReal`, and write `vol(ball 0 1) = σ_n / n` (`n ≠ 0`).

### 2.2 Polar coordinates

**`integral_comp_norm`.** This is Mathlib's `integral_fun_norm_addHaar volume f`, rewritten with `nsmul_eq_mul`,
`smul_eq_mul` and `sphereArea`.

**`lintegral_comp_norm`.** Repeat the proof of `integral_fun_norm_addHaar`
(`Mathlib/MeasureTheory/Constructions/HaarToSphere.lean`, l. 297) with `lintegral`:

1. `volume {0} = 0`, since `volume` has no atoms (`Nontrivial E`). So
   `∫⁻ x, f ‖x‖ = ∫⁻ x : ({0}ᶜ : Set E), f ‖x‖ ∂(volume.comap (↑))` (`lintegral_subtype_comap`,
   `Measure.restrict_compl_singleton`).
2. `(volume.measurePreserving_homeomorphUnitSphereProd).lintegral_comp_emb (Homeomorph.measurableEmbedding _)`
   transports this to `∫⁻ p, f p.2 ∂(volume.toSphere.prod (Measure.volumeIoiPow (n − 1)))`.
   Here `p.2 : Ioi 0` and the map sends `x` to `(x/‖x‖, ‖x‖)`.
3. `lintegral_prod` (for `f ∘ (↑) ∘ Prod.snd`, measurable by `hf`) and `lintegral_const` give
   `volume.toSphere univ * ∫⁻ r : Ioi 0, f r ∂(volumeIoiPow (n − 1))`.
4. `Measure.toSphere_apply_univ` gives `volume.toSphere univ = n * volume (ball 0 1) = ENNReal.ofReal (sphereArea E)`.
   This uses `ENNReal.ofReal_mul`, `ofReal_toReal` and `volume (ball 0 1) ≠ ∞`.
5. `Measure.volumeIoiPow (n−1) = (volume.comap (↑)).withDensity (fun r ↦ ofReal (r^(n−1)))`.
   `lintegral_withDensity_eq_lintegral_mul` (the density is measurable) and `lintegral_subtype_comap measurableSet_Ioi`
   give `∫⁻ r in Ioi 0, ofReal (r^(n−1)) * f r`.

**`lintegral_ball_comp_norm_sub`.**
- Write the set integral as `∫⁻ y, (ball x r).indicator (fun y ↦ f ‖x − y‖) y` (`lintegral_indicator measurableSet_ball`).
- Substitute `y ↦ x − y`, which is measure preserving (`lintegral_sub_left_eq_self`, or `measurePreserving_sub_left`).
  This gives `∫⁻ z, (Iio r).indicator f ‖z‖`, because `z ∈ ball 0 r ↔ ‖z‖ < r`.
- Apply `lintegral_comp_norm` with `g := (Iio r).indicator f`, which is measurable.
- On `Ioi 0`, `(Iio r).indicator f s · ofReal (s^(n−1))` is the indicator of `Ioo 0 r`, so the result is
  `∫⁻ s in Ioo 0 r, …` (`setLIntegral_indicator`, `Ioi_inter_Iio`).
- If `r ≤ 0`, both sides are `0`.

**`lintegral_compl_ball_comp_norm_sub`.**
- Same proof with `(Ici r).indicator f`.
- `Ioi 0 ∩ Ici r = Ici r` if `r > 0`, and `= Ioi 0` if `r = 0`. `Ici 0` and `Ioi 0` differ by the null set `{0}`
  (`Ioi_ae_eq_Ici`).
- This is where `hr : 0 ≤ r` is used.

### 2.3 Standard integrals

**`lintegral_ball_edist_rpow`** (`s < n`, `0 ≤ r`).
- `edist x y = ENNReal.ofReal ‖x − y‖` (`edist_dist`, `dist_eq_norm`), so the integrand is `f ‖x − y‖` with
  `f ρ = (ENNReal.ofReal ρ) ^ (−s)`. This `f` is measurable (`ENNReal.continuous_rpow_const.measurable.comp …`).
- `lintegral_ball_comp_norm_sub` gives `ofReal σ_n · ∫⁻_{Ioo 0 r} ofReal (ρ^{n−1}) (ofReal ρ)^{−s}`.
- For `ρ > 0` the integrand is `ofReal (ρ ^ (n − 1 − s))`:
  - `ENNReal.ofReal_rpow_of_pos`;
  - `ENNReal.ofReal_mul`;
  - `Real.rpow_natCast` and `Real.rpow_add` (`n − 1 − s > −1`).
- `ofReal_integral_eq_lintegral_ofReal` (integrable since the exponent `> −1`: `intervalIntegral.intervalIntegrable_rpow'`)
  and `integral_rpow` (with `−1 < n − 1 − s`) give `ofReal (r^{n−s}/(n − s))`.
  Pass from `Ioo` to `Ioc`/interval integral with `integral_Ioc_eq_integral_Ioo` and `intervalIntegral.integral_of_le`.
- Combine the two `ofReal`s (`ENNReal.ofReal_mul`, `sphereArea_pos.le`).

**`lintegral_compl_ball_edist_rpow`** (`s > n`, `r > 0`).
- Same as above with `lintegral_compl_ball_comp_norm_sub`.
- Then `integral_Ioi_rpow_of_lt (a := n − 1 − s < −1) (c := r)`:
  `∫_{Ioi r} t^{n−1−s} = −r^{n−s}/(n−s) = r^{n−s}/(s − n)`.
- `Ici r` versus `Ioi r` differ by a null set.

**`lintegral_ball_log_rpow`** (`p > −1`, `0 ≤ r`). If `r = 0` both sides are `0`. For `r > 0`:
- Polar coordinates give `ofReal σ_n ∫⁻_{Ioo 0 r} ofReal(ρ^{n−1}) ofReal(log(r/ρ))^p dρ`.
- Change variables with `φ(t) = r e^{−t}`, which maps `Ioi 0` bijectively onto `Ioo 0 r`, with `|φ'(t)| = r e^{−t}`
  (`lintegral_image_eq_lintegral_abs_deriv_mul` with `s = Ioi 0`, `HasDerivWithinAt` of `r * exp (−t)`, injectivity).
- Since `log(r/φ(t)) = t` and `φ(t)^{n−1} · r e^{−t} = rⁿ e^{−nt}`, we get `ofReal(rⁿ) ∫⁻_{Ioi 0} ofReal(t^p e^{−nt}) dt`.
- `Real.integral_rpow_mul_exp_neg_mul_Ioi (a := p + 1) (r := n)` (needs `0 < p + 1`, `0 < n`) gives
  `∫_{Ioi 0} t^{p} e^{−nt} = (1/n)^{p+1} Γ(p + 1)`. Convert with `ofReal_integral_eq_lintegral_ofReal`; the
  integrability is part of the same Gamma API (`Real.GammaIntegral_convergent` after scaling).
- Collect the constants: `σ_n Γ(p+1) n^{−(p+1)} rⁿ`.

**`locallyIntegrable_norm_rpow`** (`s < n`).
- By `lintegral_ball_edist_rpow` with `x = 0`: `∫⁻_{ball 0 k} ‖y‖ₑ^{−s} < ∞` for each `k`.
- `‖ ‖y‖^{−s} ‖ₑ = ofReal(‖y‖^{−s}) = edist 0 y ^ (−s)` for `y ≠ 0`, which holds a.e.
- Measurability: `(continuous_norm.measurable.pow_const _)`.
- So `IntegrableOn _ (ball 0 k)` for all `k`. Every compact set lies in some `ball 0 k`, which gives
  `LocallyIntegrable` (`locallyIntegrable_iff`, `IsCompact.isBounded.subset_ball`).

**`locallyIntegrable_log_norm`.**
- For `ρ > 0`: `|log ρ| ≤ ρ + 2 ρ^{−1/2}`.
  - If `ρ ≥ 1`: `0 ≤ log ρ ≤ ρ − 1` (`Real.log_le_sub_one_of_pos`).
  - If `ρ < 1`: `−log ρ = 2 log(ρ^{−1/2}) ≤ 2(ρ^{−1/2} − 1)`.
- At `ρ = 0` the left side is `0`.
- Hence `|log ‖y‖| ≤ ‖y‖ + 2‖y‖^{−1/2}`, and the right side is locally integrable: `continuous_norm` plus
  `locallyIntegrable_norm_rpow (s := 1/2)`, with `1/2 < 1 ≤ n`.
- Conclude with `LocallyIntegrable.mono` (or `Integrable.mono'` on each compact set), using the measurability of
  `log ∘ norm`.

---

## 3. `Mollifier.lean`

Notation: `c_E := (mollifierMass E)⁻¹`.

### 3.1 `radialCut` lemmas

`Real.smoothTransition` API: `contDiff`, `zero_of_nonpos`, `one_of_one_le`, `nonneg`, `le_one`, `lt_one_of_lt_one`,
`monotone`.

| lemma | proof |
|---|---|
| `contDiff_radialCut` | `contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))` |
| `radialCut_of_le` | `t ≤ 1/4` ⇒ `(4t−1)/3 ≤ 0` ⇒ `smoothTransition = 0` |
| `radialCut_of_ge` | `t ≥ 1` ⇒ `(4t−1)/3 ≥ 1` ⇒ `smoothTransition = 1` |
| `radialCut_nonneg` | `le_one` |
| `radialCut_le_one` | `nonneg` |
| `radialCut_pos` | `t < 1` ⇒ `(4t−1)/3 < 1` ⇒ `smoothTransition < 1` |
| `antitone_radialCut` | `smoothTransition` is monotone, composed with an increasing affine map, then `1 − ·` |

### 3.2 The mollifier

**`mollifierMass_pos`.**
- The integrand `x ↦ radialCut (‖x‖²)` is continuous, nonnegative, and supported in `closedBall 0 1`; hence it is
  integrable.
- Its support contains `ball 0 1`, which has positive measure (`Metric.measure_ball_pos`).
- Conclude with `integral_pos_iff_support_of_nonneg`. No `Nontrivial` is needed: for `E = {0}` the mass is `1`.

**Simple properties.**
- `contDiff_mollifierProfile` and `contDiff_mollifier`: compose with `contDiff_norm_sq ℝ`. This holds for every `R`.
- `mollifierProfile_nonneg`: `c_E > 0`, `(R^n)⁻¹ ≥ 0`, `radialCut ≥ 0`.
- `mollifierProfile_eq_zero`: `t/R² ≥ 1` (`le_div_iff₀`), then `radialCut_of_ge`.
- `mollifier_eq_zero`: `R ≤ ‖x‖` gives `R² ≤ ‖x‖²`.
- `mollifier_pos`: `‖x‖²/R² < 1`.
- `support_mollifier_subset` is the contrapositive of `mollifier_eq_zero`.
- `tsupport_mollifier_subset`: `closure_minimal` with `ball_subset_closedBall` and `isClosed_closedBall`.
- `hasCompactSupport_mollifier`: `HasCompactSupport.intro (isCompact_closedBall 0 R)`.
- `mollifier_neg`, `mollifier_sub_comm`: `norm_neg`, `norm_sub_rev`.
- `mollifier_eq_smul`: `‖R⁻¹ • x‖² = ‖x‖²/R²` (`norm_smul`, `abs_of_pos`), `1 ^ n = 1`, `1 ^ 2 = 1`.

**`integral_mollifier`.**
- By `mollifier_eq_smul`, `∫ η_R = (Rⁿ)⁻¹ ∫ η_1(R⁻¹ • x) dx`.
- `Measure.integral_comp_inv_smul volume (mollifier 1) R` gives `∫ η_1(R⁻¹ • x) dx = |R ^ n| ∫ η_1`.
- So `∫ η_R = ∫ η_1 = c_E · mollifierMass E = 1`.

**`mollifier_le`, `mollifier_eq_max`.**
- `radialCut ≤ 1`.
- `‖x‖ ≤ R/2` gives `‖x‖²/R² ≤ 1/4`, so `radialCut = 1`.

**`mollifier_le_div_volume`.**
- `Measure.addHaar_closedBall` gives `volume.real (closedBall 0 R) = Rⁿ · volume.real (ball 0 1)`.
- So the right-hand side equals `c_E · (Rⁿ)⁻¹`. Conclude with `mollifier_le`.

### 3.3 Mollification: integrability, congruence, bounds

**`integrable_mollifier_mul`.**
- `y ↦ mollifier R (x − y)` is continuous and bounded by `c_E R^{−n}`.
- It vanishes off `ball x R ⊆ closedBall x R`, so the integrand equals `η_R(x − y) · (closedBall x R).indicator u y`.
- `Integrable.bdd_mul` (bounded measurable times integrable), with
  `hu.integrable_indicator measurableSet_closedBall`.

**`mollify_congr_ae`.**
- The integrands agree a.e.:
  - on `closedBall x R` by `ae_restrict_iff' measurableSet_closedBall`;
  - off it the factor `η_R(x − y)` is `0`.
- Then `integral_congr_ae`.

**`enorm_mollify_le`.**
- If the integrand is not integrable, `mollify R u x = 0` and the claim is trivial.
- Otherwise, `enorm_integral_le_lintegral_enorm` gives `‖∫ g‖ₑ ≤ ∫⁻ ‖g‖ₑ`.
- Pointwise, `‖η_R(x−y) u y‖ₑ ≤ ofReal(c_E R^{−n}) · (ball x R).indicator (‖u ·‖ₑ) y`
  (`mollifier_le`, `mollifier_eq_zero` off the ball).
- Conclude with `lintegral_mono`, `lintegral_indicator measurableSet_ball`, `lintegral_const_mul'` (the constant is `≠ ∞`).

**`mollify_eq_convolution`.**
- `convolution_def` gives `(u ⋆[mul ℝ ℝ] η_R) x = ∫ t, u t * η_R (x − t)`.
- Then `mul_comm`. No change of variables is needed.

### 3.4 Convolution with a compactly supported kernel

Let `F_φ(x) := ∫ φ(x − y) u(y) dy = (u ⋆[mul ℝ ℝ] φ)(x)`, by `convolution_def` and `mul_comm`.

**`contDiff_integral_kernel_mul`.** `HasCompactSupport.contDiff_convolution_right (L := mul ℝ ℝ) hφc hu hφ`.

**`fderiv_integral_kernel_mul_apply`.**
- `HasCompactSupport.hasFDerivAt_convolution_right (mul ℝ ℝ) hφc hu hφ x` gives
  `HasFDerivAt F_φ ((u ⋆[(mul ℝ ℝ).precompR E] fderiv ℝ φ) x) x`.
- Then `convolution_precompR_apply hu (hφc.fderiv ℝ) (hφ.continuous_fderiv one_ne_zero) x v` gives
  `(u ⋆[…precompR] fderiv φ) x v = (u ⋆[mul] (fun a ↦ fderiv ℝ φ a v)) x`.
  Here `hφc.fderiv` is `HasCompactSupport.fderiv`.
- Unfold `convolution_def` and use `mul_comm`.

**`laplacian_integral_kernel_mul`.**
- For each `v`, by the previous lemma, `∂_v F_φ = F_{∂_vφ}` as functions (`funext`). This needs `φ ∈ C¹_c`.
- `∂_vφ` is `C¹` with compact support (`HasCompactSupport.fderiv_apply`, or `support ⊆ tsupport φ`).
- Apply the lemma again to `∂_vφ`: `fderiv (∂_v F_φ) x v = ∫ ∂_v∂_vφ(x − y) u y dy`.
- By (B) (§1) for `F_φ` (C² by `contDiff_integral_kernel_mul`) and for `φ`:
  `Δ F_φ x = ∑ i, ∫ ∂_{b i}∂_{b i}φ(x − y) u y`.
- Each term is integrable (continuous compactly supported kernel times `L¹_loc`; §3.3 applied to `u` on a closed
  ball containing `x − tsupport φ`).
- Exchange `∑` and `∫` (`integral_finset_sum`) and use (B) for `φ` to recover `Δφ(x − y)`.

**`contDiff_mollify`, `laplacian_mollify_of_locallyIntegrable`.** Special cases with `φ = η_R`
(`hasCompactSupport_mollifier hR`, `contDiff_mollifier`), via `mollify_eq_convolution`.

**`contDiffAt_mollify`, `laplacian_mollify`** (local versions; `Ω` open, `u ∈ L¹_loc(Ω)`, `B̄(x, R) ⊆ Ω`).
1. *Margin.* `(isCompact_closedBall x R).exists_cthickening_subset_open hΩ hx` gives `δ > 0` with
   `cthickening δ (closedBall x R) ⊆ Ω`, and `cthickening_closedBall` gives `= closedBall x (R + δ)`.
2. *Localisation.* Let `K := closedBall x (R + δ)` and `u' := K.indicator u`. Then:
   - `hu.integrableOn_compact_subset hK (isCompact_closedBall _ _)` gives `IntegrableOn u K`;
   - hence `u'` is integrable (`integrable_indicator_iff`) and so `LocallyIntegrable`.
3. *Equality near `x`.* For `x' ∈ ball x δ`, `closedBall x' R ⊆ K`, so
   `mollify R u x' = mollify R u' x'` (`mollify_congr_ae`; `u = u'` on `K`). Hence
   `mollify R u =ᶠ[𝓝 x] mollify R u'`.
4. *Conclusion.*
   - `contDiff_mollify` for `u'` and `ContDiffAt.congr_of_eventuallyEq`.
   - `laplacian_congr_nhds` and `laplacian_mollify_of_locallyIntegrable` for `u'`.
   - The two right-hand integrals agree because `Δη_R(x − y) = 0` for `y ∉ closedBall x R`
     (`tsupport_laplacian_subset`, `tsupport_mollifier_subset`), and on `closedBall x R` we have `u = u'`.

### 3.5 Lebesgue differentiation

**`ae_tendsto_mollify_of_locallyIntegrable`.** Copy `OC.ae_tendsto_integral_bumpKernel_mul`.
- Filter upwards in `(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hu`, with point `x`.
- `h₀.comp (Besicovitch.tendsto_filterAt volume x)` gives `⨍_{closedBall x r} ‖u − u x‖ → 0` as `r → 0⁺`.
- Apply `tendsto_integral_smul_of_tendsto_average_norm_sub (K := c_E · volume.real (ball 0 1))` with:
  - `a r := closedBall x r` and `g r y := mollifier r (x − y)`;
  - `f_int`: `hu.integrableOn_isCompact (isCompact_closedBall _ _)`;
  - `hg`: `∫ g r = 1` for `r > 0`. Use `integral_mollifier` and the translation invariance
    `integral_sub_left_eq_self`. The tendsto is eventually constant on `𝓝[>] 0`, via `self_mem_nhdsWithin`;
  - `g_supp`: `support (g r) ⊆ closedBall x r`, by `mollifier_eq_zero` and `dist_eq_norm`;
  - `g_bound`: `|g r y| ≤ K / volume.real (closedBall x r)`. This follows from `mollifier_nonneg`,
    `mollifier_le_div_volume`, and the translation invariance of `volume.real (closedBall · r)`
    (`Measure.addHaar_closedBall_center`).
- The conclusion is `∫ g r y • u y → u x`, which is `mollify r u x → u x` (`smul_eq_mul`).

**`ae_tendsto_mollify`** (`Ω` open, `u ∈ L¹_loc(Ω)`).
1. `LocallyIntegrableOn.exists_countable_integrableOn hu` gives a countable family `T` of open sets covering `Ω`
   with `IntegrableOn u (U ∩ Ω)` for `U ∈ T`. `E` is second countable.
2. For `U ∈ T`, `u_U := (U ∩ Ω).indicator u` is integrable (`U ∩ Ω` is open, hence measurable), so it is
   `LocallyIntegrable`.
3. `ae_all_iff` over the countable `T` gives: for a.e. `x`, `x` is a Lebesgue point of every `u_U`
   (`ae_tendsto_mollify_of_locallyIntegrable`).
4. Fix such an `x ∈ Ω` and pick `U ∈ T` with `x ∈ U`.
   - `U ∩ Ω` is an open neighbourhood of `x`, so `closedBall x r ⊆ U ∩ Ω` for small `r > 0`.
   - For those `r`, `mollify r u x = mollify r u_U x` (`mollify_congr_ae`), and `u x = u_U x`.
   - Conclude by `Tendsto.congr'` with `eventually_nhdsWithin_of_forall` and `Ioo_mem_nhdsGT`.

**`tendsto_mollify_of_continuousAt`** (continuity point; no a.e.). For `0 < r ≤ ρ`:
- `mollify r u x − u x = ∫ η_r(x − y)(u y − u x) dy`. This uses `∫ η_r(x − ·) = 1`, `integral_sub`,
  `integrable_mollifier_mul` (on `closedBall x r ⊆ closedBall x ρ`), and the integrability of `η_r(x − ·)`.
- Given `ε > 0`, continuity gives `δ` with `|u y − u x| ≤ ε` on `ball x δ`. For `r < min δ ρ`:
  `|mollify r u x − u x| ≤ ∫ η_r(x − y) ε dy = ε` (`norm_integral_le_of_norm_le`).
- Use `Metric.tendsto_nhdsWithin_nhds`.
- (Alternatively, use Mathlib's `convolution_tendsto_right` with the family `η_r`.)

### 3.6 `tendsto_mollify_atTop_of_memLp`

Let `p_r := p.toReal ∈ [1, ∞)`.
- *Case `p = 1`.* `|mollify R u x| ≤ ∫ η_R(x − y)|u y| ≤ c_E R^{−n} ‖u‖₁ → 0`.
  This uses `norm_integral_le_integral_norm`, `mollifier_le`, and `tendsto_inv_atTop_zero` / `tendsto_pow_atTop`
  with `n ≥ 1`.
- *Case `1 < p_r < ∞`.* Let `q` be the conjugate exponent. Work in `ℝ≥0∞`:
  - `‖mollify R u x‖ₑ ≤ ∫⁻ η_R(x − y) ‖u y‖ₑ`;
  - Hölder (`ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate …)`) bounds this by
    `(∫⁻ η_R(x−·)^q)^{1/q} (∫⁻ ‖u‖ₑ^p)^{1/p}`;
  - `∫⁻ η_R^q ≤ (sup η_R)^{q−1} ∫⁻ η_R = (c_E R^{−n})^{q−1}` (`integral_mollifier`, translation invariance);
  - so the first factor is `≤ (c_E R^{−n})^{(q−1)/q} = (c_E R^{−n})^{1/p_r} → 0`;
  - the second factor is finite (`MemLp`; `eLpNorm` versus `lintegral` via `eLpNorm_eq_lintegral_rpow_enorm`).
- In both cases `‖mollify R u x‖ₑ → 0` gives `mollify R u x → 0` (`ENNReal.tendsto_toReal`, or squeeze with norms).

---

## 4. `Fundamental.lean`: the radial ODE

### 4.1 `contDiff_radialAvg`

- `(t, σ) ↦ σ^(n−1) * p (t * σ²)` is `C^k` on `ℝ × ℝ`:
  `(contDiff_snd.pow _).mul (hp.comp (contDiff_fst.mul (contDiff_snd.pow 2)))`.
- Then `ContDiff.parametric_intervalIntegral` (with `μ = volume`, `a = 0`, `b = 1`) and `contDiff_const.mul`.

### 4.2 `radialAvg_ode`

Here `n > 0` and `p` is `C¹`. Write `h := radialAvg n p`.

1. **Derivative.** Apply `hasFDerivAt_integral_of_contDiffOn` (`ParametricIntervalIntegral.lean`, l. 142) to
   `f t σ := σ^(n−1) p(tσ²)`, which is `C¹` on `univ ×ˢ [[0,1]]`. This gives
   `h'(t) = ½ ∫₀¹ σ^{n−1} σ² p'(tσ²) dσ`.
   - `fderiv ℝ (fun t ↦ f t σ) t 1 = σ^{n−1} p'(tσ²) σ²` (`HasDerivAt.comp`, `hasDerivAt_mul_const`).
   - Alternatively use `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, with the bound
     `sup_{|s| ≤ |t|+1} |p'(s)|`, which is continuous on a compact set.
2. **Integration by parts.** On `[0,1]`, `d/dσ [p(tσ²)] = 2 σ t p'(tσ²)` and `d/dσ [σⁿ] = n σ^{n−1}`. Hence
   `4 t h'(t) = 2 ∫₀¹ σ^{n+1} t p'(tσ²) dσ = ∫₀¹ σⁿ · d/dσ[p(tσ²)] dσ`.
   - For the second equality use `σ^{n−1} · σ² = σ^{n+1}` and `σ^{n+1} · 2t = σⁿ · 2σt`; this needs `n ≥ 1`
     (`pow_succ`, `Nat.sub_add_cancel`).
   - `intervalIntegral.integral_mul_deriv_eq_deriv_mul` (with `u = σⁿ`, `v = p(tσ²)`) gives
     `= [σⁿ p(tσ²)]₀¹ − ∫₀¹ n σ^{n−1} p(tσ²) dσ = p(t) − 0 − 2n h(t)` (`zero_pow (n ≠ 0)`).
3. Hence `4 t h'(t) + 2 n h(t) = p(t)` for **every** `t ∈ ℝ`, including `t ≤ 0`. `deriv h t = h'(t)` by `HasDerivAt.deriv`.

### 4.3 `radialAvg_nonneg`, `radialAvg_eq_of_pos`

**`radialAvg_nonneg`.** `intervalIntegral.integral_nonneg zero_le_one`. For `σ ∈ [0,1]`, `σ^{n−1} ≥ 0` and `p ≥ 0`.

**`radialAvg_eq_of_pos`** (`t > 0`, `n > 0`; no regularity of `p` needed).
- Let `g s := s^{n−1} p(s²)` and `c := √t > 0`.
- Then `σ^{n−1} p(tσ²) = c^{−(n−1)} g(cσ)`, since `(cσ)^{n−1} = c^{n−1}σ^{n−1}` and `(cσ)² = tσ²`.
- `intervalIntegral.integral_comp_mul_left (hc : c ≠ 0)` gives `∫₀¹ g(cσ) dσ = c⁻¹ ∫₀^{c} g`.
- So `radialAvg n p t = ½ c^{−(n−1)} c^{−1} ∫₀^c g = ½ (cⁿ)⁻¹ ∫₀^{√t} g`.

---

## 5. `Fundamental.lean`: `Γ`

Write `G := fundProfile E`, so that `Γ = G ∘ ‖·‖²`.

| lemma | proof |
|---|---|
| `fundSol_eq_fundProfile` | `n = 2`: `log(‖x‖²)/(2σ) = 2 log‖x‖/(2σ)` (`Real.log_pow`; at `x = 0` both are `0`). `n ≠ 2`: `(‖x‖²)^{1−n/2} = ‖x‖^{2−n}` (`Real.rpow_natCast`, `← Real.rpow_mul (norm_nonneg _)`). At `x = 0` both are `0` because the exponents are `≠ 0` (`Real.zero_rpow`). |
| `hasDerivAt_fundProfile` (`t > 0`) | `n = 2`: `Real.hasDerivAt_log`, so `G' = 1/(2σ t) = (2σ)⁻¹ t^{−1}`. `n ≠ 2`: `Real.hasDerivAt_rpow_const (Or.inl ht.ne')`, so `G' = −(1 − n/2) t^{−n/2}/((n−2)σ) = t^{−n/2}/(2σ)` (cancel `n − 2 ≠ 0`). If `σ = 0`, both sides are `0` (`div_zero`); no case split is needed beyond `field_simp`. |
| `fundSol_of_finrank_eq_two` | unfold, `sphereArea_of_finrank_eq_two` |
| `fundSol_neg`, `fundSol_sub_comm` | `norm_neg`, `norm_sub_rev` |
| `fundSol_smul_of_ne_two` | `‖c • x‖ = c‖x‖` (`norm_smul`, `abs_of_pos`), `Real.mul_rpow` (both nonnegative) |
| `fundSol_smul_of_eq_two` | `Real.log_mul (hc.ne') (norm_ne_zero_iff.2 hx)`, `σ₂ = 2π` |
| `contDiffOn_fundSol` | `fundSol = G ∘ ‖·‖²`, `G` smooth on `Ioi 0` (`Real.contDiffOn_log`, or `Real.contDiffAt_rpow_const_of_ne`), `‖x‖² ∈ Ioi 0` for `x ≠ 0`; `ContDiffAt.comp`, then `contDiffOn` on the open set `{0}ᶜ` from `contDiffAt` |
| `laplacian_fundSol` (`x ≠ 0`) | see below |
| `harmonicOnNhd_fundSol` | for `x ≠ 0`: `ContDiffAt ℝ 2` (from `contDiffOn_fundSol` on an open set) and `Δ fundSol = 0` on the neighbourhood `{0}ᶜ` (`laplacian_fundSol`, `isOpen_compl_singleton.mem_nhds`) |
| `locallyIntegrable_fundSol` | `n = 2`: `locallyIntegrable_log_norm.div_const`. `n ≠ 2`: `−(c) · ‖x‖^{−(n−2)}`, with `n − 2 < n`, by `locallyIntegrable_norm_rpow` and `LocallyIntegrable.const_mul` / `.neg`. |
| `norm_fderiv_fundSol` | see below |

**`laplacian_fundSol`** (`x ≠ 0`).
- Apply `laplacian_comp_normSq` with `g = G`, which is `C^∞` at `t = ‖x‖² > 0`.
- On the neighbourhood `Ioi 0` of `t`, `deriv G = fun s ↦ (2σ)⁻¹ s^{−n/2}` (`hasDerivAt_fundProfile`). Hence
  `deriv (deriv G) t = (2σ)⁻¹ (−n/2) t^{−n/2−1}` (`Filter.EventuallyEq.deriv_eq`, `Real.hasDerivAt_rpow_const`).
- So `4t G'' + 2n G' = (2σ)⁻¹ t^{−n/2} (−2n + 2n) = 0`, using `t · t^{−n/2−1} = t^{−n/2}` (`Real.rpow_add`).

**`norm_fderiv_fundSol`** (`x ≠ 0`).
- The chain rule (`HasDerivAt.comp_hasFDerivAt` with `HasFDerivAt.norm_sq`) gives
  `fderiv fundSol x = (G'(‖x‖²) · 2) • innerSL ℝ x`.
- `‖innerSL ℝ x‖ = ‖x‖` (`innerSL_apply_norm`) and `G' = (2σ)⁻¹ ‖x‖^{−n} > 0` give
  `‖DΓ(x)‖ = σ⁻¹ ‖x‖^{1−n}` (`Real.rpow_natCast`, `Real.rpow_add`).

### 5.1 `exists_norm_iteratedFDeriv_fundSol_le` (`k ≥ 1`)

1. **Homogeneity.** For `c > 0` and `y ≠ 0`: `fundSol (c • y) = c^{a} fundSol y + β`, with
   - `a = 2 − n` and `β = 0` if `n ≠ 2` (`fundSol_smul_of_ne_two`);
   - `a = 0` and `β = log c/(2π)` if `n = 2` (`fundSol_smul_of_eq_two`).

   This holds on the open set `{0}ᶜ`. Since `k ≥ 1`, the constant `β` disappears in the `k`-th derivative
   (`Filter.EventuallyEq.iteratedFDeriv`, `iteratedFDeriv_add_apply`, `iteratedFDeriv_const_of_ne`, `iteratedFDeriv_const_smul_apply`).
   Hence `iteratedFDeriv ℝ k (fundSol ∘ (c • ·)) y = c^a iteratedFDeriv ℝ k fundSol y`.
2. **Chain rule for the linear map `A = c • id`.** `ContinuousLinearMap.iteratedFDeriv_comp_right`, valid on the
   open set where `fundSol` is smooth: work with `iteratedFDerivWithin` on `{0}ᶜ`, or use
   `ContinuousLinearEquiv.iteratedFDerivWithin_comp_right`. It gives
   `iteratedFDeriv ℝ k (fundSol ∘ A) y = (iteratedFDeriv ℝ k fundSol (c y)).compContinuousLinearMap (fun _ ↦ A)`,
   and this equals `c^k • iteratedFDeriv ℝ k fundSol (c y)`
   (`ContinuousMultilinearMap.compContinuousLinearMap` of a scalar map; `map_smul_univ`).
3. Hence `‖D^kΓ(c y)‖ = c^{a−k} ‖D^kΓ(y)‖ = c^{2−n−k} ‖D^kΓ(y)‖`. In both cases `a = 2 − n` for this purpose:
   for `n = 2`, `a = 0 = 2 − n`.
4. **Compactness.** `y ↦ ‖iteratedFDeriv ℝ k fundSol y‖` is continuous on `{0}ᶜ`
   (`contDiffOn_fundSol.continuousOn_iteratedFDerivWithin` on an open set, which equals `iteratedFDeriv`).
   It is therefore bounded on the compact `sphere 0 1 ⊆ {0}ᶜ` by some `C`
   (`IsCompact.exists_bound_of_continuousOn`, `isCompact_sphere`).
5. For `x ≠ 0`, write `x = ‖x‖ • (‖x‖⁻¹ • x)`. Then `‖D^kΓ(x)‖ = ‖x‖^{2−n−k} ‖D^kΓ(x/‖x‖)‖ ≤ C ‖x‖^{2−n−k}`.

---

## 6. `Fundamental.lean`: ball masses and `Γ_ε`

Write `m_ε(s) := ∫_{B(0,s)} η_ε`, `F_ε := radialAvg n h_ε` and `h_ε := mollifierProfile E ε`, so that
`η_ε = h_ε(‖·‖²)`.

### 6.1 Ball masses

**`integral_ball_mollifier_scale`.**
- `mollifier_eq_smul`: `η_ε(x) = ε^{−n} η_1(ε⁻¹x)`.
- Also `x ∈ ball 0 (εr) ↔ ε⁻¹ • x ∈ ball 0 r` (`norm_smul`).
- Write the set integral as `∫ (ball 0 r).indicator η_1 (ε⁻¹ • x) · ε^{−n}` and apply
  `Measure.integral_comp_inv_smul`, which gives `|εⁿ| ∫ (ball 0 r).indicator η_1`.

**`integral_ball_mollifier_nonneg`.** `setIntegral_nonneg measurableSet_ball` with `mollifier_nonneg`.

**`integral_ball_mollifier_le_one`.** `setIntegral_le_integral` (integrable, nonnegative) and `integral_mollifier`.

**`integral_ball_mollifier_of_le`.** `setIntegral_eq_integral_of_forall_compl_eq_zero`: outside `ball 0 r ⊇ ball 0 ε`,
`η_ε = 0`.

**`integral_ball_mollifier_antitone`.**
- If `r ≤ 0`, both balls are empty.
- Otherwise `m_{ε'}(r) = m_1(r/ε')` and `m_ε(r) = m_1(r/ε)` (scale lemma with `r = ε' · (r/ε')`).
- Since `r/ε' ≤ r/ε`, `setIntegral_mono_set` (nonnegative integrand, `ball_subset_ball`) gives the inequality.

**`integral_ball_mollifier_one_lt_one`** (`Nontrivial E`, `τ < 1`).
- Let `τ₀ := max τ 0` and `A := {x | τ₀ < ‖x‖ < 1}`.
- `A` is open and nonempty: `NormedSpace.sphere_nonempty` gives a point of norm `(τ₀+1)/2`. So `volume A > 0`
  (`IsOpen.measure_pos`).
- `η_1 > 0` on `A` (`mollifier_pos`).
- `1 − m_1(τ) = ∫_{(ball 0 τ)ᶜ} η_1 ≥ ∫_A η_1 > 0` (`integral_add_compl`, `setIntegral_mono_set`,
  `setIntegral_pos_iff_support_of_nonneg_ae`).

**`radialAvg_mollifierProfile_eq`** (`t > 0`).
- `radialAvg_eq_of_pos` gives `F_ε(t) = ½ (√tⁿ)⁻¹ ∫₀^{√t} s^{n−1} h_ε(s²) ds`.
- By polar coordinates, `m_ε(√t) = σ_n ∫₀^{√t} s^{n−1} h_ε(s²) ds`. Apply `integral_comp_norm` to
  `(Iio √t).indicator (fun s ↦ h_ε (s²))`, then `setIntegral_indicator`, `Ioi ∩ Iio = Ioo`,
  `integral_Ioc_eq_integral_Ioo`, `intervalIntegral.integral_of_le`.
- Since `σ_n > 0` and `√tⁿ = t^{n/2}` (`Real.sqrt_eq_rpow`, `← Real.rpow_natCast`, `← Real.rpow_mul`), we get
  `F_ε(t) = (2σ)⁻¹ t^{−n/2} m_ε(√t)`.

  A consequence used below: `F_ε(t) = G'(t) (1 − (1 − m_ε(√t)))`. In particular `0 ≤ F_ε ≤ G'` on `t > 0`, and
  `F_ε = G'` for `t ≥ ε²`.

### 6.2 `Γ_ε`

**`contDiff_fundSolRegProfile`.**
- `fundSolRegProfile E ε t = G(ε²) + ∫_{ε²}^{t} F_ε` (`intervalIntegral.integral_symm`).
- `F_ε` is smooth (`contDiff_radialAvg`, `contDiff_mollifierProfile`).
- The primitive of a smooth function is smooth: copy `OC.contDiff_integral_of_contDiff`
  (`contDiff_infty_iff_deriv`, `Continuous.integral_hasStrictDerivAt`, `Continuous.deriv_integral`). Then
  `contDiff_const.add`.

**`deriv_fundSolRegProfile`.** `intervalIntegral.deriv_integral_left` (or the symm form above) with `F_ε` continuous
gives `deriv (t ↦ −∫_t^{ε²} F_ε) = F_ε`.

**`contDiff_fundSolReg`.** Composition with `contDiff_norm_sq ℝ`.

**`laplacian_fundSolReg`** (`Nontrivial`, any `ε`).
- `laplacian_comp_normSq` with `g = fundSolRegProfile E ε` gives `Δ Γ_ε x = 4t (deriv (deriv G_ε)) t + 2n (deriv G_ε) t`.
- `deriv G_ε = F_ε` as functions (`funext deriv_fundSolRegProfile`).
- `radialAvg_ode` (with `n > 0` from `Module.finrank_pos`, and `p = h_ε` `C¹`) gives `= h_ε(t) = mollifier ε x`.

**`fundSolReg_neg`.** `norm_neg`.

**`fundSolReg_sub_fundSol_eq`** (master formula; `ε > 0`, `x ≠ 0`). Let `t = ‖x‖² > 0` and `b = ε² > 0`.
1. `Γ(x) = G(t)` (`fundSol_eq_fundProfile`). By the FTC on `[[t, b]] ⊆ Ioi 0`
   (`intervalIntegral.integral_eq_sub_of_hasDerivAt`, `hasDerivAt_fundProfile`; `G'` is continuous on `Ioi 0`),
   `G(b) − G(t) = ∫_t^b G'`.
2. Hence `Γ_ε(x) − Γ(x) = ∫_t^b (G' − F_ε)`.
3. On `[[t, b]]`, `G'(τ) − F_ε(τ) = (2σ)⁻¹ τ^{−n/2} (1 − m_ε(√τ))` (`radialAvg_mollifierProfile_eq`,
   `intervalIntegral.integral_congr`).
4. Substitute `τ = s²`, `s ∈ [[‖x‖, ε]]`, with `intervalIntegral.integral_comp_mul_deriv` (`f s = s²`, `f' s = 2s`;
   the integrand is continuous on `[[t,b]]`, since `m_ε(√τ) = 2σ τ^{n/2} F_ε(τ)` is continuous for `τ > 0`). For
   `s > 0`, `(2σ)⁻¹ (s²)^{−n/2} (1 − m_ε(s)) · 2s = σ⁻¹ s^{1−n} (1 − m_ε(s))`.
5. This gives the formula. It holds for both orders of `‖x‖` and `ε`.

**`fundSolReg_eq_fundSol`** (`‖x‖ ≥ ε`). On `[[‖x‖, ε]] = [ε, ‖x‖]`, `m_ε = 1` (`integral_ball_mollifier_of_le`).
So the integrand vanishes (`intervalIntegral.integral_congr`, `integral_zero`).

**`fundSol_le_fundSolReg`** (`x ≠ 0`).
- If `‖x‖ ≤ ε`: the integrand `s^{1−n}(1 − m_ε(s))` is `≥ 0` on `[‖x‖, ε]` (`Real.rpow_nonneg`,
  `integral_ball_mollifier_le_one`), and `intervalIntegral.integral_nonneg`.
- Otherwise use `fundSolReg_eq_fundSol`.

**`fundSolReg_le`** (`‖x‖ ≤ ε`).
- `t = ‖x‖² ≤ ε²` and `F_ε ≥ 0` (`radialAvg_nonneg`, `mollifierProfile_nonneg`).
- So `∫_t^{ε²} F_ε ≥ 0` and `G_ε(t) ≤ G(ε²)`.

**`fundSolReg_mono`** (`0 < ε ≤ ε'`). Set `f_ε(s) := s^{1−n}(1 − m_ε(s))`. On `s > 0`:
- `f_ε ≥ 0`, `f_ε = 0` for `s ≥ ε`, and `f_ε ≤ f_{ε'}` (`integral_ball_mollifier_antitone`).

*Case `x ≠ 0`, `s₀ = ‖x‖`.*
- If `s₀ > ε'`, both differences vanish.
- Otherwise `∫_{s₀}^{ε} f_ε = ∫_{s₀}^{ε'} f_ε`. If `s₀ ≤ ε`, use `intervalIntegral.integral_add_adjacent_intervals`
  and `f_ε = 0` on `[ε, ε']`. If `s₀ > ε`, the left side is `0`, and so is `∫_{s₀}^{ε'} f_ε`.
- Then `∫_{s₀}^{ε'} f_ε ≤ ∫_{s₀}^{ε'} f_{ε'}` (`intervalIntegral.integral_mono_on`; continuity of `f` on
  `[s₀, ε']` gives integrability).
- So `Γ_ε(x) − Γ(x) ≤ Γ_{ε'}(x) − Γ(x)`.

*Case `x = 0`.* `Γ_ε` and `Γ_{ε'}` are continuous. Take `y_k = k⁻¹ • e → 0`, where `e` is a unit vector
(`Nontrivial`). The inequality holds at every `y_k ≠ 0`, so it passes to the limit (`le_of_tendsto_of_tendsto'`).

**`fundSolReg_sub_fundSol_smul`.**
- In the master formula for `Γ_ε` at `x`, substitute `s = ε σ` (`intervalIntegral.integral_comp_mul_left`).
- `m_ε(εσ) = m_1(σ)` (`integral_ball_mollifier_scale`) and `(εσ)^{1−n} = ε^{1−n} σ^{1−n}` (`Real.mul_rpow`).
  The Jacobian factor `ε` gives `ε^{2−n}`.
- Compare with the master formula for `Γ_1` at `ε⁻¹ • x` (`‖ε⁻¹ • x‖ = ‖x‖/ε`).

**`integral_abs_fundSolReg_sub_fundSol_le`.**
1. Pointwise bound. For `x ≠ 0`, `0 ≤ Γ_ε(x) − Γ(x) ≤ (ball 0 ε).indicator (fun x ↦ G(ε²) − Γ(x)) x`. This uses
   `fundSol_le_fundSolReg`, `fundSolReg_le` and `fundSolReg_eq_fundSol` (on `‖x‖ ≥ ε` the difference is `0`).
   The point `x = 0` is null.
2. `∫_{B(0,ε)} (G(ε²) − Γ) = ε²/(2n)`, computed from the standard integrals:
   - `n ≠ 2`: `G(ε²) − Γ(x) = c(‖x‖^{2−n} − ε^{2−n})` with `c = 1/((n−2)σ)`. Use
     `∫_{B(0,ε)} ‖x‖^{2−n} = σε²/2` (`lintegral_ball_edist_rpow`, `s = n − 2`) and
     `∫_{B(0,ε)} ε^{2−n} = ε^{2−n} σεⁿ/n` (`volume_real_ball_eq`). The result is `c σ ε²(1/2 − 1/n) = ε²/(2n)`.
     For `n = 1`, `c < 0` and `‖x‖ − ε ≤ 0`, consistently.
   - `n = 2`: `G(ε²) − Γ(x) = (2π)⁻¹ log(ε/‖x‖)`, and `lintegral_ball_log_rpow (p = 1)` gives
     `2π Γ(2) ε²/4`. The result is `ε²/4 = ε²/(2n)`.
3. `integral_mono_of_nonneg` (the bound is integrable) and `ε²/(2n) ≤ ε²`. If `|Γ_ε − Γ|` were not integrable the
   left side would be `0`; it is integrable anyway, by the bound.

## 7. `Fundamental.lean`: the representation formula

**`integral_fundSolReg_mul_laplacian`** (any `ε`).
- Apply `integral_mul_laplacian_eq` with `U = univ`, `f := fun y ↦ Γ_ε(x − y)` (`C^∞`) and `Φ`. This gives
  `∫ Γ_ε(x − y) ΔΦ(y) dy = ∫ Δ_y[Γ_ε(x − y)] Φ(y) dy`.
- `laplacian_comp_sub_left` and `laplacian_fundSolReg` give `Δ_y[Γ_ε(x − y)] = η_ε(x − y)`.
- The right side is then `mollify ε Φ x`.

**`integral_fundSol_mul_laplacian`.**
1. `M := sup |ΔΦ| < ∞`: `ΔΦ` is continuous with compact support (`Continuous.bounded_above_of_compact_support`,
   §1.1–1.3).
2. For `ε > 0`, `|∫ Γ(x − y) ΔΦ(y) dy − mollify ε Φ x| = |∫ (Γ − Γ_ε)(x − y) ΔΦ(y) dy| ≤ M ∫|Γ_ε − Γ| ≤ M ε²`.
   - Use `integral_sub`. Integrability: `Γ(x − ·)` and `Γ_ε(x − ·)` are locally integrable
     (`locallyIntegrable_fundSol.comp_sub_left`, continuity), times the continuous compactly supported `ΔΦ`
     (`LocallyIntegrable.integrable_smul_right_of_hasCompactSupport`, or §1.7 on `U = univ` for `Γ_ε`).
   - Then `norm_integral_le_of_norm_le`, the substitution `z = x − y` (`integral_sub_left_eq_self`), and
     `integral_abs_fundSolReg_sub_fundSol_le`.
3. `mollify ε Φ x → Φ x` as `ε → 0⁺`, by `tendsto_mollify_of_continuousAt` with `ρ = 1` (`Φ` is continuous, hence
   integrable on `closedBall x 1`).
4. So `mollify ε Φ x → ∫ Γ(x − y) ΔΦ(y) dy` as well (`M ε² → 0`), and `tendsto_nhds_unique` gives the formula.

---

## 8. Lean statements (verbatim from the scaffold)

<!-- LEAN-STATEMENTS -->

---

## 9. NOTEBOOK candidates

**N1-1 (= E-19 of `fixed/SOURCE_DIFFERENCES.md`; D).** Sign of `c₂`. We fix `Γ = fundSol` with the §3.4 convention
(p. 578, l. 397–401): `Φ = ∫ G ΔΦ`, so `c₂ = +1/2π` and `c_n = −1/((n−2)σ_n)`.
- The Green functions of §2 (p. 572: `G_R ≤ 0`, `u = h_R + ∫ G_R dμ`) use the opposite sign for `n = 2`.
- §3.3 (p. 576: `(1/σ_n r^{n−1}) ∫_{|x−y|=r} u dσ − u(x) = ∫ G_r dμ`) uses the positive Green function
  `G_r = |x−y|^{2−n}/((n−2)σ_n) − r^{2−n}/((n−2)σ_n)`.
- All three are internally consistent. The formalization never uses Green functions of balls except in M10.

**N1-2 (D, route).** README §2.7: the fundamental solution is obtained from smooth radial regularizations `Γ_ε`
(`ΔΓ_ε = η_ε`, the radial ODE in `t = ‖x‖²`). The representation formula is obtained from Green's identity and
`‖Γ_ε − Γ‖₁ ≤ ε²`, instead of Green's theorem on `E ∖ B(x, ε)`. No surface measure on spheres is needed.

**N1-3 (D).** The mollifier is our own radial profile, not Mathlib's `ContDiffBump`. `ContDiffBump` is defined
through `Nonempty.some` and is therefore not provably radial.

**N1-4 (checked, no error).** p. 576–577:
- the averaged mean-value formulas for `n ≥ 3` and `n = 2`;
- the claim that `1 + (n/2 − 1)xⁿ − (n/2)x^{n−2}` and `log(1/x) + ½(x² − 1)` are positive and decreasing on `(0,1)`.

Recomputed:
- with `ρ = |x − y|`, `(n/R^n) ∫₀^R r^{n−1} G_r dr = (1/((n−2)σ_n)) ρ^{2−n} [1 − (ρ/R)^n (1 − n/2) − (n/2)(ρ/R)^{n−2}]`;
- the derivative of `f(x) = 1 + (n/2−1)xⁿ − (n/2)x^{n−2}` is `(n/2)(n−2)(x^{n−1} − x^{n−3}) < 0` on `(0,1)`, with `f(1) = 0`;
- for `n = 2`, `(1/πR²) ∫₀^R 2πr · (1/2π) log(r/ρ) dr`, over `ρ < r`, equals `(1/2π)(log(R/ρ) + ½(ρ²/R² − 1))`.

The formalization uses the smooth analogue `Γ_R − Γ` instead (M02).

**N1-5 (T, p. 580, l. 512–515).** "A computation in polar coordinates as in the previous section" (E-23): no such
computation appears earlier. The computation is `lintegral_ball_log_rpow`:
`∫_{B(y,r)} (log(r/|x−y|))^p dA(x) = 2π Γ(p+1) 2^{−p−1} r²`, which is `≃ δ(y)²` for `r = εδ(y)`.

## 10. Requests

- **README owner.** The M01 file list in README §3 should read `Foundations/Calculus.lean`, `Foundations/Radial.lean`,
  `Foundations/Mollifier.lean`, `Foundations/Fundamental.lean`.
- **Root file.** `BrunaOrtegaCerda.lean` should import `BrunaOrtegaCerda.Foundations.Fundamental` (it imports the
  other three). This file is not owned by this module.
- None to other modules.
