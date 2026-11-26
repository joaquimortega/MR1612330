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

All four files are Lean `module`s (`public import`, `@[expose] public noncomputable section`) importing only
Mathlib and `BrunaOrtegaCerda.Basic` (hence `Defs`), so that both module and plain files can import them
(README §2.9).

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
| `laplacian_comp_sub_left/right`, `laplacian_comp_smul`, `laplacian_comp_normSq`, `laplacian_mul` | M02, M08, M09 (`Δ[Φ((x−y)/τδ(y)) K(x,y)]`), M10 (Kelvin); `laplacian_mul` also M12, M13 (`laplacian_mul hf hg`, gradient form; replaces the deleted `BrOC.Disc.laplacian_mul`) |
| `laplacian_eq_zero_of_notMem_tsupport`, `tsupport_laplacian_subset`, `hasCompactSupport_laplacian`, `contDiff_laplacian`, `continuousOn_laplacian` | everyone |
| `integral_mul_laplacian_eq` (Green's identity), `integrable_mul_of_continuousOn` | M02, M08, M10 |
| `abs_sub_taylor_two_le` | M08 (the Taylor polynomial `h_x` of §3.4) |
| `iteratedFDeriv_two_apply_same`, `laplacian_eq_sum_fderiv_fderiv`, `integral_mul_fderiv_fderiv_eq` | helpers (second directional derivatives, one-direction Green); M08, M10 |
| `mollifier`, `mollify` and their API (`integral_mollifier`, `mollifier_le`, `mollifier_eq_max`, `enorm_mollify_le`, `ae_tendsto_mollify`, `tendsto_mollify_of_continuousAt`, `contDiffAt_mollify`, `laplacian_mollify`, `mollify_congr_ae`, `tendsto_mollify_atTop_of_memLp`) | M02, M07, M10, M11 |
| `contDiff_integral_kernel_mul`, `fderiv_integral_kernel_mul_apply`, `laplacian_integral_kernel_mul` | M02, M09 |
| `fundSol` (`Γ`), `fundSol_of_finrank_eq_two`, `fundSol_neg`, `fundSol_sub_comm`, `fundSol_smul_of_ne_two`, `fundSol_smul_of_eq_two`, `contDiffOn_fundSol`, `laplacian_fundSol`, `harmonicOnNhd_fundSol`, `locallyIntegrable_fundSol`, `norm_fderiv_fundSol` | M08, M09, M10, M11 |
| `exists_norm_iteratedFDeriv_fundSol_le` (`‖D^kΓ(x)‖ ≤ C_k ‖x‖^{2−n−k}`), `norm_iteratedFDeriv_fundSol_smul` (homogeneity) | M08, M10 |
| `integral_fundSol_mul_laplacian` (`Φ(x) = ∫ Γ(x − y) ΔΦ(y) dy`) | M08, M09, M10, M11 |
| `fundSolReg` (`Γ_ε`) and its API (`laplacian_fundSolReg`, `fundSolReg_eq_fundSol`, `fundSol_le_fundSolReg`, `fundSolReg_le` (no hypothesis on `ε`), `fundSolReg_mono`, `fundSolReg_sub_fundSol_eq`, `fundSolReg_sub_fundSol_smul`, `integrable_fundSolReg_sub_fundSol` (added, rv1 F4)) | M02 (radial test functions), M11 |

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

In the scaffold:
- (B) is the helper `iteratedFDeriv_two_apply_same`. It is stated for `E` a normed space, in the last section of
  `Calculus.lean`.
- Its consequence is `laplacian_eq_sum_fderiv_fderiv`, stated for any orthonormal basis.
- Both are used in §§1.5, 1.6, 1.8 and 3.4.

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
- each term is `(ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b i]).contDiff.comp
  (hf.iteratedFDeriv_right (i := 2) (m := k) le_rfl)`: `ContDiff.iteratedFDeriv_right`, then evaluation at
  fixed vectors, a continuous linear map (`ContinuousMultilinearMap.apply`, `ContinuousLinearMap.contDiff`).
  (`ContDiff.continuousMultilinear_apply_const` does not exist; the `apply_const` lemmas exist only for
  `HasFDerivAt`/`Differentiable…`, rv1 F5.)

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
    (`ContinuousMultilinearMap.map_smul_univ`).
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

Steps 1–2 together are the helper `integral_mul_fderiv_fderiv_eq` (one direction `v`).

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
- Sum over `i` (`integral_finsetSum`, each term integrable by Step 1).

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
   `MeasureTheory.restrict_compl_singleton`).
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
- Exchange `∑` and `∫` (`integral_finsetSum`) and use (B) for `φ` to recover `Δφ(x − y)`.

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
  - the second factor is finite (`MemLp`; `eLpNorm` versus `lintegral` via `eLpNorm_eq_lintegral_rpow_eNorm_toReal`).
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
| `locallyIntegrable_fundSol` | `n = 2`: `fundSol = (sphereArea E)⁻¹ • (Real.log ‖·‖)` (`funext`, `div_eq_inv_mul`, `smul_eq_mul`), so `locallyIntegrable_log_norm.smul (sphereArea E)⁻¹`. `n ≠ 2`: `fundSol = (−c) • ‖·‖^{−(n−2)}` with `c = ((n−2)σ)⁻¹` and `n − 2 < n`, so `(locallyIntegrable_norm_rpow _).smul (−c)` (`LocallyIntegrable.smul`; there is no `LocallyIntegrable.const_mul` or `.div_const`, rv1 F5). |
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
2. **Chain rule for the linear map `A = c • id`.** Use `ContinuousLinearEquiv.iteratedFDerivWithin_comp_right`
   (with `s = univ`; it needs no smoothness of `fundSol`). `ContinuousLinearMap.iteratedFDeriv_comp_right` needs
   global `ContDiff`, which `fundSol` does not have (rv1 F5). It gives
   `iteratedFDeriv ℝ k (fundSol ∘ A) y = (iteratedFDeriv ℝ k fundSol (c y)).compContinuousLinearMap (fun _ ↦ A)`,
   and this equals `c^k • iteratedFDeriv ℝ k fundSol (c y)`
   (`ContinuousMultilinearMap.compContinuousLinearMap` of a scalar map; `map_smul_univ`).
3. Hence `‖D^kΓ(c y)‖ = c^{a−k} ‖D^kΓ(y)‖ = c^{2−n−k} ‖D^kΓ(y)‖`. In both cases `a = 2 − n` for this purpose:
   for `n = 2`, `a = 0 = 2 − n`. Steps 1–3 form the helper `norm_iteratedFDeriv_fundSol_smul`.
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

**`fundSolReg_le`** (`‖x‖ ≤ ε`; no hypothesis on `ε`, rv1 F9).
- `ε ≥ ‖x‖ ≥ 0`, so `t = ‖x‖² ≤ ε²` (`pow_le_pow_left₀ (norm_nonneg x) hx 2`).
- `F_ε := radialAvg n (mollifierProfile E ε) ≥ 0` for `ε ≥ 0` (`radialAvg_nonneg`, `mollifierProfile_nonneg`,
  which needs `0 ≤ ε`).
- So `∫_t^{ε²} F_ε ≥ 0` (`intervalIntegral.integral_nonneg`, `t ≤ ε²`) and `G_ε(t) = G(ε²) − ∫_t^{ε²} F_ε ≤ G(ε²)`
  (`fundSolReg`, `fundSolRegProfile`, unfolded). For `ε = 0` this is the degenerate case `t = 0`, where the
  integral is over `[0, 0]` and both sides equal `G(0)`; no case split is needed.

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

**`integrable_fundSolReg_sub_fundSol`** (`ε > 0`; rv1 F4).
- The function `g := Γ_ε − Γ` vanishes off `closedBall 0 ε`: for `ε < ‖x‖` it is `0` by `fundSolReg_eq_fundSol`.
- `IntegrableOn g (closedBall 0 ε)`: `Γ_ε` is continuous (`(contDiff_fundSolReg ε).continuous`), hence
  integrable on the compact ball (`ContinuousOn.integrableOn_compact (isCompact_closedBall 0 ε)`), and `Γ` is
  integrable on it (`locallyIntegrable_fundSol.integrableOn_isCompact (isCompact_closedBall 0 ε)`);
  `IntegrableOn.sub`.
- Conclude with `IntegrableOn.integrable_of_forall_notMem_eq_zero` (or
  `integrableOn_iff_integrable_of_support_subset`), the vanishing statement being `∀ x ∉ closedBall 0 ε, g x = 0`
  (`mem_closedBall_zero_iff`, `not_le`).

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
3. `integral_mono_of_nonneg` (the bound is integrable) and `ε²/(2n) ≤ ε²`. (`|Γ_ε − Γ|` is integrable by
   `integrable_fundSolReg_sub_fundSol` and `.abs`; the value bound alone would not show it.)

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
   - Integrability (rv1 F4). `h(y) := (Γ_ε − Γ)(x − y)` is integrable: `integrable_fundSolReg_sub_fundSol hε`
     and `Integrable.comp_sub_left _ x` (`volume` is translation and negation invariant). Hence
     `h · ΔΦ` is integrable (`Integrable.mul_bdd`, `|ΔΦ| ≤ M`, `ΔΦ` continuous), and so is
     `y ↦ M |h y|` (`.abs.const_mul`). `y ↦ Γ_ε(x − y) ΔΦ(y)` is continuous with compact support
     (`Continuous.integrable_of_hasCompactSupport`, `hasCompactSupport_laplacian`, `HasCompactSupport.mul_left`).
     So `y ↦ Γ(x − y) ΔΦ(y) = Γ_ε(x − y) ΔΦ(y) − h(y) ΔΦ(y)` is integrable too, and `integral_sub` applies.
     (No `LocallyIntegrable.comp_sub_left` is needed; it does not exist in Mathlib, rv1 F5.)
   - Then `norm_integral_le_of_norm_le` with the integrable majorant `y ↦ M |h y|`, the substitution
     `z = x − y` (`integral_sub_left_eq_self`), and `integral_abs_fundSolReg_sub_fundSol_le`.
3. `mollify ε Φ x → Φ x` as `ε → 0⁺`, by `tendsto_mollify_of_continuousAt` with `ρ = 1` (`Φ` is continuous, hence
   integrable on `closedBall x 1`).
4. So `mollify ε Φ x → ∫ Γ(x − y) ΔΦ(y) dy` as well (`M ε² → 0`), and `tendsto_nhds_unique` gives the formula.

---

## 8. Lean statements (verbatim from the scaffold)

<!-- LEAN-STATEMENTS:BEGIN (generated from the scaffold; do not edit by hand) -->

### `BrunaOrtegaCerda/Foundations/Calculus.lean`

```lean
module

public import BrunaOrtegaCerda.Basic

/-!
# Laplacian calculus on `E`, Green's symmetric identity, Taylor's formula (M01)

See `blueprint/M01_Fundamental.md` §1.

Mathlib's Laplacian `Δ` (`InnerProductSpace.Laplacian`) comes with linearity and the formula in an
orthonormal basis.  Here:

* support: `Δf = 0` off `tsupport f`, `Δ` preserves compact support, `Δ` of a `C^{k+2}` function
  is `C^k`, `Δ` of a `C²` function on an open set is continuous there;
* composition with the affine maps `y ↦ x − y`, `y ↦ y − x` and with `y ↦ c • y`;
* the radial formula `Δ (g ∘ ‖·‖²) = 4 ‖x‖² g'' + 2 n g'` (`n = finrank ℝ E`);
* the product rule `Δ(fg) = f Δg + 2 ⟪∇f, ∇g⟫ + g Δf`;
* **Green's symmetric identity** `∫ f ΔΦ = ∫ Δf Φ` for `f ∈ C²(U)` and `Φ ∈ C²_c` with
  `tsupport Φ ⊆ U`;
* **Taylor's formula** of order two with a bound on the third derivative along a segment.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian ContDiff

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Support and regularity of `Δ f` -/

theorem laplacian_eq_zero_of_notMem_tsupport {f : E → ℝ} {x : E} (hx : x ∉ tsupport f) :
    Δ f x = 0 :=
  sorry

theorem tsupport_laplacian_subset (f : E → ℝ) : tsupport (Δ f) ⊆ tsupport f :=
  sorry

theorem hasCompactSupport_laplacian {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (Δ f) :=
  sorry

/-- `Δ` maps `C^{k+2}` to `C^k`. -/
theorem contDiff_laplacian {f : E → ℝ} {k : ℕ∞} (hf : ContDiff ℝ ((k : WithTop ℕ∞) + 2) f) :
    ContDiff ℝ k (Δ f) :=
  sorry

/-- The Laplacian of a function that is `C²` on an open set is continuous there. -/
theorem continuousOn_laplacian {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f U) : ContinuousOn (Δ f) U :=
  sorry

/-! ## Composition with affine maps -/

/-- `Δ_y [f(x − y)] = (Δf)(x − y)` (no regularity needed). -/
theorem laplacian_comp_sub_left (f : E → ℝ) (x y : E) :
    Δ (fun y ↦ f (x - y)) y = Δ f (x - y) :=
  sorry

/-- `Δ_y [f(y − x)] = (Δf)(y − x)` (no regularity needed). -/
theorem laplacian_comp_sub_right (f : E → ℝ) (x y : E) :
    Δ (fun y ↦ f (y - x)) y = Δ f (y - x) :=
  sorry

/-- `Δ [f(c • ·)](y) = c² (Δf)(c • y)` (no regularity needed). -/
theorem laplacian_comp_smul (f : E → ℝ) (c : ℝ) (y : E) :
    Δ (fun y ↦ f (c • y)) y = c ^ 2 * Δ f (c • y) :=
  sorry

/-! ## Radial functions and products -/

/-- **Radial Laplacian** in the variable `t = ‖x‖²`:
`Δ [g(‖·‖²)](x) = 4 ‖x‖² g''(‖x‖²) + 2 n g'(‖x‖²)`. -/
theorem laplacian_comp_normSq {g : ℝ → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g (‖x‖ ^ 2)) :
    Δ (fun y : E ↦ g (‖y‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * deriv (deriv g) (‖x‖ ^ 2) + 2 * finrank ℝ E * deriv g (‖x‖ ^ 2) :=
  sorry

/-- **Product rule** `Δ(fg) = f Δg + 2 ⟪∇f, ∇g⟫ + g Δf`. -/
theorem laplacian_mul {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ f y * g y) x =
      f x * Δ g x + 2 * inner ℝ (gradient f x) (gradient g x) + g x * Δ f x :=
  sorry

/-- `Δg(x) = ∑ᵢ ∂_{bᵢ}(∂_{bᵢ} g)(x)` for any orthonormal basis `b` and `g` `C²` at `x`. -/
theorem laplacian_eq_sum_fderiv_fderiv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    Δ g x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) :=
  sorry

/-! ## Green's symmetric identity -/

/-- Green's identity in one direction `v`: `∫ f ∂_v∂_vΦ = ∫ ∂_v∂_v f Φ` (two integrations by
parts), for `f ∈ C²(U)`, `Φ ∈ C²_c` with `tsupport Φ ⊆ U`. -/
theorem integral_mul_fderiv_fderiv_eq [MeasurableSpace E] [BorelSpace E] {U : Set E}
    (hU : IsOpen U) {f Φ : E → ℝ} (hf : ContDiffOn ℝ 2 f U) (hΦ : ContDiff ℝ 2 Φ)
    (hΦc : HasCompactSupport Φ) (hΦU : tsupport Φ ⊆ U) (v : E) :
    ∫ x, f x * fderiv ℝ (fun y ↦ fderiv ℝ Φ y v) x v =
      ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v * Φ x :=
  sorry

/-- **Green's symmetric identity.** If `f` is `C²` on an open set `U` and `Φ` is `C²` with compact
support inside `U`, then `∫ f ΔΦ = ∫ Δf Φ` (both integrands are integrable). -/
theorem integral_mul_laplacian_eq [MeasurableSpace E] [BorelSpace E] {U : Set E} (hU : IsOpen U)
    {f Φ : E → ℝ} (hf : ContDiffOn ℝ 2 f U) (hΦ : ContDiff ℝ 2 Φ) (hΦc : HasCompactSupport Φ)
    (hΦU : tsupport Φ ⊆ U) :
    ∫ x, f x * Δ Φ x = ∫ x, Δ f x * Φ x :=
  sorry

/-- Integrability companion of Green's identity: a function continuous on an open set `U` times
a continuous function with compact support in `U` is integrable. -/
theorem integrable_mul_of_continuousOn [MeasurableSpace E] [BorelSpace E] {U : Set E}
    (hU : IsOpen U) {f φ : E → ℝ} (hf : ContinuousOn f U) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) : Integrable fun x ↦ f x * φ x :=
  sorry

end BrOC

/-! ## Second directional derivatives; Taylor's formula of order two -/

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second derivative on the diagonal: `D²g(x)(v, v) = ∂_v(∂_v g)(x)` for `g` `C²` at `x`. -/
theorem iteratedFDeriv_two_apply_same {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) (v : E) :
    iteratedFDeriv ℝ 2 g x ![v, v] = fderiv ℝ (fun y ↦ fderiv ℝ g y v) x v :=
  sorry

/-- **Taylor's formula** with a bound `M` on `‖D³f‖` along the segment `[a, b]`:
`|f(b) − f(a) − Df(a)(b − a) − ½ D²f(a)(b − a, b − a)| ≤ (M / 6) ‖b − a‖³`. -/
theorem abs_sub_taylor_two_le {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ContDiffOn ℝ 3 f U)
    {a b : E} (hab : segment ℝ a b ⊆ U) {M : ℝ}
    (hM : ∀ w ∈ segment ℝ a b, ‖iteratedFDeriv ℝ 3 f w‖ ≤ M) :
    |f b - f a - fderiv ℝ f a (b - a) - 2⁻¹ * iteratedFDeriv ℝ 2 f a (fun _ ↦ b - a)| ≤
      M / 6 * ‖b - a‖ ^ 3 :=
  sorry

end BrOC
```

### `BrunaOrtegaCerda/Foundations/Radial.lean`

```lean
module

public import BrunaOrtegaCerda.Foundations.Calculus

/-!
# Radial integrals on `E` (M01)

See `blueprint/M01_Fundamental.md` §2.

* `sphereArea E = σ_n = n · vol(B(0,1))` (`n = finrank ℝ E`), the area of the unit sphere;
  `σ₂ = 2π`.
* Polar coordinates for radial functions, Bochner and Lebesgue (`ℝ≥0∞`) versions, on `E`, on
  balls `B(x, r)` and on their complements.
* Standard integrals: `∫_{B(x,r)} |x − y|^{−s} dy = σ_n r^{n−s}/(n − s)` (`s < n`),
  `∫_{|x−y| ≥ r} |x − y|^{−s} dy = σ_n r^{n−s}/(s − n)` (`s > n`),
  `∫_{B(x,r)} log(r/|x − y|)^p dy = σ_n Γ(p+1) n^{−p−1} r^n` (`p > −1`).
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- `σ_n = n · vol(B(0,1))`, the surface measure of the unit sphere of `E` (`n = finrank ℝ E`). -/
def sphereArea : ℝ :=
  finrank ℝ E * volume.real (ball (0 : E) 1)

theorem sphereArea_pos [Nontrivial E] : 0 < sphereArea E :=
  sorry

/-- In dimension two, `σ₂ = 2π`. -/
theorem sphereArea_of_finrank_eq_two (h : finrank ℝ E = 2) : sphereArea E = 2 * Real.pi :=
  sorry

/-- `vol(B(x, r)) = (σ_n / n) rⁿ`. -/
theorem volume_real_ball_eq [Nontrivial E] (x : E) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = sphereArea E / finrank ℝ E * r ^ finrank ℝ E :=
  sorry

/-! ## Polar coordinates -/

/-- **Polar coordinates** (Bochner): `∫_E f(‖x‖) dx = σ_n ∫₀^∞ r^{n−1} f(r) dr`. -/
theorem integral_comp_norm [Nontrivial E] (f : ℝ → ℝ) :
    ∫ x : E, f ‖x‖ = sphereArea E * ∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ E - 1) * f r :=
  sorry

/-- **Polar coordinates** (Lebesgue): `∫⁻_E f(‖x‖) dx = σ_n ∫⁻₀^∞ r^{n−1} f(r) dr`. -/
theorem lintegral_comp_norm [Nontrivial E] {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : E, f ‖x‖ =
      ENNReal.ofReal (sphereArea E) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * f r :=
  sorry

/-- Polar coordinates on a ball centred at `x`. -/
theorem lintegral_ball_comp_norm_sub [Nontrivial E] (x : E) (r : ℝ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y in ball x r, f ‖x - y‖ =
      ENNReal.ofReal (sphereArea E) *
        ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (finrank ℝ E - 1)) * f s :=
  sorry

/-- Polar coordinates on the complement of a ball centred at `x`. -/
theorem lintegral_compl_ball_comp_norm_sub [Nontrivial E] (x : E) {r : ℝ} (hr : 0 ≤ r)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in (ball x r)ᶜ, f ‖x - y‖ =
      ENNReal.ofReal (sphereArea E) *
        ∫⁻ s in Ici r, ENNReal.ofReal (s ^ (finrank ℝ E - 1)) * f s :=
  sorry

/-! ## Standard integrals -/

/-- `∫_{B(x,r)} |x − y|^{−s} dy = σ_n r^{n−s} / (n − s)` for `s < n`. -/
theorem lintegral_ball_edist_rpow [Nontrivial E] (x : E) {r s : ℝ} (hr : 0 ≤ r)
    (hs : s < finrank ℝ E) :
    ∫⁻ y in ball x r, edist x y ^ (-s) =
      ENNReal.ofReal (sphereArea E / (finrank ℝ E - s) * r ^ ((finrank ℝ E : ℝ) - s)) :=
  sorry

/-- `∫_{|x−y| ≥ r} |x − y|^{−s} dy = σ_n r^{n−s} / (s − n)` for `s > n`, `r > 0`. -/
theorem lintegral_compl_ball_edist_rpow [Nontrivial E] (x : E) {r s : ℝ} (hr : 0 < r)
    (hs : (finrank ℝ E : ℝ) < s) :
    ∫⁻ y in (ball x r)ᶜ, edist x y ^ (-s) =
      ENNReal.ofReal (sphereArea E / (s - finrank ℝ E) * r ^ ((finrank ℝ E : ℝ) - s)) :=
  sorry

/-- `∫_{B(x,r)} log(r/|x − y|)^p dy = σ_n Γ(p + 1) n^{−(p+1)} rⁿ` for `p > −1`. -/
theorem lintegral_ball_log_rpow [Nontrivial E] (x : E) {r p : ℝ} (hr : 0 ≤ r) (hp : -1 < p) :
    ∫⁻ y in ball x r, ENNReal.ofReal (Real.log (r / ‖x - y‖)) ^ p =
      ENNReal.ofReal (sphereArea E * Real.Gamma (p + 1) / (finrank ℝ E : ℝ) ^ (p + 1) *
        r ^ finrank ℝ E) :=
  sorry

/-- `y ↦ |x − y|^{−s}` is integrable on bounded sets for `s < n`: the locally integrable kernel
`‖·‖^{-s}`. -/
theorem locallyIntegrable_norm_rpow [Nontrivial E] {s : ℝ} (hs : s < finrank ℝ E) :
    LocallyIntegrable fun x : E ↦ ‖x‖ ^ (-s) :=
  sorry

/-- `log ‖x‖` is locally integrable on `E`. -/
theorem locallyIntegrable_log_norm [Nontrivial E] : LocallyIntegrable fun x : E ↦ Real.log ‖x‖ :=
  sorry

end BrOC
```

### `BrunaOrtegaCerda/Foundations/Mollifier.lean`

```lean
module

public import BrunaOrtegaCerda.Foundations.Radial

/-!
# Radial mollifiers on `E` (M01)

See `blueprint/M01_Fundamental.md` §3.

Mathlib's `ContDiffBump` is built from `someContDiffBumpBase E`, a `Nonempty.some`, so it is *not*
provably radial.  We use an explicit radial profile in the variable `t = ‖x‖²`:

* `radialCut t = 1 − smoothTransition((4t − 1)/3)`: smooth, antitone, `= 1` for `t ≤ 1/4`,
  `= 0` for `t ≥ 1`, positive for `t < 1`;
* `mollifier R x = η_R(x) = c_E R^{−n} radialCut(‖x‖²/R²)` with `c_E = 1 / ∫ radialCut(‖x‖²) dx`:
  smooth, radial, nonnegative, supported in `closedBall 0 R`, `∫ η_R = 1`,
  `η_R ≤ c_E R^{−n}` with equality on `closedBall 0 (R/2)`;
* `mollify R u x = (u * η_R)(x) = ∫ η_R(x − y) u(y) dy`.

Main facts: Lebesgue differentiation `u * η_r → u` a.e. on `Ω` for `u ∈ L¹_loc(Ω)`, convergence at
continuity points, the bound `|u * η_R(x)| ≤ c_E R^{−n} ∫_{B(x,R)} |u|`, smoothness of `u * η_R`
and `Δ(u * η_R) = u * Δη_R` where `B(x, R) ⊆ Ω`, and `u * η_R(x) → 0` as `R → ∞` for `u ∈ L^p`,
`p < ∞`.
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

/-! ## The radial cut-off profile -/

/-- The profile `radialCut t = 1 − smoothTransition((4t − 1)/3)` (`t` plays the role of `‖x‖²`). -/
def radialCut (t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((4 * t - 1) / 3)

theorem contDiff_radialCut : ContDiff ℝ (⊤ : ℕ∞) radialCut :=
  sorry

theorem radialCut_of_le {t : ℝ} (ht : t ≤ 1 / 4) : radialCut t = 1 :=
  sorry

theorem radialCut_of_ge {t : ℝ} (ht : 1 ≤ t) : radialCut t = 0 :=
  sorry

theorem radialCut_nonneg (t : ℝ) : 0 ≤ radialCut t :=
  sorry

theorem radialCut_le_one (t : ℝ) : radialCut t ≤ 1 :=
  sorry

theorem radialCut_pos {t : ℝ} (ht : t < 1) : 0 < radialCut t :=
  sorry

theorem antitone_radialCut : Antitone radialCut :=
  sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## The mollifier `η_R` -/

variable (E) in
/-- The mass `∫ radialCut(‖x‖²) dx` (so that `c_E = (mollifierMass E)⁻¹`). -/
def mollifierMass : ℝ :=
  ∫ x : E, radialCut (‖x‖ ^ 2)

variable (E) in
/-- The profile of `η_R` in the variable `t = ‖x‖²`: `c_E R^{−n} radialCut(t/R²)`. -/
def mollifierProfile (R t : ℝ) : ℝ :=
  (mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹ * radialCut (t / R ^ 2)

/-- The radial mollifier `η_R(x) = c_E R^{−n} radialCut(‖x‖²/R²)`. -/
def mollifier (R : ℝ) (x : E) : ℝ :=
  mollifierProfile E R (‖x‖ ^ 2)

/-- The mollification `(u * η_R)(x) = ∫ η_R(x − y) u(y) dy`. -/
def mollify (R : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  ∫ y, mollifier R (x - y) * u y

theorem mollifierMass_pos : 0 < mollifierMass E :=
  sorry

theorem contDiff_mollifierProfile (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollifierProfile E R) :=
  sorry

theorem mollifierProfile_nonneg {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : 0 ≤ mollifierProfile E R t :=
  sorry

theorem mollifierProfile_eq_zero {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : R ^ 2 ≤ t) :
    mollifierProfile E R t = 0 :=
  sorry

theorem contDiff_mollifier (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollifier (E := E) R) :=
  sorry

theorem mollifier_nonneg {R : ℝ} (hR : 0 ≤ R) (x : E) : 0 ≤ mollifier R x :=
  sorry

theorem mollifier_eq_zero {R : ℝ} (hR : 0 < R) {x : E} (hx : R ≤ ‖x‖) : mollifier R x = 0 :=
  sorry

theorem mollifier_pos {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ < R) : 0 < mollifier R x :=
  sorry

theorem support_mollifier_subset {R : ℝ} (hR : 0 < R) :
    Function.support (mollifier (E := E) R) ⊆ ball 0 R :=
  sorry

theorem tsupport_mollifier_subset {R : ℝ} (hR : 0 < R) :
    tsupport (mollifier (E := E) R) ⊆ closedBall 0 R :=
  sorry

theorem hasCompactSupport_mollifier {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (mollifier (E := E) R) :=
  sorry

theorem mollifier_neg (R : ℝ) (x : E) : mollifier R (-x) = mollifier R x :=
  sorry

theorem mollifier_sub_comm (R : ℝ) (x y : E) : mollifier R (x - y) = mollifier R (y - x) :=
  sorry

/-- Scaling: `η_R(x) = R^{−n} η_1(x/R)`. -/
theorem mollifier_eq_smul {R : ℝ} (hR : 0 < R) (x : E) :
    mollifier R x = (R ^ finrank ℝ E)⁻¹ * mollifier 1 (R⁻¹ • x) :=
  sorry

/-- `∫ η_R = 1`. -/
theorem integral_mollifier {R : ℝ} (hR : 0 < R) : ∫ x : E, mollifier R x = 1 :=
  sorry

theorem mollifier_le {R : ℝ} (hR : 0 < R) (x : E) :
    mollifier R x ≤ (mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹ :=
  sorry

/-- `η_R` is maximal, `= c_E R^{−n}`, on `closedBall 0 (R/2)`. -/
theorem mollifier_eq_max {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R / 2) :
    mollifier R x = (mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹ :=
  sorry

/-- The bound used for the Lebesgue differentiation theorem:
`η_R ≤ K / vol(B̄(0, R))` with `K = c_E vol(B(0,1))`. -/
theorem mollifier_le_div_volume [Nontrivial E] {R : ℝ} (hR : 0 < R) (x : E) :
    mollifier R x ≤
      (mollifierMass E)⁻¹ * volume.real (ball (0 : E) 1) / volume.real (closedBall (0 : E) R) :=
  sorry

/-! ## Mollification -/

theorem integrable_mollifier_mul {R : ℝ} (hR : 0 < R) {u : E → ℝ} {x : E}
    (hu : IntegrableOn u (closedBall x R)) : Integrable fun y ↦ mollifier R (x - y) * u y :=
  sorry

/-- `u * η_R(x)` only depends on `u` a.e. on `B̄(x, R)`. -/
theorem mollify_congr_ae {R : ℝ} (hR : 0 < R) {u v : E → ℝ} {x : E}
    (h : u =ᵐ[volume.restrict (closedBall x R)] v) : mollify R u x = mollify R v x :=
  sorry

/-- `|u * η_R(x)| ≤ c_E R^{−n} ∫_{B(x,R)} |u|` (no integrability needed in the `ℝ≥0∞` form). -/
theorem enorm_mollify_le {R : ℝ} (hR : 0 < R) (u : E → ℝ) (x : E) :
    ‖mollify R u x‖ₑ ≤
      ENNReal.ofReal ((mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹) * ∫⁻ y in ball x R, ‖u y‖ₑ :=
  sorry

/-- The mollification as a Mathlib convolution `u ⋆ η_R` (with the bilinear map `(a, b) ↦ a b`). -/
theorem mollify_eq_convolution (R : ℝ) (u : E → ℝ) :
    mollify R u = convolution u (mollifier R) (ContinuousLinearMap.mul ℝ ℝ) volume :=
  sorry

/-! ### Convolution with a compactly supported kernel: smoothness, derivatives, Laplacian -/

/-- `x ↦ ∫ φ(x − y) u(y) dy` is `C^k` for `u ∈ L¹_loc(E)` and `φ ∈ C^k_c`. -/
theorem contDiff_integral_kernel_mul {φ u : E → ℝ} {k : ℕ∞} (hφ : ContDiff ℝ k φ)
    (hφc : HasCompactSupport φ) (hu : LocallyIntegrable u) :
    ContDiff ℝ k (fun x ↦ ∫ y, φ (x - y) * u y) :=
  sorry

/-- `∂_v ∫ φ(x − y) u(y) dy = ∫ ∂_vφ(x − y) u(y) dy` for `u ∈ L¹_loc(E)` and `φ ∈ C¹_c`. -/
theorem fderiv_integral_kernel_mul_apply {φ u : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hu : LocallyIntegrable u) (x v : E) :
    fderiv ℝ (fun x ↦ ∫ y, φ (x - y) * u y) x v = ∫ y, fderiv ℝ φ (x - y) v * u y :=
  sorry

/-- `Δ ∫ φ(x − y) u(y) dy = ∫ Δφ(x − y) u(y) dy` for `u ∈ L¹_loc(E)` and `φ ∈ C²_c`. -/
theorem laplacian_integral_kernel_mul {φ u : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hu : LocallyIntegrable u) (x : E) :
    Δ (fun x ↦ ∫ y, φ (x - y) * u y) x = ∫ y, Δ φ (x - y) * u y :=
  sorry

/-- **Lebesgue differentiation** for `L¹_loc(E)`: `u * η_r(x) → u(x)` as `r → 0⁺` for a.e. `x`. -/
theorem ae_tendsto_mollify_of_locallyIntegrable [Nontrivial E] {u : E → ℝ}
    (hu : LocallyIntegrable u) :
    ∀ᵐ x, Tendsto (fun r ↦ mollify r u x) (𝓝[>] 0) (𝓝 (u x)) :=
  sorry

/-- **Lebesgue differentiation** for `L¹_loc(Ω)`, `Ω` open: `u * η_r(x) → u(x)` as `r → 0⁺` for
a.e. `x ∈ Ω`. -/
theorem ae_tendsto_mollify [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω) :
    ∀ᵐ x, x ∈ Ω → Tendsto (fun r ↦ mollify r u x) (𝓝[>] 0) (𝓝 (u x)) :=
  sorry

/-- At a point of continuity, `u * η_r(x) → u(x)` as `r → 0⁺`. -/
theorem tendsto_mollify_of_continuousAt {u : E → ℝ} {x : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hu : IntegrableOn u (closedBall x ρ)) (hc : ContinuousAt u x) :
    Tendsto (fun r ↦ mollify r u x) (𝓝[>] 0) (𝓝 (u x)) :=
  sorry

/-- `u * η_R` is smooth for `u ∈ L¹_loc(E)`. -/
theorem contDiff_mollify {u : E → ℝ} (hu : LocallyIntegrable u) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify R u) :=
  sorry

/-- `Δ(u * η_R) = u * Δη_R` for `u ∈ L¹_loc(E)`. -/
theorem laplacian_mollify_of_locallyIntegrable {u : E → ℝ} (hu : LocallyIntegrable u) {R : ℝ}
    (hR : 0 < R) (x : E) : Δ (mollify R u) x = ∫ y, Δ (mollifier (E := E) R) (x - y) * u y :=
  sorry

/-- `u * η_R` is smooth near `x` when `B̄(x, R) ⊆ Ω` and `u ∈ L¹_loc(Ω)`, `Ω` open. -/
theorem contDiffAt_mollify {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : LocallyIntegrableOn u Ω)
    {R : ℝ} (hR : 0 < R) {x : E} (hx : closedBall x R ⊆ Ω) :
    ContDiffAt ℝ (⊤ : ℕ∞) (mollify R u) x :=
  sorry

/-- `Δ(u * η_R)(x) = ∫ Δη_R(x − y) u(y) dy` when `B̄(x, R) ⊆ Ω` and `u ∈ L¹_loc(Ω)`, `Ω` open. -/
theorem laplacian_mollify {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : LocallyIntegrableOn u Ω)
    {R : ℝ} (hR : 0 < R) {x : E} (hx : closedBall x R ⊆ Ω) :
    Δ (mollify R u) x = ∫ y, Δ (mollifier (E := E) R) (x - y) * u y :=
  sorry

/-- For `u ∈ L^p(E)`, `1 ≤ p < ∞`: `u * η_R(x) → 0` as `R → ∞` (Hölder:
`|u * η_R(x)| ≤ ‖η_R‖_{p'} ‖u‖_p = R^{−n/p} ‖η_1‖_{p'} ‖u‖_p`). -/
theorem tendsto_mollify_atTop_of_memLp [Nontrivial E] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {u : E → ℝ} (hu : MemLp u p) (x : E) :
    Tendsto (fun R ↦ mollify R u x) atTop (𝓝 0) :=
  sorry

end BrOC
```

### `BrunaOrtegaCerda/Foundations/Fundamental.lean`

```lean
module

public import BrunaOrtegaCerda.Foundations.Mollifier

/-!
# The fundamental solution of `Δ` on `E` and its radial regularizations (M01)

See `blueprint/M01_Fundamental.md` §4–§6.

* `radialAvg n p t = ½ ∫₀¹ σ^{n−1} p(tσ²) dσ` solves `4t h' + 2n h = p` on all of `ℝ` and is smooth
  when `p` is (the radial ODE in the variable `t = ‖x‖²`; smoothness at `t = 0` is free).
* `fundSol` `= Γ`: `Γ(x) = log‖x‖ / σ₂` (`n = 2`, `σ₂ = 2π`) and `Γ(x) = −‖x‖^{2−n}/((n−2)σ_n)`
  (`n ≠ 2`); `Γ(0) = 0` (junk value).
* `fundSolReg ε` `= Γ_ε = G_ε(‖·‖²)` with `G_ε(t) = G(ε²) − ∫_t^{ε²} radialAvg n η_ε`: smooth,
  `ΔΓ_ε = η_ε`, `Γ_ε = Γ` off `B(0, ε)`, `Γ ≤ Γ_ε ≤ Γ(ε·)` on `B(0, ε)`, nondecreasing in `ε`, and
  the master formula `Γ_ε(x) − Γ(x) = σ_n⁻¹ ∫_{‖x‖}^{ε} s^{1−n} (1 − ∫_{B(0,s)} η_ε) ds`.
* The representation formula `Φ(x) = ∫ Γ(x − y) ΔΦ(y) dy` for `Φ ∈ C²_c(E)`.
* `‖D^k Γ(x)‖ ≤ C_k ‖x‖^{2−n−k}` for `k ≥ 1` (homogeneity and compactness of the sphere).
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

/-! ## The radial ODE `4t h' + 2n h = p` -/

/-- `radialAvg n p t = ½ ∫₀¹ σ^{n−1} p(tσ²) dσ`; for `t > 0` it equals
`½ t^{−n/2} ∫₀^{√t} s^{n−1} p(s²) ds`. -/
def radialAvg (n : ℕ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  2⁻¹ * ∫ σ in (0 : ℝ)..1, σ ^ (n - 1) * p (t * σ ^ 2)

theorem contDiff_radialAvg (n : ℕ) {p : ℝ → ℝ} {k : ℕ∞} (hp : ContDiff ℝ k p) :
    ContDiff ℝ k (radialAvg n p) :=
  sorry

/-- **The radial ODE**: `4t h'(t) + 2n h(t) = p(t)` for every `t ∈ ℝ`. -/
theorem radialAvg_ode {n : ℕ} (hn : 0 < n) {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) (t : ℝ) :
    4 * t * deriv (radialAvg n p) t + 2 * n * radialAvg n p t = p t :=
  sorry

theorem radialAvg_nonneg (n : ℕ) {p : ℝ → ℝ} (hp : ∀ t, 0 ≤ p t) (t : ℝ) :
    0 ≤ radialAvg n p t :=
  sorry

/-- For `t > 0`: `radialAvg n p t = ½ (√t)^{−n} ∫₀^{√t} s^{n−1} p(s²) ds`. -/
theorem radialAvg_eq_of_pos {n : ℕ} (hn : 0 < n) (p : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    radialAvg n p t = 2⁻¹ * (√t ^ n)⁻¹ * ∫ s in (0 : ℝ)..√t, s ^ (n - 1) * p (s ^ 2) :=
  sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## The fundamental solution `Γ` -/

variable (E) in
/-- `Γ` as a function of `t = ‖x‖²`: `G(t) = log t / (2σ₂)` (`n = 2`),
`G(t) = −t^{1−n/2}/((n − 2)σ_n)` (`n ≠ 2`).  For `t > 0`, `G'(t) = t^{−n/2}/(2σ_n)`. -/
def fundProfile (t : ℝ) : ℝ :=
  if finrank ℝ E = 2 then Real.log t / (2 * sphereArea E)
  else -(t ^ (1 - (finrank ℝ E : ℝ) / 2)) / (((finrank ℝ E : ℝ) - 2) * sphereArea E)

/-- The **fundamental solution** of `Δ` on `E`: `Γ(x) = log ‖x‖ / σ₂` if `n = 2` (`σ₂ = 2π`),
`Γ(x) = −‖x‖^{2−n} / ((n − 2) σ_n)` otherwise (`n = finrank ℝ E`, `σ_n = sphereArea E`).
`ΔΓ = δ₀` in the sense of distributions (`integral_fundSol_mul_laplacian`); `Γ(0) = 0`. -/
def fundSol (x : E) : ℝ :=
  if finrank ℝ E = 2 then Real.log ‖x‖ / sphereArea E
  else -(‖x‖ ^ (2 - (finrank ℝ E : ℝ))) / (((finrank ℝ E : ℝ) - 2) * sphereArea E)

theorem fundSol_eq_fundProfile (x : E) : fundSol x = fundProfile E (‖x‖ ^ 2) :=
  sorry

theorem hasDerivAt_fundProfile {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fundProfile E) ((2 * sphereArea E)⁻¹ * t ^ (-(finrank ℝ E : ℝ) / 2)) t :=
  sorry

theorem fundSol_of_finrank_eq_two (h : finrank ℝ E = 2) (x : E) :
    fundSol x = Real.log ‖x‖ / (2 * Real.pi) :=
  sorry

theorem fundSol_neg (x : E) : fundSol (-x) = fundSol x :=
  sorry

theorem fundSol_sub_comm (x y : E) : fundSol (x - y) = fundSol (y - x) :=
  sorry

/-- Homogeneity, `n ≠ 2`: `Γ(c x) = c^{2−n} Γ(x)` for `c > 0`. -/
theorem fundSol_smul_of_ne_two (h : finrank ℝ E ≠ 2) {c : ℝ} (hc : 0 < c) (x : E) :
    fundSol (c • x) = c ^ (2 - (finrank ℝ E : ℝ)) * fundSol x :=
  sorry

/-- Homogeneity, `n = 2`: `Γ(c x) = Γ(x) + log c / (2π)` for `c > 0`, `x ≠ 0`. -/
theorem fundSol_smul_of_eq_two (h : finrank ℝ E = 2) {c : ℝ} (hc : 0 < c) {x : E} (hx : x ≠ 0) :
    fundSol (c • x) = fundSol x + Real.log c / (2 * Real.pi) :=
  sorry

theorem contDiffOn_fundSol : ContDiffOn ℝ (⊤ : ℕ∞) (fundSol (E := E)) {0}ᶜ :=
  sorry

theorem laplacian_fundSol {x : E} (hx : x ≠ 0) : Δ (fundSol (E := E)) x = 0 :=
  sorry

theorem harmonicOnNhd_fundSol : HarmonicOnNhd (fundSol (E := E)) {0}ᶜ :=
  sorry

theorem locallyIntegrable_fundSol [Nontrivial E] : LocallyIntegrable (fundSol (E := E)) :=
  sorry

/-- `‖DΓ(x)‖ = ‖x‖^{1−n} / σ_n` for `x ≠ 0`. -/
theorem norm_fderiv_fundSol [Nontrivial E] {x : E} (hx : x ≠ 0) :
    ‖fderiv ℝ fundSol x‖ = (sphereArea E)⁻¹ * ‖x‖ ^ (1 - (finrank ℝ E : ℝ)) :=
  sorry

/-- Homogeneity of the derivatives of `Γ`: `‖D^kΓ(c y)‖ = c^{2−n−k} ‖D^kΓ(y)‖` for `k ≥ 1`,
`c > 0`, `y ≠ 0` (for `n = 2` the additive constant `log c / 2π` disappears since `k ≥ 1`). -/
theorem norm_iteratedFDeriv_fundSol_smul {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) {y : E}
    (hy : y ≠ 0) :
    ‖iteratedFDeriv ℝ k fundSol (c • y)‖ =
      c ^ (2 - (finrank ℝ E : ℝ) - k) * ‖iteratedFDeriv ℝ k fundSol y‖ :=
  sorry

/-- **Derivative bounds**: for `k ≥ 1` there is `C_k` with `‖D^k Γ(x)‖ ≤ C_k ‖x‖^{2−n−k}`,
`x ≠ 0` (homogeneity of degree `2 − n − k` and compactness of the unit sphere). -/
theorem exists_norm_iteratedFDeriv_fundSol_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ x : E, x ≠ 0 →
      ‖iteratedFDeriv ℝ k fundSol x‖ ≤ C * ‖x‖ ^ (2 - (finrank ℝ E : ℝ) - k) :=
  sorry

/-! ## Ball masses of the mollifier -/

/-- Scaling of the ball masses: `∫_{B(0, εr)} η_ε = ∫_{B(0, r)} η_1`. -/
theorem integral_ball_mollifier_scale {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∫ x in ball (0 : E) (ε * r), mollifier ε x = ∫ x in ball (0 : E) r, mollifier 1 x :=
  sorry

theorem integral_ball_mollifier_nonneg {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    0 ≤ ∫ x in ball (0 : E) r, mollifier ε x :=
  sorry

theorem integral_ball_mollifier_le_one {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∫ x in ball (0 : E) r, mollifier ε x ≤ 1 :=
  sorry

theorem integral_ball_mollifier_of_le {ε r : ℝ} (hε : 0 < ε) (hr : ε ≤ r) :
    ∫ x in ball (0 : E) r, mollifier ε x = 1 :=
  sorry

/-- The ball mass is nonincreasing in the scale: `ε ≤ ε'` ⇒ `∫_{B(0,r)} η_{ε'} ≤ ∫_{B(0,r)} η_ε`. -/
theorem integral_ball_mollifier_antitone {ε ε' : ℝ} (hε : 0 < ε) (hεε' : ε ≤ ε') (r : ℝ) :
    ∫ x in ball (0 : E) r, mollifier ε' x ≤ ∫ x in ball (0 : E) r, mollifier ε x :=
  sorry

/-- `∫_{B(0,τ)} η_1 < 1` for `τ < 1` (`η_1 > 0` on the annulus `τ ≤ ‖x‖ < 1`). -/
theorem integral_ball_mollifier_one_lt_one [Nontrivial E] {τ : ℝ} (hτ : τ < 1) :
    ∫ x in ball (0 : E) τ, mollifier 1 x < 1 :=
  sorry

/-- `radialAvg n h_ε` in terms of the ball mass: for `t > 0`,
`radialAvg n h_ε t = (2σ_n)⁻¹ t^{−n/2} ∫_{B(0,√t)} η_ε` (polar coordinates). -/
theorem radialAvg_mollifierProfile_eq [Nontrivial E] (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    radialAvg (finrank ℝ E) (mollifierProfile E ε) t =
      (2 * sphereArea E)⁻¹ * t ^ (-(finrank ℝ E : ℝ) / 2) * ∫ x in ball (0 : E) √t, mollifier ε x :=
  sorry

/-! ## The regularized fundamental solution `Γ_ε` -/

variable (E) in
/-- `G_ε(t) = G(ε²) − ∫_t^{ε²} radialAvg n h_ε`, `h_ε = mollifierProfile E ε`. -/
def fundSolRegProfile (ε t : ℝ) : ℝ :=
  fundProfile E (ε ^ 2) - ∫ τ in t..ε ^ 2, radialAvg (finrank ℝ E) (mollifierProfile E ε) τ

/-- The **regularized fundamental solution** `Γ_ε(x) = G_ε(‖x‖²)`: smooth, `ΔΓ_ε = η_ε`,
`Γ_ε = Γ` outside `B(0, ε)`. -/
def fundSolReg (ε : ℝ) (x : E) : ℝ :=
  fundSolRegProfile E ε (‖x‖ ^ 2)

theorem contDiff_fundSolRegProfile (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fundSolRegProfile E ε) :=
  sorry

theorem deriv_fundSolRegProfile (ε t : ℝ) :
    deriv (fundSolRegProfile E ε) t = radialAvg (finrank ℝ E) (mollifierProfile E ε) t :=
  sorry

theorem contDiff_fundSolReg (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fundSolReg (E := E) ε) :=
  sorry

/-- `ΔΓ_ε = η_ε`. -/
theorem laplacian_fundSolReg [Nontrivial E] (ε : ℝ) (x : E) :
    Δ (fundSolReg (E := E) ε) x = mollifier ε x :=
  sorry

theorem fundSolReg_neg (ε : ℝ) (x : E) : fundSolReg ε (-x) = fundSolReg ε x :=
  sorry

/-- **Master formula**: for `x ≠ 0`,
`Γ_ε(x) − Γ(x) = σ_n⁻¹ ∫_{‖x‖}^{ε} s^{1−n} (1 − ∫_{B(0,s)} η_ε) ds`. -/
theorem fundSolReg_sub_fundSol_eq [Nontrivial E] {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ≠ 0) :
    fundSolReg ε x - fundSol x =
      (sphereArea E)⁻¹ * ∫ s in ‖x‖..ε,
        s ^ (1 - (finrank ℝ E : ℝ)) * (1 - ∫ y in ball (0 : E) s, mollifier ε y) :=
  sorry

/-- `Γ_ε = Γ` outside `B(0, ε)`. -/
theorem fundSolReg_eq_fundSol [Nontrivial E] {ε : ℝ} (hε : 0 < ε) {x : E} (hx : ε ≤ ‖x‖) :
    fundSolReg ε x = fundSol x :=
  sorry

/-- `Γ ≤ Γ_ε` (off the origin). -/
theorem fundSol_le_fundSolReg [Nontrivial E] {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ≠ 0) :
    fundSol x ≤ fundSolReg ε x :=
  sorry

/-- `Γ_ε ≤ G(ε²)` on `B̄(0, ε)`, `G(ε²)` being the value of `Γ` on the sphere of radius `ε`.
(Outside `B(0, ε)`, `Γ_ε = Γ ≥ G(ε²)`.  For `ε = 0` the hypothesis forces `x = 0` and both sides
are `G(0)`.) -/
theorem fundSolReg_le {ε : ℝ} {x : E} (hx : ‖x‖ ≤ ε) :
    fundSolReg ε x ≤ fundProfile E (ε ^ 2) :=
  sorry

/-- `Γ_ε` is nondecreasing in `ε`. -/
theorem fundSolReg_mono [Nontrivial E] {ε ε' : ℝ} (hε : 0 < ε) (hεε' : ε ≤ ε') (x : E) :
    fundSolReg ε x ≤ fundSolReg ε' x :=
  sorry

/-- Scaling of `Γ_ε − Γ`: `Γ_ε(x) − Γ(x) = ε^{2−n} (Γ_1(x/ε) − Γ(x/ε))`. -/
theorem fundSolReg_sub_fundSol_smul [Nontrivial E] {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ≠ 0) :
    fundSolReg ε x - fundSol x =
      ε ^ (2 - (finrank ℝ E : ℝ)) * (fundSolReg 1 (ε⁻¹ • x) - fundSol (ε⁻¹ • x)) :=
  sorry

/-- `Γ_ε − Γ` is integrable: it vanishes off `B̄(0, ε)`, where `Γ` is integrable and `Γ_ε` is
continuous. -/
theorem integrable_fundSolReg_sub_fundSol [Nontrivial E] {ε : ℝ} (hε : 0 < ε) :
    Integrable fun x : E ↦ fundSolReg ε x - fundSol x :=
  sorry

/-- `‖Γ_ε − Γ‖_{L¹} ≤ ε²` (the integrand vanishes off `B(0, ε)` and is at most `G(ε²) − Γ`
there, whose integral is `ε²/(2n)`). -/
theorem integral_abs_fundSolReg_sub_fundSol_le [Nontrivial E] {ε : ℝ} (hε : 0 < ε) :
    ∫ x : E, |fundSolReg ε x - fundSol x| ≤ ε ^ 2 :=
  sorry

/-! ## The representation formula -/

/-- `∫ Γ_ε(x − y) ΔΦ(y) dy = (Φ * η_ε)(x)` for `Φ ∈ C²_c` (Green's identity and `ΔΓ_ε = η_ε`). -/
theorem integral_fundSolReg_mul_laplacian [Nontrivial E] (ε : ℝ) {Φ : E → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hΦc : HasCompactSupport Φ) (x : E) :
    ∫ y, fundSolReg ε (x - y) * Δ Φ y = mollify ε Φ x :=
  sorry

/-- **Representation formula** `Φ(x) = ∫ Γ(x − y) ΔΦ(y) dy` for `Φ ∈ C²_c(E)`. -/
theorem integral_fundSol_mul_laplacian [Nontrivial E] {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hΦc : HasCompactSupport Φ) (x : E) :
    ∫ y, fundSol (x - y) * Δ Φ y = Φ x :=
  sorry

end BrOC
```

<!-- LEAN-STATEMENTS:END -->

---

## 9. NOTEBOOK candidates

**N1-1 (= E-19 of `fixed/SOURCE_DIFFERENCES.md`; D).** Sign of `c₂`. We fix `Γ = fundSol` with the §3.4 convention
(p. 578, l. 397–402): `Φ = ∫ G ΔΦ`, so `c₂ = +1/2π` and `c_n = −1/((n−2)σ_n)`.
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

**N1-5 (T, p. 580, l. 497–500).** "A computation in polar coordinates as in the previous section" (E-23): no such
computation appears earlier. The computation is `lintegral_ball_log_rpow`:
`∫_{B(y,r)} (log(r/|x−y|))^p dA(x) = 2π Γ(p+1) 2^{−p−1} r²`, which is `≃ δ(y)²` for `r = εδ(y)`.

## 10. Requests

- **README owner.** Done: README §3 lists `Foundations/Calculus.lean`, `Foundations/Radial.lean`,
  `Foundations/Mollifier.lean`, `Foundations/Fundamental.lean`.
- **Root file.** Done: the root imports `BrunaOrtegaCerda.MeanValue`, which imports all four files.
- **M12/M13 (rv1 F7).** Done: `laplacian_mul` (this module, called as `laplacian_mul hf hg`) and M02's
  `isWeakLaplacian_of_contDiffOn` are the shared versions; `BrOC.Disc.laplacian_mul` was deleted by the M12–M17
  fixer, and `Disc/Calculus.lean` imports `Foundations/Calculus.lean`. M13 also uses `contDiff_laplacian`.
- None to other modules.
