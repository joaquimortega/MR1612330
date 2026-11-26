# M02 — The weak Laplacian, the mean-value inequality, Weyl's lemma

**Paper pages.**
- p. 572: "if `h` is harmonic in `L^p(ℝⁿ)`, the mean-value property implies `h ≡ 0`" and the sub-mean value
  property.
- pp. 576–577: §3.3, the averaged Green formula and the estimate `(1/|B(x,R)|) ∫_{B(x,R)} u − u(x) ≥ c(τ) ∫_{|x−y|≤τR} |x − y|^{2−n} dμ`.
- p. 581: the mean-value side of condition (2) in §3.6.

**Files.**
- `BrunaOrtegaCerda/WeakLaplacian.lean`: test functions, the `IsWeakLaplacian` API, smooth functions, mollified
  solutions.
- `BrunaOrtegaCerda/MeanValue.lean`: `ψ_{r,R}`, the two-radii identity, the kernel `ψ_{0,R}`, the a.e. mean-value
  identity and inequalities, Weyl, Liouville.

Both files are Lean `module`s (`public import`, `@[expose] public noncomputable section`) importing only Mathlib,
`Defs` and M01.

**Depends on.**
- M00 (`Defs.lean`): `IsTestFunction`, `IsWeakLaplacian`, `bdist`; `Basic.lean`: `closedBall_subset_of_lt_bdist`.
- M01:
  - `Calculus.lean`: `laplacian_eq_zero_of_notMem_tsupport`, `tsupport_laplacian_subset`, `hasCompactSupport_laplacian`,
    `contDiff_laplacian`, `continuousOn_laplacian`, `laplacian_comp_sub_left`, `integral_mul_laplacian_eq`,
    `integrable_mul_of_continuousOn`.
  - `Mollifier.lean`: `mollifier`, `mollify`, `mollifier_nonneg`, `mollifier_eq_zero`, `tsupport_mollifier_subset`,
    `contDiff_mollifier`, `integrable_mollifier_mul`, `ae_tendsto_mollify`, `tendsto_mollify_of_continuousAt`,
    `contDiffAt_mollify`, `laplacian_mollify`, `tendsto_mollify_atTop_of_memLp`.
  - `Fundamental.lean`: `fundSol`, `fundSolReg`, `contDiff_fundSolReg`, `laplacian_fundSolReg`,
    `fundSolReg_eq_fundSol`, `fundSol_le_fundSolReg`, `fundSolReg_le`, `fundSolReg_mono`,
    `fundSolReg_sub_fundSol_eq`, `fundSolReg_sub_fundSol_smul`, `integral_ball_mollifier_*`, `fundProfile`,
    `fundSol_smul_of_ne_two`.
- Mathlib:
  - `LocallyIntegrableOn.integrableOn_compact_subset`, `LocallyIntegrableOn.mono_set`;
  - `integral_withDensity_eq_integral_toReal_smul`, `ContinuousOn.measurable_piecewise`;
  - `exists_contDiff_support_eq_eq_one_iff`, `exists_open_between_and_isCompact_closure`;
  - `IsCompact.exists_cthickening_subset_open`, `cthickening_closedBall`;
  - `ofReal_integral_eq_lintegral_ofReal`, `lintegral_iSup`, `lintegral_lintegral_swap`;
  - `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `Measure.eqOn_open_of_ae_eq`;
  - `InnerProductSpace.HarmonicOnNhd`, `HarmonicAt`, `harmonicAt_congr_nhds`.

**Provides.**

| Lean name | content | used by |
|---|---|---|
| `IsTestFunction.contDiff/.hasCompactSupport/.tsupport_subset/.mono/.add/.const_mul/.mul_left/.laplacian/.integrable` | test-function algebra | everyone |
| `isTestFunction_comp_sub_left` | `y ↦ ψ(x − y)` is a test function if `tsupport ψ ⊆ B̄(0,R)`, `B̄(x,R) ⊆ Ω` | M08, M09, M10 |
| `exists_isTestFunction_eq_one` | cut-off `0 ≤ Φ ≤ 1`, `Φ = 1` on a compact `K ⊆ Ω` | M09, M11 |
| `integrable_mul_of_locallyIntegrableOn` | `u Φ ∈ L¹` for `u ∈ L¹_loc(Ω)` (moved to M01's `Foundations/Calculus.lean` in the quality pass) | everyone |
| `IsWeakLaplacian.locallyIntegrableOn/.integral_mul_laplacian/.mono/.congr_ae/.congr_measure/.add/.add_zero/.const_mul/.sub`, `isWeakLaplacian_zero_iff` | API | M06–M17 |
| `integral_mul_laplacian_of_contDiffOn`, `isWeakLaplacian_of_contDiffOn`, `withDensity_laplacian_lt_top`, `isWeakLaplacian_zero_of_harmonicOnNhd`, `harmonicOnNhd_of_isWeakLaplacian_zero` (smooth + weakly harmonic ⇒ harmonic) | smooth functions | M08–M17 |
| `IsWeakLaplacian.laplacian_mollify`, `IsWeakLaplacian.isWeakLaplacian_mollify`, `isOpen_setOf_closedBall_subset` | `Δ(u * η_R) = μ * η_R` | M09 (M12 does not use the mollification) |
| `twoRadiiKernel` (`ψ_{r,R}`) and its API, `IsWeakLaplacian.mollify_sub_mollify`, `.ofReal_mollify_sub_mollify`, `.mollify_mono`, `.mollify_eq_of_zero` | two-radii identity, for every `x` | M10, M11 |
| `meanValueKernel` (`ψ_{0,R}`), `ofReal_twoRadiiKernel_le_meanValueKernel`, `iSup_ofReal_twoRadiiKernel_eq`, `le_twoRadiiKernel_zero`, `meanValueKernel_of_ne/_zero/_eq_zero/_mono`, `measurable_meanValueKernel`, `tendsto_ofReal_twoRadiiKernel`, `exists_le_meanValueKernel_lintegral`, `exists_le_meanValueKernel_rpow`, `tendsto_meanValueKernel_atTop_of_three_le/_of_eq_two` | kernel `Γ_R − Γ` | M07, M10, M11 |
| `IsWeakLaplacian.ae_mollify_sub_eq_lintegral` | **a.e. mean-value identity** `∫ ψ_{0,R}(x−y) dμ(y) = u*η_R(x) − u(x)` | M07, M10, M11 |
| `exists_ae_lintegral_edist_rpow_le` | **mean-value inequality**, §3.3 form | M07 |
| `lintegral_measure_ball_mul_rpow_eq`, `exists_ae_lintegral_measure_ball_le` | layer-cake form (condition (2)) | M10 |
| `IsWeakLaplacian.exists_harmonic_ae_eq` | **Weyl's lemma** on `E` | M09, M11 |
| `mollify_eq_of_harmonicOnNhd` | mean-value property of harmonic functions | M10, M11 |
| `IsWeakLaplacian.ae_eq_zero_of_memLp`, `eq_zero_of_harmonicOnNhd_of_memLp` | **Liouville** in `L^p`, `1 ≤ p < ∞` | M11 |

---

## 0. Overview and route

The paper (§3.3, p. 576) writes the Green decomposition of the subharmonic function `u` in `B(x, r)` at the point
`x`. It averages in `r` and obtains, with `ρ = |x − y|`,

`(1/|B(x,R)|) ∫_{B(x,R)} u − u(x) = (1/((n−2)σ_n)) ∫_{B(x,R)} ρ^{2−n} {1 + (n/2 − 1)(ρ/R)ⁿ − (n/2)(ρ/R)^{n−2}} dμ(y)`.

This uses pointwise values of the subharmonic representative and the Green function of balls. We replace it
(README §2.7; NOTEBOOK D-entries N2-1, N2-2) by the following chain.

1. **Radial test functions.**
   - `ψ_{r,R} := Γ_R − Γ_r` (M01). It is smooth, `≥ 0`, supported in `B̄(0, R)`, with `Δψ_{r,R} = η_R − η_r`.
   - If `Δu = μ` weakly on `Ω` and `B̄(x, R) ⊆ Ω`, the test function `y ↦ ψ_{r,R}(x − y)` gives,
     **for every `x`**: `u * η_R(x) − u * η_r(x) = ∫ ψ_{r,R}(x − y) dμ(y)`.
2. **Limit `r → 0⁺`.**
   - `ψ_{r,R} ↑ ψ_{0,R} := sup_{0<r≤R} ψ_{r,R}`. This equals `Γ_R − Γ` off `0`, and `∞` at `0` when `n ≥ 2`.
   - At every Lebesgue point of `u`, `u * η_r(x) → u(x)`.
   - Monotone convergence then gives, **for a.e. `x` and all admissible `R` simultaneously**:
     `∫ ψ_{0,R}(x − y) dμ(y) = u * η_R(x) − u(x)`.
3. **Lower bounds of the kernel.** The master formula of M01 gives
   `Γ_R(z) − Γ(z) = σ_n⁻¹ ∫_{|z|}^{R} s^{1−n}(1 − m_R(s)) ds`, with `1 − m_R(s) ≥ 1 − m_1(τ) > 0` for `s ≤ τR`.
   This yields:
   - `ψ_{0,R}(z) ≥ c ∫_{|z|}^{τR} s^{1−n} ds` (`= c log(τR/|z|)` for `n = 2`);
   - `ψ_{0,R}(z) ≥ c |z|^{2−n}` on `B(0, τR)`.

   These replace the paper's "the functions `1 + (n/2 − 1)xⁿ − (n/2)x^{n−2}` and `log(1/x) + ½(x² − 1)` are positive
   decreasing in `(0,1)`".
4. **Consequences.**
   - The mean-value inequality in the two forms needed later: §3.3 (M07) and condition (2) of §3.6 (M10).
   - Weyl's lemma: with `μ = 0` the two-radii identity says that `u * η_r(x)` does not depend on `r`.
   - The mean-value property and Liouville's theorem in `L^p` (§2, p. 572; M11).

**The pairing convention.** `IsWeakLaplacian Ω u μ` uses the Bochner integral `∫ Φ dμ`, which is junk (`0`) for
non-integrable `Φ`. For instance `IsWeakLaplacian Ω 0 (∞ • dirac a)` holds. Every lemma whose proof needs
`∫ Φ dμ` to be a genuine integral carries

`hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞`.

This is exactly the type of `IsRadonOn.lt_top_of_isCompact`: a user with `hR : IsRadonOn Ω μ` passes
`hR.lt_top_of_isCompact`. Lemmas that only manipulate the identity (`.sub`, `.add_zero`, `.const_mul`,
`.mollify_sub_mollify`, `.mollify_mono`) need no such hypothesis. See also M00 §2.

**Balls instead of `δ`.** The statements use `closedBall x R ⊆ Ω` rather than `R < bdist Ω x`, because
`bdist univ = 0` would make the `δ`-form vacuous on `Ω = univ` (M11). From `R < bdist Ω x` one gets
`closedBall x R ⊆ Ω` by `closedBall_subset_of_lt_bdist` (M00).

**Dimension.** `[Nontrivial E]` (`n ≥ 1`) is assumed where M01's quantitative facts are used. The kernel value at
`0` is `∞` only for `n ≥ 2` (`meanValueKernel_zero`). The general statements are written so that they hold for
`n = 1` as well.

---

## 1. Test functions (`WeakLaplacian.lean`, section `TestFunction`)

| lemma | proof |
|---|---|
| `IsTestFunction.contDiff` (`k : ℕ`) | `hΦ.1.of_le`, with `(k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)` (`WithTop.coe_le_coe.2 le_top` after `Nat.cast_le` into `ℕ∞`) |
| `.hasCompactSupport`, `.tsupport_subset` | projections (already proved in the scaffold) |
| `.mono` | `tsupport Φ ⊆ Ω ⊆ Ω'` |
| `.add` | `ContDiff.add`, `HasCompactSupport.add`, `tsupport_add` (`⊆ tsupport Φ ∪ tsupport Ψ ⊆ Ω`) |
| `.const_mul` | `contDiff_const.mul`, `HasCompactSupport.mul_left`, `tsupport_mul_subset_right` |
| `.mul_left` | `hf.mul hΦ.1`, `hΦ.2.1.mul_left`, `tsupport_mul_subset_right` |

**`IsTestFunction.integrable`.** Let `K = tsupport Φ`. It is compact, and `μ K < ∞` by `hμ`.
- `Φ` is continuous and bounded (`Continuous.bounded_above_of_compact_support`), say `|Φ| ≤ C`.
- `Integrable Φ (μ.restrict K)` by `Integrable.of_bound` (the measure is finite: `isFiniteMeasure_restrict.2 (hμ …).ne`).
- `Φ = 0` off `K`, so `Integrable Φ μ` by `integrableOn_iff_integrable_of_support_subset (subset_tsupport Φ)`.

**`IsTestFunction.laplacian`.**
- `contDiff_laplacian` with `k = ⊤`: `((⊤ : ℕ∞) : WithTop ℕ∞) + 2 = ⊤`, so `hΦ.1` has the right type after
  `simp`/`norm_cast`.
- `hasCompactSupport_laplacian hΦ.2.1`.
- `(tsupport_laplacian_subset Φ).trans hΦ.2.2`.

**`isTestFunction_comp_sub_left`.**
- Smoothness: `hψ.comp (contDiff_const.sub contDiff_id)`.
- Support: `y ↦ x − y` is a homeomorphism, so `tsupport (fun y ↦ ψ (x − y)) = (x − ·)⁻¹' tsupport ψ`
  (`tsupport_comp_eq_preimage`, with `Homeomorph.subLeft x`). This is `⊆ {y | ‖x − y‖ ≤ R} = closedBall x R`
  (`mem_closedBall`, `dist_eq_norm`, `norm_sub_rev`), and `closedBall x R ⊆ Ω`.
- Compact support: a closed subset of the compact `closedBall x R` (`HasCompactSupport.intro'`, or
  `IsCompact.of_isClosed_subset`).

**`exists_isTestFunction_eq_one`.**
1. `exists_open_between_and_isCompact_closure hK hΩ hKΩ` gives an open `V` with `K ⊆ V`, `closure V ⊆ Ω` and
   `closure V` compact. (`E` is locally compact.)
2. `exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_V hK.isClosed hKV` gives a smooth `f` with
   `range f ⊆ Icc 0 1`, `support f = V`, and `f x = 1 ↔ x ∈ K`.
3. `tsupport f = closure V ⊆ Ω`, which is compact. Hence `IsTestFunction Ω f`.

**`integrable_mul_of_locallyIntegrableOn`.**
- `K := tsupport φ` is compact and `K ⊆ Ω`.
- `hu.integrableOn_compact_subset hφΩ hφc` gives `IntegrableOn u K`.
- `IntegrableOn.mul_continuousOn (hg := that) (hg' := hφ.continuousOn) hφc` gives `IntegrableOn (u * φ) K`.
- `u φ = 0` off `K`; conclude with `integrableOn_iff_integrable_of_support_subset`.

## 2. The `IsWeakLaplacian` API (section `Weak`)

**`IsWeakLaplacian.mono`.**
- Local integrability: `h.1.mono_set hΩ'`.
- A test function on `Ω'` is a test function on `Ω` (`IsTestFunction.mono`).

**`IsWeakLaplacian.congr_ae`.**
- *Local integrability.* Let `x ∈ Ω`. From `h.1 x hx` get `t ∈ 𝓝[Ω] x` with `IntegrableOn u t`. Then
  `t ∩ Ω ∈ 𝓝[Ω] x` (`inter_mem · self_mem_nhdsWithin`), and `IntegrableOn v (t ∩ Ω)` by `IntegrableOn.congr_fun_ae`.
  The needed equality `u =ᵐ[volume.restrict (t ∩ Ω)] v` comes from `ae_restrict_of_ae_restrict_of_subset inter_subset_right huv`.
- *Identity.* Fix a test function `Φ` with `K := tsupport Φ ⊆ Ω` closed.
  - `u ΔΦ = v ΔΦ` a.e.:
    - on `K`, since `huv` restricts to `K` (`ae_restrict_of_ae_restrict_of_subset hΦ.2.2`) and `K` is measurable
      (`ae_restrict_iff'`);
    - off `K`, since `ΔΦ = 0` there (`laplacian_eq_zero_of_notMem_tsupport`).
  - Then `integral_congr_ae`. No measurability of `Ω` is needed.

**`IsWeakLaplacian.congr_measure`.** For a test function `Φ`:
`∫ Φ ∂μ = ∫ x in Ω, Φ x ∂μ = ∫ Φ ∂(μ.restrict Ω) = ∫ Φ ∂(ν.restrict Ω) = ∫ Φ ∂ν`.
This uses `setIntegral_eq_integral_of_forall_compl_eq_zero` (no measurability needed: `Φ = 0` off `Ω` because
`support Φ ⊆ tsupport Φ ⊆ Ω`).

**`isWeakLaplacian_zero_iff`.** `integral_zero_measure`.

**`IsWeakLaplacian.add`.**
- Local integrability: `LocallyIntegrableOn.add`.
- For a test function `Φ`:
  - `∫ (u + v) ΔΦ = ∫ u ΔΦ + ∫ v ΔΦ` (`integral_add`). Both are integrable by
    `integrable_mul_of_locallyIntegrableOn` with `φ = ΔΦ` (continuous, compact support, `tsupport ⊆ Ω`).
  - `∫ Φ ∂(μ + ν) = ∫ Φ ∂μ + ∫ Φ ∂ν` (`integral_add_measure`), with integrability from
    `IsTestFunction.integrable hμ` and `IsTestFunction.integrable hν`.

**`IsWeakLaplacian.add_zero`.** As `add`, but the target is `μ`: `∫ (u + v)ΔΦ = ∫ Φ dμ + 0`.

**`IsWeakLaplacian.const_mul`.**
- `∫ c u ΔΦ = c ∫ u ΔΦ` (`integral_const_mul` after reassociating).
- `∫ Φ ∂((c : ℝ≥0∞) • μ) = c • ∫ Φ ∂μ` (`integral_smul_measure`, `ENNReal.coe_toReal`).
- Local integrability: `LocallyIntegrableOn.smul` with the scalar `(c : ℝ)` and `smul_eq_mul`
  (`LocallyIntegrableOn.const_mul` does not exist, rv1 F5).

**`IsWeakLaplacian.sub`.**
- Local integrability: `.sub`.
- `∫ (u − v)ΔΦ = ∫ Φ dμ − ∫ Φ dμ = 0` (`integral_sub`, integrability as in `add`). No integrability of `Φ` with
  respect to `μ` is needed.

## 3. Smooth functions

**`integral_mul_laplacian_of_contDiffOn`.** `integral_mul_laplacian_eq hΩ hu (hΦ.contDiff (k := 2)) hΦ.2.1 hΦ.2.2` (M01).

**`isWeakLaplacian_of_contDiffOn`.** Let `f := Ω.indicator (fun x ↦ ENNReal.ofReal (Δ u x))`.
1. *Measurability of `f`.* `f = Ω.piecewise (ofReal ∘ Δu) 0`. `continuousOn_laplacian hΩ hu` gives continuity on
   `Ω`. Apply `ContinuousOn.measurable_piecewise` with `continuousOn_const` on `Ωᶜ` and `hΩ.measurableSet`.
2. *Local integrability of `u`.* `hu.continuousOn.locallyIntegrableOn hΩ.measurableSet`.
3. *Identity.* For a test function `Φ`:
   - `∫ Φ ∂(volume.withDensity f) = ∫ (f x).toReal • Φ x`, by `integral_withDensity_eq_integral_toReal_smul`
     (`f` measurable, `f < ∞` everywhere).
   - `(f x).toReal = Ω.indicator (Δ u) x`, by `ENNReal.toReal_ofReal (hΔ x hx)`.
   - `Ω.indicator (Δ u) x * Φ x = Δ u x * Φ x`, since `Φ = 0` off `Ω`.
   - Conclude with `integral_mul_laplacian_of_contDiffOn`.

**`withDensity_laplacian_lt_top`.**
- `withDensity_apply_le` / `withDensity_apply'` give `≤ ∫⁻_K f`.
- `Δ u` is continuous on the compact `K ⊆ Ω` (`continuousOn_laplacian`), hence bounded by `C`
  (`IsCompact.exists_bound_of_continuousOn`).
- So `∫⁻_K f ≤ ofReal C · volume K < ∞` (`setLIntegral_mono`, `setLIntegral_const`, `hK.measure_lt_top`).

**`isWeakLaplacian_zero_of_harmonicOnNhd`.**
- `hu.contDiffOn` (`HarmonicOnNhd.contDiffOn`) gives `C²` on `Ω`.
- `Δ u x = 0` for `x ∈ Ω` (`(hu x hx).2.self_of_nhds`).
- Green's identity gives `∫ u ΔΦ = ∫ Δu Φ = 0` (`integral_congr_ae`: the integrand is `0` on `Ω` and off `Ω`).
- Local integrability as above. Conclude with `isWeakLaplacian_zero_iff`.

**`harmonicOnNhd_of_isWeakLaplacian_zero`** (`Ω` open, `u ∈ C²(Ω)`, weakly harmonic).
- For a test function `Φ`: `∫ Φ • Δu = ∫ Δu Φ = ∫ u ΔΦ = 0` (`integral_mul_laplacian_of_contDiffOn`, `h.2`,
  `integral_zero_measure`, `smul_eq_mul`, `mul_comm`).
- `Δu` is continuous on `Ω` (`continuousOn_laplacian`), so it is locally integrable on `Ω`
  (`ContinuousOn.locallyIntegrableOn hΩ.measurableSet`).
- `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hΩ` gives `Δu = 0` a.e. on `Ω`. For a smooth compactly
  supported `g` with `tsupport ⊆ Ω`, `g` is a test function.
- `Measure.eqOn_open_of_ae_eq` (both sides continuous on `Ω`) gives `Δu = 0` on `Ω`.
- For `x ∈ Ω`, `HarmonicAt u x`:
  - `ContDiffAt ℝ 2 u x`, from `hu.contDiffAt (hΩ.mem_nhds hx)`;
  - `Δu =ᶠ[𝓝 x] 0`, since `Ω ∈ 𝓝 x`.

## 4. Mollified solutions

**`isOpen_setOf_closedBall_subset`** (stated for a finite-dimensional real normed space).
`Metric.isOpen_iff`. Let `closedBall x R ⊆ Ω`.
- If `R < 0`, `closedBall y R = ∅` for every `y`, so the set is `univ` near `x`.
- If `R ≥ 0`, `(isCompact_closedBall x R).exists_cthickening_subset_open hΩ` gives `δ > 0` with
  `closedBall x (R + δ) ⊆ Ω` (`cthickening_closedBall`). For `y ∈ ball x δ`,
  `closedBall y R ⊆ closedBall x (R + δ)` (`closedBall_subset_closedBall'`, `dist_comm`).

**`IsWeakLaplacian.laplacian_mollify`** (`Ω` open, `0 < R`, `B̄(x,R) ⊆ Ω`).
1. `laplacian_mollify hΩ h.1 hR hx` (M01) gives `Δ(mollify R u) x = ∫ Δη_R(x − y) u(y) dy`.
2. `laplacian_comp_sub_left`: `Δη_R(x − y) = Δ_y[η_R(x − y)]`. So the integral is `∫ u(y) ΔΦ(y) dy` with
   `Φ := fun y ↦ η_R(x − y)` (`mul_comm`).
3. `Φ` is a test function on `Ω` by `isTestFunction_comp_sub_left (contDiff_mollifier R) (tsupport_mollifier_subset hR) hx`.
4. `h.2 Φ` gives `= ∫ η_R(x − y) dμ(y)`.

**`IsWeakLaplacian.isWeakLaplacian_mollify`.** Let `Ω_R := {x | closedBall x R ⊆ Ω}`, which is open by the
previous lemma.
- `mollify R u` is `C^∞` at each point of `Ω_R` (`contDiffAt_mollify`), hence `ContDiffOn ℝ 2` on `Ω_R`
  (`ContDiffAt.contDiffWithinAt`, `.of_le`).
- `Δ(mollify R u) = ∫ η_R(· − y) dμ ≥ 0` on `Ω_R` (`IsWeakLaplacian.laplacian_mollify`, `integral_nonneg`,
  `mollifier_nonneg`).
- `isWeakLaplacian_of_contDiffOn` gives the claim with density `Ω_R.indicator (ofReal ∘ Δ(mollify R u))`.
- This density equals `Ω_R.indicator (fun x ↦ ofReal (∫ η_R(x − y) dμ(y)))` (`Set.indicator_congr`), so the
  measures coincide.

---

## 5. `MeanValue.lean`: the two-radii kernel and identity

Notation: `ψ_{r,R} = twoRadiiKernel r R = Γ_R − Γ_r`.

| lemma | proof |
|---|---|
| `contDiff_twoRadiiKernel` | `(contDiff_fundSolReg R).sub (contDiff_fundSolReg r)` |
| `laplacian_twoRadiiKernel` | `ContDiffAt.laplacian_sub` (both `C²`) and `laplacian_fundSolReg` twice |
| `twoRadiiKernel_nonneg` | `sub_nonneg.2 (fundSolReg_mono hr hrR z)` |
| `twoRadiiKernel_eq_zero` | `fundSolReg_eq_fundSol` at both radii (`r ≤ R ≤ ‖z‖`) |
| `tsupport_twoRadiiKernel_subset` | `closure_minimal`: `support ⊆ {‖z‖ < R} ⊆ closedBall 0 R` (contrapositive of `twoRadiiKernel_eq_zero`); `isClosed_closedBall` |
| `twoRadiiKernel_anti` | `Γ_{r'} ≤ Γ_r` (`fundSolReg_mono hr' hr'r`), so `Γ_R − Γ_r ≤ Γ_R − Γ_{r'}` |
| `twoRadiiKernel_eq_of_le` | `fundSolReg_eq_fundSol hr hz` for `Γ_r` |

**`IsWeakLaplacian.mollify_sub_mollify`** (every `x` with `B̄(x,R) ⊆ Ω`, `0 < r ≤ R`).
1. `Φ(y) := ψ_{r,R}(x − y)` is a test function on `Ω`, by `isTestFunction_comp_sub_left` with
   `contDiff_twoRadiiKernel`, `tsupport_twoRadiiKernel_subset hr hrR` and `hx`.
2. `h.2 Φ` gives `∫ u ΔΦ = ∫ Φ dμ`.
3. `ΔΦ(y) = (Δψ_{r,R})(x − y) = η_R(x − y) − η_r(x − y)`, by `laplacian_comp_sub_left` and
   `laplacian_twoRadiiKernel`.
4. Therefore `∫ u ΔΦ = mollify R u x − mollify r u x`, by `integral_sub` and `mul_sub`.
   - `u` is integrable on `closedBall x R` (`h.1.integrableOn_compact_subset hx (isCompact_closedBall x R)`), and
     hence on `closedBall x r ⊆ closedBall x R`.
   - The two integrands are integrable by `integrable_mollifier_mul`.

**`IsWeakLaplacian.ofReal_mollify_sub_mollify`.**
- Apply `ENNReal.ofReal` to the identity.
- `ofReal_integral_eq_lintegral_ofReal`: `Φ` is `μ`-integrable by `IsTestFunction.integrable hμ`, and `Φ ≥ 0`
  by `twoRadiiKernel_nonneg`.

**`IsWeakLaplacian.mollify_mono`.** From the identity and `integral_nonneg` (the kernel is `≥ 0`). This holds
whatever the integrability: the Bochner integral of a nonnegative function is `≥ 0`.

**`IsWeakLaplacian.mollify_eq_of_zero`.** The identity with `μ = 0` and `integral_zero_measure`.

## 6. The kernel `ψ_{0,R}`

`meanValueKernel R z := ⨆ r ∈ Ioc 0 R, ofReal (ψ_{r,R} z)`.

**`ofReal_twoRadiiKernel_le_meanValueKernel`.** `le_iSup₂ (f := …) r ⟨hr, hrR⟩`.

**`iSup_ofReal_twoRadiiKernel_eq`** (`R > 0`). Let `r_k := R/(k+1) ∈ (0, R]`.
- `≤`: each term is bounded by the previous lemma.
- `≥` (`iSup₂_le`): for `r ∈ (0, R]`, choose `k` with `R/(k+1) ≤ r` (`exists_nat_gt (R/r)`); then
  `ψ_{r,R}(z) ≤ ψ_{r_k,R}(z)` by `twoRadiiKernel_anti`.

**`le_twoRadiiKernel_zero`** (`r > 0`).
- Let `e` be a unit vector (`Nontrivial E`, `NormedSpace.sphere_nonempty`) and `z_k := (r/(k+1)) • e`, so that
  `z_k ≠ 0`, `‖z_k‖ ≤ r` and `z_k → 0`.
- `ψ_{r,R}` is continuous (`contDiff_twoRadiiKernel`), so `ψ_{r,R}(z_k) → ψ_{r,R}(0)`.
- Conclude with `ge_of_tendsto'`.

**`meanValueKernel_of_ne`** (`R > 0`, `z ≠ 0`).
- *Upper bound.* For every `r ∈ (0, R]`, `ψ_{r,R}(z) ≤ Γ_R(z) − Γ(z)`, since `Γ ≤ Γ_r` (`fundSol_le_fundSolReg`).
- *Attained.* At `r₀ := min R ‖z‖ ∈ (0, R]`, `ψ_{r₀,R}(z) = Γ_R(z) − Γ(z)` (`twoRadiiKernel_eq_of_le`).
- Conclude with `le_antisymm (iSup₂_le …) (le_iSup₂_of_le r₀ ⟨…⟩ le_rfl)` and `ENNReal.ofReal_le_ofReal`.

**`meanValueKernel_zero`** (`n ≥ 2`, `R > 0`).
- `Nontrivial E` from `n ≥ 2` (`Module.nontrivial_of_finrank_pos`).
- For `r ∈ (0, R]`, `ψ_{r,R}(0) = Γ_R(0) − Γ_r(0) ≥ Γ_R(0) − G(r²)` (`fundSolReg_le` at `x = 0`, `‖0‖ ≤ r`).
- `G(r²) → −∞` as `r → 0⁺`:
  - `n = 2`: `log(r²)/(2σ₂)`;
  - `n ≥ 3`: `−r^{2−n}/((n−2)σ_n)` (`Real.tendsto_log_nhdsGT_zero`, `tendsto_rpow_neg_nhdsGT_zero`).
- Hence the supremum is `⊤` (`iSup_eq_top`, or `ENNReal.eq_top_of_forall_nnreal_le`).

**`meanValueKernel_eq_zero`** (`R ≤ ‖z‖`; no sign condition on `R`, since for `R ≤ 0` the index set is empty).
Every term is `ofReal 0 = 0` (`twoRadiiKernel_eq_zero`, `r ≤ R ≤ ‖z‖`).
Then `iSup₂_eq_bot` (with `ENNReal.bot_eq_zero`), or `ENNReal.iSup_eq_zero` twice, or `le_antisymm (iSup₂_le …)`.

**`measurable_meanValueKernel`** (no hypotheses).
- Each `z ↦ ofReal (ψ_{r,R} z)` is continuous (`ENNReal.continuous_ofReal.comp (contDiff_twoRadiiKernel r R).continuous`),
  hence lower semicontinuous.
- `lowerSemicontinuous_biSup` makes the supremum lower semicontinuous.
- `LowerSemicontinuous.measurable` concludes.

**`tendsto_ofReal_twoRadiiKernel`** (`R > 0`). Let `f r := ofReal (ψ_{r,R} z)`, antitone on `(0, R]`
(`twoRadiiKernel_anti`, `ENNReal.ofReal_le_ofReal`). Use `tendsto_order.2`:
- for `b < meanValueKernel R z`, pick `r₀ ∈ (0, R]` with `b < f r₀` (`lt_biSup_iff`); then `b < f r` for
  `r ∈ (0, r₀]`, which is eventually true in `𝓝[>] 0` (`Ioc_mem_nhdsGT`, or `Ioo_mem_nhdsGT`);
- for `b > meanValueKernel R z`, `f r ≤ meanValueKernel R z < b` for `r ∈ (0, R]` (`le_iSup₂`).

**`meanValueKernel_mono`** (`0 < R ≤ R'`). For `r ∈ (0, R]`:
- `ψ_{r,R}(z) ≤ ψ_{r,R'}(z)`, since `Γ_R ≤ Γ_{R'}` (`fundSolReg_mono`);
- `r ∈ (0, R']`.

So `iSup₂_le fun r hr ↦ le_iSup₂_of_le r ⟨hr.1, hr.2.trans hRR'⟩ (ofReal_le_ofReal …)`.

**`exists_le_meanValueKernel_lintegral`** (`τ < 1`; no lower bound on `τ`, rv1 F2). Take
`c := σ_n⁻¹ (1 − m_1(τ))`, where `m_1(τ) = ∫_{B(0,τ)} η_1 < 1` (`integral_ball_mollifier_one_lt_one`, which
needs only `τ < 1`; for `τ ≤ 0` the ball is empty and `m_1(τ) = 0`). So `c > 0` (`sphereArea_pos`). Fix `R > 0`
and `z` with `‖z‖ < τR`. Then `0 ≤ ‖z‖ < τR` forces `τR > 0`, hence `τ > 0`: for `τ ≤ 0` the statement is
vacuous, and `0 < τ` is available below without being a hypothesis (`pos_of_mul_pos_left`-style from
`0 < τ * R`, `R > 0`).

*Case `z ≠ 0`.*
- `meanValueKernel R z = ofReal(Γ_R(z) − Γ(z))` (`meanValueKernel_of_ne`).
- By the master formula (`fundSolReg_sub_fundSol_eq`), `Γ_R(z) − Γ(z) = σ⁻¹ ∫_{‖z‖}^{R} s^{1−n}(1 − m_R(s)) ds`.
- Split at `τR` (`intervalIntegral.integral_add_adjacent_intervals`). The part on `[τR, R]` is `≥ 0`.
- On `[‖z‖, τR]`: `m_R(s) ≤ m_R(τR) = m_1(τ)`. This uses `setIntegral_mono_set` (`ball_subset_ball`, `η ≥ 0`) and
  `integral_ball_mollifier_scale` with `R · τ`. So `1 − m_R(s) ≥ 1 − m_1(τ)`.
- Hence `Γ_R(z) − Γ(z) ≥ c ∫_{‖z‖}^{τR} s^{1−n} ds` (`intervalIntegral.integral_mono_on`).
- Finally `ofReal c · ∫⁻_{Ioo ‖z‖ (τR)} (ofReal s)^{1−n} = ofReal (c ∫_{‖z‖}^{τR} s^{1−n} ds)`:
  - `ENNReal.ofReal_rpow_of_pos` on `s > 0`;
  - `ofReal_integral_eq_lintegral_ofReal` (continuous integrand on `[‖z‖, τR] ⊆ (0, ∞)`);
  - `integral_Ioc_eq_integral_Ioo`, `intervalIntegral.integral_of_le`;
  - `ENNReal.ofReal_mul`.

*Case `z = 0`* (rv1 F9: no monotone convergence needed). `n ≥ 1` since `E` is nontrivial.
- `n ≥ 2`: the right side is `⊤` (`meanValueKernel_zero hn hR`), and `le_top` finishes.
- `n = 1`: then `1 − n = 0`, `(ofReal s)^0 = 1` (`ENNReal.rpow_zero`), and the left side is
  `ofReal c · volume (Ioo 0 (τR)) = ofReal (c τR)` (`setLIntegral_const`, `Real.volume_Ioo`, `ENNReal.ofReal_mul`).
  For each `r ∈ (0, τR)`, use the helper `le_twoRadiiKernel_zero`: `ψ_{r,R}` is continuous, and for
  `0 < ‖z'‖ ≤ r` (where `Γ_r ≠ Γ` in general, so `twoRadiiKernel_eq_of_le`, which needs `r ≤ ‖z'‖`, does not
  apply) write `ψ_{r,R}(z') = (Γ_R − Γ)(z') − (Γ_r − Γ)(z')` and use the master formula
  `fundSolReg_sub_fundSol_eq` for both terms (`z' ≠ 0`, `r, R > 0`):
  `σ ψ_{r,R}(z') = ∫_{‖z'‖}^{r} s^{1−n}(m_r(s) − m_R(s)) ds + ∫_{r}^{R} s^{1−n}(1 − m_R(s)) ds`
  (`intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_sub`; continuous integrands).
  The first integral is `≥ 0`, since `m_R(s) ≤ m_r(s)` for `r ≤ R` (`integral_ball_mollifier_antitone`) and
  `s^{1−n} ≥ 0`; in the second, the part over `[τR, R]` is `≥ 0` and on `[r, τR]` one has
  `1 − m_R(s) ≥ 1 − m_1(τ)` as in case 1. Hence `ψ_{r,R}(z') ≥ c ∫_r^{τR} s^{1−n} ds`, which is `c (τR − r)` for
  `n = 1` (the same bound holds for every `n`). So `ψ_{r,R}(0) ≥ c(τR − r)` and
  `meanValueKernel R 0 ≥ ofReal (c(τR − r))` (`ofReal_twoRadiiKernel_le_meanValueKernel`, `r ≤ R`). Letting
  `r → 0⁺` (`ge_of_tendsto` with `ENNReal.continuous_ofReal`, or `le_of_forall_lt` on `ofReal (cτR)`) gives
  `meanValueKernel R 0 ≥ ofReal (c τR)`.
(The names `lintegral_iUnion_mono`, `MeasureTheory.tendsto_setLIntegral_of_monotone` of an earlier version do not
exist; rv1 F5.)

**`exists_le_meanValueKernel_rpow`** (`0 < τ < 1`; `hτ0` is used here, through `τ'/τ > 1`). Let
`τ' := (1 + τ)/2 ∈ (τ, 1)` and take `c'` from the previous lemma for `τ'`
(`exists_le_meanValueKernel_lintegral (τ := τ') hτ'1`, one argument since rv1 F2). Let `κ := ∫_1^{τ'/τ} σ^{1−n} dσ > 0`, and set `c := c' κ`. For `0 < ‖z‖ < τR`:
- substitute `s = ‖z‖σ`: `∫_{‖z‖}^{τ'R} s^{1−n} ds = ‖z‖^{2−n} ∫_1^{τ'R/‖z‖} σ^{1−n} dσ ≥ ‖z‖^{2−n} κ`, because
  `τ'R/‖z‖ ≥ τ'/τ` (`intervalIntegral.integral_comp_mul_left`, `Real.mul_rpow`, `intervalIntegral.integral_mono_interval`
  with a nonnegative integrand);
- `‖z‖ₑ^{2−n} = ofReal(‖z‖^{2−n})` (`enorm_eq_nnnorm`, `ENNReal.ofReal_rpow_of_pos`).

For `z = 0`:
- `n ≥ 2`: the right side is `⊤` (`meanValueKernel_zero`);
- `n = 1`: the left side is `c · 0 = 0`.

**`tendsto_meanValueKernel_atTop_of_three_le`** (`n ≥ 3`, `z ≠ 0`).
- For `R > 0`, `meanValueKernel R z = ofReal(Γ_R(z) − Γ(z))`.
- Scaling: `Γ_R(z) = R^{2−n} Γ_1(R⁻¹ z)`, by `fundSolReg_sub_fundSol_smul` and `fundSol_smul_of_ne_two` (`n ≠ 2`).
- `Γ_1` is continuous, so `Γ_1(R⁻¹z) → Γ_1(0)`, while `R^{2−n} → 0` (`tendsto_rpow_neg_atTop`). Hence `Γ_R(z) → 0`.
- `ENNReal.continuous_ofReal` finishes.

**`tendsto_meanValueKernel_atTop_of_eq_two`** (`n = 2`).
- `z = 0`: eventually `⊤` (`meanValueKernel_zero`).
- `z ≠ 0`: by `exists_le_meanValueKernel_lintegral (τ := 1/2) (by norm_num)`,
  `meanValueKernel R z ≥ c ∫⁻_{Ioo ‖z‖ (R/2)} s^{−1} = c · ofReal(log(R/(2‖z‖)))` for `R > 2‖z‖`. This tends to `∞`
  (`Real.tendsto_log_atTop`), and `tendsto_atTop_mono` / `ENNReal` order finish.

---

## 7. The a.e. identity and the mean-value inequalities

**`IsWeakLaplacian.ae_mollify_sub_eq_lintegral`.**

*Exceptional set.*
- `h.1.mono_set interior_subset` gives `LocallyIntegrableOn u (interior Ω)`.
- `ae_tendsto_mollify isOpen_interior` gives: for a.e. `x`, if `x ∈ interior Ω` then `mollify r u x → u x` as `r → 0⁺`.
- Filter upwards in this set. Let `x` be such a point and let `R > 0` with `closedBall x R ⊆ Ω`. Then
  `x ∈ interior Ω`, since `ball x R ⊆ Ω` is open (`interior_maximal`, `mem_ball_self`).

*Sequence* (helper `iSup_ofReal_twoRadiiKernel_eq`).
- Let `r_k := R/(k+1)`. Then `r_k ∈ (0, R]`, `r_k → 0⁺` (`tendsto_nhdsWithin_iff`), and `r_k` is antitone.
- Put `F_k(y) := ofReal(ψ_{r_k,R}(x − y))`. It is monotone in `k` (`twoRadiiKernel_anti`) and measurable (continuous).
- `⨆_k F_k(y) = meanValueKernel R (x − y)`:
  - `≤` is clear;
  - `≥`: for `r ∈ (0,R]` choose `k` with `r_k ≤ r` and use `twoRadiiKernel_anti`.

*Identity.*
- `ofReal(mollify R u x − mollify r_k u x) = ∫⁻ F_k dμ` (`ofReal_mollify_sub_mollify` with `hμ`).
- *Right side.* `lintegral_iSup` gives `∫⁻ F_k ↑ ∫⁻ meanValueKernel R (x − ·) dμ`, so `tendsto_atTop_iSup` applies.
- *Left side.* `mollify r_k u x → u x`, so the left side tends to `ofReal(mollify R u x − u x)`
  (`ENNReal.continuous_ofReal`, `tendsto_const_nhds.sub`).
- `tendsto_nhds_unique` gives the equality.
- *Inequality `u x ≤ mollify R u x`.* `mollify r_k u x ≤ mollify R u x` (`mollify_mono`), and pass to the limit
  (`le_of_tendsto'`).

**`exists_ae_lintegral_edist_rpow_le`.** Take `c` from `exists_le_meanValueKernel_rpow hτ0 hτ1`. Given
`Ω u μ h hμ`, filter upwards in `h.ae_mollify_sub_eq_lintegral hμ`. For `R` with `0 < R` and `B̄(x,R) ⊆ Ω`:

`ofReal c · ∫⁻_{B(x,τR)} edist x y^{2−n} dμ`
- `= ∫⁻_{B(x,τR)} ofReal c · ‖x − y‖ₑ^{2−n} dμ`, by `lintegral_const_mul'` (`ofReal c ≠ ⊤`) and `eDist_eq_eNorm_sub` (`edist_eq_enorm_sub` is deprecated);
- `≤ ∫⁻_{B(x,τR)} meanValueKernel R (x − y) dμ`, by `setLIntegral_mono` (measurable right side) with `‖x − y‖ < τR`
  on the ball (`mem_ball`, `dist_eq_norm`, `norm_sub_rev`);
- `≤ ∫⁻ meanValueKernel R (x − y) dμ`, by `setLIntegral_le_lintegral`;
- `= ofReal(mollify R u x − u x)`.

**`lintegral_measure_ball_mul_rpow_eq`** (Tonelli; `SFinite μ`; stated for a general real normed space `F` with
`OpensMeasurableSpace F`, since no Lebesgue measure is involved). Write `w(t) := (ofReal t)^{1−n}`.
1. `μ (ball x t) = ∫⁻ y, (ball x t).indicator 1 y ∂μ` (`lintegral_indicator_one measurableSet_ball`). So the left
   side is `∫⁻_{t ∈ Ioo 0 ρ} ∫⁻_y 𝟙[‖x − y‖ < t] w(t) dμ dt` (`lintegral_const_mul`; note `y ∈ ball x t ↔ ‖x − y‖ < t`).
2. Swap with `lintegral_lintegral_swap`: `volume.restrict (Ioo 0 ρ)` is s-finite, and `μ` is s-finite. The
   integrand `(t, y) ↦ 𝟙[dist y x < t] w(t)` is measurable: the set `{p : ℝ × F | dist p.2 x < p.1}` is
   measurable by
   `measurableSet_lt ((continuous_id.dist continuous_const).measurable.comp measurable_snd) measurable_fst`
   (compiled; it needs only `OpensMeasurableSpace F` and the second countability of `ℝ`; "the set is open" would
   need `OpensMeasurableSpace (ℝ × F)`, i.e. second countability of `F`, which a general normed space lacks,
   rv1 F6), and `w` is measurable.
3. For fixed `y`, `∫⁻_{t ∈ Ioo 0 ρ} 𝟙[‖x − y‖ < t] w(t) = ∫⁻_{Ioo ‖x−y‖ ρ} w`, since `‖x − y‖ ≥ 0`
   (`setLIntegral_indicator`, `Ioo_inter_Ioi`). This vanishes when `‖x − y‖ ≥ ρ` (empty interval). So the outer
   integral equals `∫⁻ y in ball x ρ, …`.
4. If `ρ ≤ 0`, both sides are `0`. No hypothesis on `ρ` is needed.

**`exists_ae_lintegral_measure_ball_le`** (`τ < 1`; rv1 F2). Take `c` from
`exists_le_meanValueKernel_lintegral hτ1`. Fix `x` in the a.e. set of the identity, and `R`. (For `τ ≤ 0`,
`Ioo 0 (τR) = ∅` and the left side is `0`; the argument below covers this case too.) Let
`ν := μ.restrict (ball x (τR))`, a finite measure: `ν univ = μ (ball x (τR)) ≤ μ (closedBall x R) < ∞` by `hμ`
(`ball x (τR) ⊆ closedBall x R` since `τ < 1`).
1. For `t ∈ Ioo 0 (τR)`, `μ (ball x t) = ν (ball x t)` (`Measure.restrict_apply measurableSet_ball`,
   `inter_eq_left.2 (ball_subset_ball …)`). So the left integral equals the one with `ν`
   (`setLIntegral_congr_fun`).
2. `lintegral_measure_ball_mul_rpow_eq ν x (τR)` turns it into `∫⁻_{y ∈ B(x,τR)} ∫⁻_{Ioo ‖x−y‖ τR} w ∂ν`. Since
   `ν.restrict (ball x (τR)) = ν`, this is `∫⁻_{B(x,τR)} … ∂μ`.
3. Multiply by `ofReal c` (`lintegral_const_mul'`). The kernel bound gives
   `≤ ∫⁻_{B(x,τR)} meanValueKernel R (x − y) dμ ≤ ∫⁻ meanValueKernel R (x − y) dμ = ofReal(mollify R u x − u x)`.

## 8. Weyl, mean-value property, Liouville

**`IsWeakLaplacian.exists_harmonic_ae_eq`** (`Ω` open, `μ = 0`). This follows the vendored 2D proof
`OC.exists_harmonicOnNhd_ae_eq_of_weakHarmonic_aux` (`OrtegaCerdaMultipliers/Potential/Weyl.lean`, l. 340).

*Choice of radii.* For `x ∈ Ω` choose `r x > 0` with `closedBall x (r x) ⊆ Ω` (`Metric.isOpen_iff`, half the
radius; `choose!`). Define `v x := mollify (r x) u x`.

(i) *Local formula.* Let `x₀ ∈ Ω` and `ρ := r x₀ / 2`. For `x ∈ ball x₀ ρ`:
- `closedBall x ρ ⊆ closedBall x₀ (r x₀) ⊆ Ω`, and `closedBall x (r x) ⊆ Ω`.
- So both radii `r x` and `ρ` are admissible at `x`. `IsWeakLaplacian.mollify_eq_of_zero`, applied with
  `min ≤ max` (the larger radius is admissible), gives `mollify (r x) u x = mollify ρ u x`.
- Hence `v =ᶠ[𝓝 x₀] mollify ρ u`.

(ii) *Smoothness.* `contDiffAt_mollify hΩ h.1 (half_pos …) (closedBall x₀ ρ ⊆ Ω)` and
`ContDiffAt.congr_of_eventuallyEq` give `ContDiffAt ℝ ⊤ v x₀`. Hence `ContDiffOn ℝ ⊤ v Ω`.

(iii) *`u = v` a.e. on `Ω`.*
- Filter upwards in `ae_tendsto_mollify hΩ h.1`.
- For such `x ∈ Ω`, `mollify r u x = mollify (r x) u x = v x` for `0 < r ≤ r x` (`mollify_eq_of_zero`). So the
  limit `u x` equals `v x` (`tendsto_nhds_unique` with an eventually constant function).
- Convert with `ae_restrict_iff' hΩ.measurableSet`.

(iv) *Harmonicity* (this is the helper `harmonicOnNhd_of_isWeakLaplacian_zero` of §3, applied to `v`).
- `IsWeakLaplacian Ω v 0` (`h.congr_ae`, from (iii)).
- For a test function `Φ`: `∫ Φ • Δv = ∫ v ΔΦ = 0` (`integral_mul_laplacian_of_contDiffOn`, `mul_comm`).
- `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hΩ` (with `Δ v` locally integrable on `Ω`, being continuous
  there: `continuousOn_laplacian`) gives `Δ v = 0` a.e. on `Ω`.
- `Measure.eqOn_open_of_ae_eq` (both sides continuous on `Ω`) gives `Δ v = 0` on `Ω`.
- Hence `HarmonicAt v x` for `x ∈ Ω`: `ContDiffAt ℝ 2` from (ii), and `Δ v =ᶠ[𝓝 x] 0` on the open `Ω`.

**`mollify_eq_of_harmonicOnNhd`.**
- `isWeakLaplacian_zero_of_harmonicOnNhd hΩ hv` and `mollify_eq_of_zero` give `mollify r v x = mollify R v x` for
  `r ∈ (0, R]`.
- `tendsto_mollify_of_continuousAt hR` (with `v` continuous on the compact `closedBall x R ⊆ Ω`, hence integrable
  there, and continuous at `x`) gives `mollify r v x → v x`.
- Uniqueness of limits.

**`IsWeakLaplacian.ae_eq_zero_of_memLp`.**
- Weyl on `Ω = univ` gives `w` smooth and harmonic with `u = w` a.e. (`Measure.restrict_univ`).
- `w ∈ L^p` by `MemLp.ae_eq`.
- For every `x` and `R > 0`: `w x = mollify R w x` (`mollify_eq_of_harmonicOnNhd`, `closedBall x R ⊆ univ`), and
  `mollify R w x → 0` (`tendsto_mollify_atTop_of_memLp`). So `w = 0` and `u =ᵐ 0`.

**`eq_zero_of_harmonicOnNhd_of_memLp`.** Same argument, without Weyl: `funext`.

---

## 9. How the consumers use this module

**M07 (§3.3, (a) ⇒ (b)).** Let `λ ∈ (0,1)`, `τ := √λ`, and take `c` from `exists_ae_lintegral_edist_rpow_le`.
For `x ∈ Ω`, let `R := √λ δ(x) < δ(x)`. Then:
- `closedBall x R ⊆ Ω` (`closedBall_subset_of_lt_bdist`);
- `τR = λδ(x)`, so the left side is `ofReal c · localPotential Ω λ μ x`;
- for a.e. `x ∈ Ω`, `ofReal c · T_λμ(x) ≤ ofReal(u*η_R(x) − u(x)) ≤ ‖u*η_R(x)‖ₑ + ‖u x‖ₑ`;
- `‖u*η_R(x)‖ₑ ≤ ofReal(c_E R^{−n}) ∫⁻_{B(x,R)} ‖u‖ₑ` (`enorm_mollify_le`).

No measurability of `x ↦ u*η_{R(x)}(x)` is needed: `lintegral_mono` works for arbitrary functions.

**M10 (Theorem 3.5, necessity of (2)).** Let `|u| ≤ M` a.e. on `Ω`. Then:
- `mollify R u x ≤ M` (`integral_mono_ae`, `∫ η = 1`);
- `exists_ae_lintegral_measure_ball_le hτ1` (one hypothesis on `τ` since rv1 F2) gives
  `ofReal c ∫_0^{τR} μ(B(x,t)) t^{1−n} dt ≤ ofReal(2M)` for a.e. `x` and every admissible `R`;
- let `R ↑ δ(x)` (monotone convergence in the upper limit);
- the left side is lower semicontinuous in `x` (as in M00 §4), so the bound holds for every `x ∈ Ω`: an lsc
  function bounded a.e. by `C` on an open set is bounded everywhere there, since `{f > C}` is open and null.

**M11 (§2).** On `Ω = univ` with `u ∈ L^p(E)`, `μ` finite on compact sets (the inline hypothesis
`hμ : ∀ K, IsCompact K → μ K < ∞`, not `IsRadonOn`), `p < ∞`:
- `∫⁻ meanValueKernel R (x − y) dμ(y) = ofReal(mollify R u x − u x)` for a.e. `x` and all `R > 0`;
- as `R → ∞`, the right side tends to `ofReal(−u x)` (`tendsto_mollify_atTop_of_memLp`);
- the left side increases (`meanValueKernel_mono`, monotone convergence along `R = k + 1`) to
  `∫⁻ sup_k ψ_{0,k+1}(x − y) dμ(y)`, and the kernel supremum is:
  - `ofReal(c_n)‖z‖ₑ^{2−n}` when `n ≥ 3` (`tendsto_meanValueKernel_atTop_of_three_le` for `z ≠ 0`; at `z = 0`
    both sides are `∞`, by `meanValueKernel_zero` and `0 ^ (2 − n) = ∞`, so no discussion of atoms of `μ` is
    needed);
  - `∞` for every `z` when `n = 2` (`tendsto_meanValueKernel_atTop_of_eq_two`).

  Hence `−u = c_n T₂μ` a.e. (`n ≥ 3`), respectively `ofReal(−u x) = ∞ · μ(E)` a.e., which forces `μ(E) = 0` and
  then `ofReal(−u x) = 0`, i.e. `u = 0` a.e. directly, with `u ≤ 0` (`n = 2`; no Liouville needed).
- The claim `p > n/(n−2)` is then M11's own estimate.
- For `u ∈ L^∞` (M11's `exists_subharmonic_Linfty_iff`, rv4 F5) the same identity is used with the uniform bound
  `ofReal(mollify R u x − u x) ≤ ofReal((c_E|B₁| + 1)‖u‖_∞)` (`enorm_mollify_le`) instead of the limit.

**M12–M15.** They do not use the mollification. M12 uses `isWeakLaplacian_of_contDiffOn` (called as
`isWeakLaplacian_of_contDiffOn isOpen_ball … hpos`, `Ω = disc`), `withDensity_laplacian_lt_top`
(`withDensity_laplacian_lt_top isOpen_ball hu hK hKΩ`), `IsTestFunction.laplacian`, `IsTestFunction.contDiff`,
`IsTestFunction.integrable`, `IsWeakLaplacian.add_zero`, `.congr_ae`, `.locallyIntegrableOn`, and M01's
`laplacian_mul`. Their former local copies (`BrOC.Disc.isWeakLaplacian_withDensity_of_contDiffOn`,
`BrOC.Disc.laplacian_mul`) were deleted by the M12–M17 fixer (rv1 F7); these signatures are kept.

---

## 10. Lean statements (verbatim from the scaffold)

<!-- LEAN-STATEMENTS:BEGIN (generated from the scaffold; do not edit by hand) -->

### `BrunaOrtegaCerda/WeakLaplacian.lean`

```lean
module

public import BrunaOrtegaCerda.Foundations.Fundamental

/-!
# Test functions and the weak Laplacian: API (M02)

See `blueprint/M02_WeakLaplacian.md` §1–§3.

**Convention.** `IsWeakLaplacian Ω u μ` pairs `u ΔΦ` with `∫ Φ dμ`, a Bochner integral, which is
`0` when `Φ` is not `μ`-integrable.  It is meaningful only for measures finite on the compact
subsets of `Ω` (for instance `IsWeakLaplacian Ω 0 (∞ • δ_a)` holds).  Every lemma that needs the
pairing to be a true integral carries the hypothesis
`hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞` (`IsRadonOn.lt_top_of_isCompact` provides it).

* Test functions: `C²` regularity, monotonicity in `Ω`, algebra, `Δ` of a test function,
  translates/reflections of compactly supported smooth kernels, cut-off functions, integrability.
* `IsWeakLaplacian`: restriction to subdomains, a.e. congruence in `u`, dependence on `μ|_Ω` only,
  sums, nonnegative multiples, differences (`Δ(u − v) = 0`), adding a weakly harmonic function.
* Smooth functions: Green's identity for test functions, `u ∈ C²(Ω)` with `Δu ≥ 0` solves
  `Δu = (Δu) dx` weakly, harmonic functions are weakly harmonic.
* Mollified solutions: `u * η_R` is smooth near `x` and `Δ(u * η_R)(x) = ∫ η_R(x − y) dμ(y)` when
  `B̄(x, R) ⊆ Ω`.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

/-! ## Test functions -/

section TestFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω Ω' : Set E} {Φ Ψ : E → ℝ}

theorem IsTestFunction.contDiff (hΦ : IsTestFunction Ω Φ) {k : ℕ} : ContDiff ℝ k Φ :=
  sorry

theorem IsTestFunction.hasCompactSupport (hΦ : IsTestFunction Ω Φ) : HasCompactSupport Φ :=
  hΦ.2.1

theorem IsTestFunction.tsupport_subset (hΦ : IsTestFunction Ω Φ) : tsupport Φ ⊆ Ω :=
  hΦ.2.2

theorem IsTestFunction.mono (hΦ : IsTestFunction Ω Φ) (h : Ω ⊆ Ω') : IsTestFunction Ω' Φ :=
  sorry

theorem IsTestFunction.add (hΦ : IsTestFunction Ω Φ) (hΨ : IsTestFunction Ω Ψ) :
    IsTestFunction Ω (fun x ↦ Φ x + Ψ x) :=
  sorry

theorem IsTestFunction.const_mul (hΦ : IsTestFunction Ω Φ) (c : ℝ) :
    IsTestFunction Ω (fun x ↦ c * Φ x) :=
  sorry

/-- A smooth function times a test function is a test function. -/
theorem IsTestFunction.mul_left (hΦ : IsTestFunction Ω Φ) {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : IsTestFunction Ω (fun x ↦ f x * Φ x) :=
  sorry

/-- A test function on `Ω` is `μ`-integrable when `μ` is finite on the compact subsets of `Ω`. -/
theorem IsTestFunction.integrable [MeasurableSpace E] [OpensMeasurableSpace E]
    (hΦ : IsTestFunction Ω Φ) {μ : Measure E} (hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞) :
    Integrable Φ μ :=
  sorry

variable [FiniteDimensional ℝ E]

/-- The Laplacian of a test function is a test function. -/
theorem IsTestFunction.laplacian (hΦ : IsTestFunction Ω Φ) : IsTestFunction Ω (Δ Φ) :=
  sorry

/-- A smooth kernel `ψ` with `tsupport ψ ⊆ B̄(0, R)`, centred at `x` and reflected,
`y ↦ ψ(x − y)`, is a test function on `Ω` when `B̄(x, R) ⊆ Ω`. -/
theorem isTestFunction_comp_sub_left {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {R : ℝ}
    (hsupp : tsupport ψ ⊆ closedBall 0 R) {x : E} (hx : closedBall x R ⊆ Ω) :
    IsTestFunction Ω (fun y ↦ ψ (x - y)) :=
  sorry

/-- **Cut-off functions**: for `K ⊆ Ω` compact, `Ω` open, there is a test function on `Ω` with
values in `[0, 1]`, equal to `1` on `K`. -/
theorem exists_isTestFunction_eq_one (hΩ : IsOpen Ω) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) :
    ∃ Φ : E → ℝ, IsTestFunction Ω Φ ∧ (∀ x, Φ x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ K, Φ x = 1 :=
  sorry

variable [MeasurableSpace E] [BorelSpace E]

/-- `u Φ` is integrable for `u ∈ L¹_loc(Ω)` and a continuous `Φ` with compact support in `Ω`. -/
theorem integrable_mul_of_locallyIntegrableOn {u φ : E → ℝ} (hu : LocallyIntegrableOn u Ω)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    Integrable fun x ↦ u x * φ x :=
  sorry

end TestFunction

/-! ## The weak Laplacian -/

/-- `Ω_R = {x | B̄(x, R) ⊆ Ω}` is open when `Ω` is open. -/
theorem isOpen_setOf_closedBall_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsOpen Ω) (R : ℝ) :
    IsOpen {x : E | closedBall x R ⊆ Ω} :=
  sorry

section Weak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω Ω' : Set E} {u v : E → ℝ} {μ ν : Measure E}

theorem IsWeakLaplacian.locallyIntegrableOn (h : IsWeakLaplacian Ω u μ) :
    LocallyIntegrableOn u Ω :=
  h.1

theorem IsWeakLaplacian.integral_mul_laplacian (h : IsWeakLaplacian Ω u μ) {Φ : E → ℝ}
    (hΦ : IsTestFunction Ω Φ) : ∫ x, u x * Δ Φ x = ∫ x, Φ x ∂μ :=
  h.2 Φ hΦ

theorem IsWeakLaplacian.mono (h : IsWeakLaplacian Ω u μ) (hΩ' : Ω' ⊆ Ω) :
    IsWeakLaplacian Ω' u μ :=
  sorry

/-- `IsWeakLaplacian` only sees `u` up to null sets of `Ω`. -/
theorem IsWeakLaplacian.congr_ae (h : IsWeakLaplacian Ω u μ) (huv : u =ᵐ[volume.restrict Ω] v) :
    IsWeakLaplacian Ω v μ :=
  sorry

/-- `IsWeakLaplacian` only sees the restriction `μ|_Ω`. -/
theorem IsWeakLaplacian.congr_measure (h : IsWeakLaplacian Ω u μ)
    (hμν : μ.restrict Ω = ν.restrict Ω) : IsWeakLaplacian Ω u ν :=
  sorry

theorem isWeakLaplacian_zero_iff :
    IsWeakLaplacian Ω u 0 ↔
      LocallyIntegrableOn u Ω ∧ ∀ Φ, IsTestFunction Ω Φ → ∫ x, u x * Δ Φ x = 0 :=
  sorry

theorem IsWeakLaplacian.add (hu : IsWeakLaplacian Ω u μ) (hv : IsWeakLaplacian Ω v ν)
    (hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞) (hν : ∀ K, IsCompact K → K ⊆ Ω → ν K < ∞) :
    IsWeakLaplacian Ω (fun x ↦ u x + v x) (μ + ν) :=
  sorry

/-- Adding a weakly harmonic function does not change the Laplacian (no finiteness needed). -/
theorem IsWeakLaplacian.add_zero (hu : IsWeakLaplacian Ω u μ) (hv : IsWeakLaplacian Ω v 0) :
    IsWeakLaplacian Ω (fun x ↦ u x + v x) μ :=
  sorry

theorem IsWeakLaplacian.const_mul (hu : IsWeakLaplacian Ω u μ) (c : ℝ≥0) :
    IsWeakLaplacian Ω (fun x ↦ (c : ℝ) * u x) ((c : ℝ≥0∞) • μ) :=
  sorry

/-- Two solutions of `Δu = μ` differ by a weakly harmonic function (no finiteness needed). -/
theorem IsWeakLaplacian.sub (hu : IsWeakLaplacian Ω u μ) (hv : IsWeakLaplacian Ω v μ) :
    IsWeakLaplacian Ω (fun x ↦ u x - v x) 0 :=
  sorry

/-! ## Smooth functions -/

/-- Green's identity against a test function: `∫ u ΔΦ = ∫ Δu Φ` for `u ∈ C²(Ω)`, `Ω` open. -/
theorem integral_mul_laplacian_of_contDiffOn (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ) : ∫ x, u x * Δ Φ x = ∫ x, Δ u x * Φ x :=
  sorry

/-- A `C²` function with `Δu ≥ 0` on an open set `Ω` solves `Δu = (Δu) dx` weakly on `Ω`. -/
theorem isWeakLaplacian_of_contDiffOn (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hΔ : ∀ x ∈ Ω, 0 ≤ Δ u x) :
    IsWeakLaplacian Ω u (volume.withDensity (Ω.indicator fun x ↦ ENNReal.ofReal (Δ u x))) :=
  sorry

/-- The measure `(Δu) dx` of the previous lemma is finite on the compact subsets of `Ω`. -/
theorem withDensity_laplacian_lt_top (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    volume.withDensity (Ω.indicator fun x ↦ ENNReal.ofReal (Δ u x)) K < ∞ :=
  sorry

/-- A harmonic function on an open set is weakly harmonic there. -/
theorem isWeakLaplacian_zero_of_harmonicOnNhd (hΩ : IsOpen Ω) (hu : HarmonicOnNhd u Ω) :
    IsWeakLaplacian Ω u 0 :=
  sorry

/-- A `C²` weakly harmonic function on an open set is harmonic (`∫ Δu Φ = ∫ u ΔΦ = 0` for all
test functions, and `Δu` is continuous). -/
theorem harmonicOnNhd_of_isWeakLaplacian_zero (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (h : IsWeakLaplacian Ω u 0) : HarmonicOnNhd u Ω :=
  sorry

/-! ## Mollified solutions -/

/-- `Δ(u * η_R)(x) = ∫ η_R(x − y) dμ(y)` when `Δu = μ` weakly on the open set `Ω` and
`B̄(x, R) ⊆ Ω` (`u * η_R` is smooth near `x` by `contDiffAt_mollify`). -/
theorem IsWeakLaplacian.laplacian_mollify (hΩ : IsOpen Ω) (h : IsWeakLaplacian Ω u μ) {R : ℝ}
    (hR : 0 < R) {x : E} (hx : closedBall x R ⊆ Ω) :
    Δ (mollify R u) x = ∫ y, mollifier R (x - y) ∂μ :=
  sorry

/-- The mollified solution: on `Ω_R = {x | B̄(x, R) ⊆ Ω}`, `u * η_R` is smooth and solves
`Δ(u * η_R) = (μ * η_R) dx` (here `μ ≥ 0`, so `μ * η_R ≥ 0`). -/
theorem IsWeakLaplacian.isWeakLaplacian_mollify (hΩ : IsOpen Ω) (h : IsWeakLaplacian Ω u μ)
    {R : ℝ} (hR : 0 < R) :
    IsWeakLaplacian {x | closedBall x R ⊆ Ω} (mollify R u)
      (volume.withDensity ({x | closedBall x R ⊆ Ω}.indicator
        fun x ↦ ENNReal.ofReal (∫ y, mollifier R (x - y) ∂μ))) :=
  sorry

end Weak

end BrOC
```

### `BrunaOrtegaCerda/MeanValue.lean`

```lean
module

public import BrunaOrtegaCerda.WeakLaplacian

/-!
# The mean-value identity and inequality for `Δu = μ`; Weyl's lemma; Liouville (M02)

See `blueprint/M02_WeakLaplacian.md` §4–§7.  This replaces the pointwise Green decomposition of the
paper (§3.3, p. 576) by radial test functions (README §2.7).

* `twoRadiiKernel r R = ψ_{r,R} = Γ_R − Γ_r`: smooth, `≥ 0`, supported in `B̄(0, R)`,
  `Δψ_{r,R} = η_R − η_r`.
* For **every** `x` with `B̄(x, R) ⊆ Ω`: `u * η_R(x) − u * η_r(x) = ∫ ψ_{r,R}(x − y) dμ(y)`; in
  particular `r ↦ u * η_r(x)` is nondecreasing.
* `meanValueKernel R = ψ_{0,R} = Γ_R − Γ` (`ℝ≥0∞`-valued, `= ∞` at `0`), and for a.e. `x`:
  `u(x) ≤ u * η_R(x)` and `∫ ψ_{0,R}(x − y) dμ(y) = u * η_R(x) − u(x)` for all `R` with
  `B̄(x, R) ⊆ Ω` (Lebesgue differentiation and monotone convergence).
* Lower bounds of `ψ_{0,R}` on `B(0, τR)`, `τ < 1`: `≳ |z|^{2−n}` and `≳ ∫_{|z|}^{τR} s^{1−n} ds`
  (`= log(τR/|z|)` when `n = 2`); monotonicity in `R`; limits as `R → ∞`.
* The **mean-value inequality** a.e., in the two forms used later:
  `c ∫_{B(x,τR)} |x − y|^{2−n} dμ(y) ≤ u * η_R(x) − u(x)` (§3.3) and
  `c ∫₀^{τR} μ(B(x,t)) t^{1−n} dt ≤ u * η_R(x) − u(x)` (condition (2) of §3.6).
* **Weyl's lemma** on `E`, the mean-value property of harmonic functions, and **Liouville**:
  a weakly harmonic `u ∈ L^p(E)`, `1 ≤ p < ∞`, vanishes a.e.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

/-! ## Layer-cake identity (general normed space) -/

/-- **Layer-cake identity** (Tonelli):
`∫₀^ρ μ(B(x,t)) t^{1−n} dt = ∫_{B(x,ρ)} ∫_{|x−y|}^{ρ} s^{1−n} ds dμ(y)`
(for `n = 2` the inner integral is `log(ρ/|x − y|)`). -/
theorem lintegral_measure_ball_mul_rpow_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [OpensMeasurableSpace F] (μ : Measure F) [SFinite μ] (x : F) (ρ : ℝ) :
    ∫⁻ t in Ioo 0 ρ, μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ F : ℝ)) =
      ∫⁻ y in ball x ρ,
        (∫⁻ s in Ioo ‖x - y‖ ρ, ENNReal.ofReal s ^ (1 - (finrank ℝ F : ℝ))) ∂μ :=
  sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## The two-radii kernel `ψ_{r,R}` -/

/-- `ψ_{r,R} = Γ_R − Γ_r`, with `Δψ_{r,R} = η_R − η_r`. -/
def twoRadiiKernel (r R : ℝ) (z : E) : ℝ :=
  fundSolReg R z - fundSolReg r z

theorem contDiff_twoRadiiKernel (r R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (twoRadiiKernel (E := E) r R) :=
  sorry

theorem laplacian_twoRadiiKernel [Nontrivial E] (r R : ℝ) (z : E) :
    Δ (twoRadiiKernel (E := E) r R) z = mollifier R z - mollifier r z :=
  sorry

theorem twoRadiiKernel_nonneg [Nontrivial E] {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (z : E) :
    0 ≤ twoRadiiKernel r R z :=
  sorry

theorem twoRadiiKernel_eq_zero [Nontrivial E] {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) {z : E}
    (hz : R ≤ ‖z‖) : twoRadiiKernel r R z = 0 :=
  sorry

theorem tsupport_twoRadiiKernel_subset [Nontrivial E] {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    tsupport (twoRadiiKernel (E := E) r R) ⊆ closedBall 0 R :=
  sorry

/-- `ψ_{r,R}` increases as `r` decreases. -/
theorem twoRadiiKernel_anti [Nontrivial E] {r r' R : ℝ} (hr' : 0 < r') (hr'r : r' ≤ r) (z : E) :
    twoRadiiKernel r R z ≤ twoRadiiKernel r' R z :=
  sorry

/-- For `r ≤ ‖z‖`, `ψ_{r,R}(z) = Γ_R(z) − Γ(z)`. -/
theorem twoRadiiKernel_eq_of_le [Nontrivial E] {r R : ℝ} (hr : 0 < r) {z : E} (hz : r ≤ ‖z‖) :
    twoRadiiKernel r R z = fundSolReg R z - fundSol z :=
  sorry

/-! ## The two-radii identity (every `x`) -/

variable {Ω : Set E} {u : E → ℝ} {μ : Measure E}

/-- **Mollified Green identity**: if `Δu = μ` weakly on `Ω`, `0 < r ≤ R` and `B̄(x, R) ⊆ Ω`,
then `u * η_R(x) − u * η_r(x) = ∫ ψ_{r,R}(x − y) dμ(y)`, for every such `x`. -/
theorem IsWeakLaplacian.mollify_sub_mollify [Nontrivial E] (h : IsWeakLaplacian Ω u μ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) {x : E} (hx : closedBall x R ⊆ Ω) :
    mollify R u x - mollify r u x = ∫ y, twoRadiiKernel r R (x - y) ∂μ :=
  sorry

/-- The same identity in `ℝ≥0∞` (the kernel is nonnegative and `μ`-integrable). -/
theorem IsWeakLaplacian.ofReal_mollify_sub_mollify [Nontrivial E] (h : IsWeakLaplacian Ω u μ)
    (hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) {x : E}
    (hx : closedBall x R ⊆ Ω) :
    ENNReal.ofReal (mollify R u x - mollify r u x) =
      ∫⁻ y, ENNReal.ofReal (twoRadiiKernel r R (x - y)) ∂μ :=
  sorry

/-- `r ↦ u * η_r(x)` is nondecreasing on `(0, R]` when `Δu = μ ≥ 0` and `B̄(x, R) ⊆ Ω`. -/
theorem IsWeakLaplacian.mollify_mono [Nontrivial E] (h : IsWeakLaplacian Ω u μ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) {x : E} (hx : closedBall x R ⊆ Ω) :
    mollify r u x ≤ mollify R u x :=
  sorry

/-- For a weakly harmonic `u`, `u * η_r(x) = u * η_R(x)` whenever `0 < r ≤ R` and `B̄(x, R) ⊆ Ω`. -/
theorem IsWeakLaplacian.mollify_eq_of_zero [Nontrivial E] (h : IsWeakLaplacian Ω u 0) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) {x : E} (hx : closedBall x R ⊆ Ω) :
    mollify r u x = mollify R u x :=
  sorry

/-! ## The kernel `ψ_{0,R} = Γ_R − Γ` -/

/-- `ψ_{0,R} = sup_{0 < r ≤ R} ψ_{r,R} = lim_{r → 0⁺} ψ_{r,R}`, an `ℝ≥0∞`-valued kernel.  It equals
`Γ_R − Γ` off the origin (`meanValueKernel_of_ne`) and `∞` at the origin when `n ≥ 2`
(`meanValueKernel_zero`). -/
def meanValueKernel (R : ℝ) (z : E) : ℝ≥0∞ :=
  ⨆ r ∈ Ioc 0 R, ENNReal.ofReal (twoRadiiKernel r R z)

theorem ofReal_twoRadiiKernel_le_meanValueKernel {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (z : E) :
    ENNReal.ofReal (twoRadiiKernel r R z) ≤ meanValueKernel R z :=
  sorry

/-- The supremum defining `ψ_{0,R}` is attained along `r_k = R/(k+1)`. -/
theorem iSup_ofReal_twoRadiiKernel_eq [Nontrivial E] {R : ℝ} (hR : 0 < R) (z : E) :
    ⨆ k : ℕ, ENNReal.ofReal (twoRadiiKernel (R / (k + 1)) R z) = meanValueKernel R z :=
  sorry

/-- Value at the origin by continuity: if `a ≤ ψ_{r,R}(z)` whenever `0 < ‖z‖ ≤ r`, then
`a ≤ ψ_{r,R}(0)`. -/
theorem le_twoRadiiKernel_zero [Nontrivial E] {r R a : ℝ} (hr : 0 < r)
    (h : ∀ z : E, z ≠ 0 → ‖z‖ ≤ r → a ≤ twoRadiiKernel r R z) :
    a ≤ twoRadiiKernel r R (0 : E) :=
  sorry

theorem meanValueKernel_of_ne [Nontrivial E] {R : ℝ} (hR : 0 < R) {z : E} (hz : z ≠ 0) :
    meanValueKernel R z = ENNReal.ofReal (fundSolReg R z - fundSol z) :=
  sorry

theorem meanValueKernel_zero (hn : 2 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R) :
    meanValueKernel R (0 : E) = ∞ :=
  sorry

theorem meanValueKernel_eq_zero [Nontrivial E] {R : ℝ} {z : E} (hz : R ≤ ‖z‖) :
    meanValueKernel R z = 0 :=
  sorry

theorem measurable_meanValueKernel (R : ℝ) : Measurable (meanValueKernel (E := E) R) :=
  sorry

/-- `ψ_{r,R}(z) ↑ ψ_{0,R}(z)` as `r ↓ 0`, for every `z` (including `z = 0`). -/
theorem tendsto_ofReal_twoRadiiKernel [Nontrivial E] {R : ℝ} (hR : 0 < R) (z : E) :
    Tendsto (fun r ↦ ENNReal.ofReal (twoRadiiKernel r R z)) (𝓝[>] 0)
      (𝓝 (meanValueKernel R z)) :=
  sorry

/-- `ψ_{0,R}` is nondecreasing in `R`. -/
theorem meanValueKernel_mono [Nontrivial E] {R R' : ℝ} (hR : 0 < R) (hRR' : R ≤ R') (z : E) :
    meanValueKernel R z ≤ meanValueKernel R' z :=
  sorry

/-- Lower bound in the form of condition (2): for `τ < 1` there is `c > 0` with
`c ∫_{|z|}^{τR} s^{1−n} ds ≤ ψ_{0,R}(z)` for `|z| < τR` (for `n = 2` the integral is
`log(τR/|z|)`; for `z = 0` and `n ≥ 2` both sides are `∞`; for `τ ≤ 0` there is no such `z`). -/
theorem exists_le_meanValueKernel_lintegral [Nontrivial E] {τ : ℝ} (hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R → ∀ z : E, ‖z‖ < τ * R →
      ENNReal.ofReal c * ∫⁻ s in Ioo ‖z‖ (τ * R), ENNReal.ofReal s ^ (1 - (finrank ℝ E : ℝ)) ≤
        meanValueKernel R z :=
  sorry

/-- Lower bound in the form of §3.3: for `0 < τ < 1` there is `c > 0` with
`c |z|^{2−n} ≤ ψ_{0,R}(z)` for `|z| < τR` (`|z|^{2−n} = 1` when `n = 2`). -/
theorem exists_le_meanValueKernel_rpow [Nontrivial E] {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R → ∀ z : E, ‖z‖ < τ * R →
      ENNReal.ofReal c * ‖z‖ₑ ^ (2 - (finrank ℝ E : ℝ)) ≤ meanValueKernel R z :=
  sorry

/-- For `n ≥ 3`, `ψ_{0,R}(z) → −Γ(z) = |z|^{2−n}/((n − 2)σ_n)` as `R → ∞`. -/
theorem tendsto_meanValueKernel_atTop_of_three_le (hn : 3 ≤ finrank ℝ E) {z : E} (hz : z ≠ 0) :
    Tendsto (fun R ↦ meanValueKernel R z) atTop (𝓝 (ENNReal.ofReal (-fundSol z))) :=
  sorry

/-- For `n = 2`, `ψ_{0,R}(z) → ∞` as `R → ∞`. -/
theorem tendsto_meanValueKernel_atTop_of_eq_two (hn : finrank ℝ E = 2) (z : E) :
    Tendsto (fun R ↦ meanValueKernel R z) atTop (𝓝 ∞) :=
  sorry

/-! ## The a.e. mean-value identity -/

/-- **Mean-value identity.**  If `Δu = μ` weakly on `Ω` (`μ` finite on the compact subsets of
`Ω`), then for a.e. `x` and every `R > 0` with `B̄(x, R) ⊆ Ω`:
`u(x) ≤ u * η_R(x)` and `∫ ψ_{0,R}(x − y) dμ(y) = u * η_R(x) − u(x)`.
(The exceptional set is the set of non-Lebesgue points of `u`; it does not depend on `R`.) -/
theorem IsWeakLaplacian.ae_mollify_sub_eq_lintegral [Nontrivial E] (h : IsWeakLaplacian Ω u μ)
    (hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞) :
    ∀ᵐ x, ∀ R, 0 < R → closedBall x R ⊆ Ω →
      u x ≤ mollify R u x ∧
        ∫⁻ y, meanValueKernel R (x - y) ∂μ = ENNReal.ofReal (mollify R u x - u x) :=
  sorry

/-- **Mean-value inequality**, §3.3 form: for `0 < τ < 1` there is `c > 0` (depending on `τ` and
`E`) such that, whenever `Δu = μ` weakly on `Ω`, for a.e. `x` and every `R > 0` with
`B̄(x, R) ⊆ Ω`: `c ∫_{B(x,τR)} |x − y|^{2−n} dμ(y) ≤ u * η_R(x) − u(x)`. -/
theorem exists_ae_lintegral_edist_rpow_le [Nontrivial E] {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Set E) (u : E → ℝ) (μ : Measure E), IsWeakLaplacian Ω u μ →
      (∀ K, IsCompact K → K ⊆ Ω → μ K < ∞) →
      ∀ᵐ x, ∀ R, 0 < R → closedBall x R ⊆ Ω →
        ENNReal.ofReal c * ∫⁻ y in ball x (τ * R), edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ ≤
          ENNReal.ofReal (mollify R u x - u x) :=
  sorry

/-- **Mean-value inequality**, condition (2) form: for `τ < 1` there is `c > 0` such that,
whenever `Δu = μ` weakly on `Ω`, for a.e. `x` and every `R > 0` with `B̄(x, R) ⊆ Ω`:
`c ∫₀^{τR} μ(B(x,t)) t^{1−n} dt ≤ u * η_R(x) − u(x)` (the left side is `0` for `τ ≤ 0`). -/
theorem exists_ae_lintegral_measure_ball_le [Nontrivial E] {τ : ℝ} (hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Set E) (u : E → ℝ) (μ : Measure E), IsWeakLaplacian Ω u μ →
      (∀ K, IsCompact K → K ⊆ Ω → μ K < ∞) →
      ∀ᵐ x, ∀ R, 0 < R → closedBall x R ⊆ Ω →
        ENNReal.ofReal c *
            ∫⁻ t in Ioo 0 (τ * R), μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) ≤
          ENNReal.ofReal (mollify R u x - u x) :=
  sorry

/-! ## Weyl's lemma, harmonic functions, Liouville -/

/-- **Weyl's lemma** on `E`: a weakly harmonic `u ∈ L¹_loc(Ω)` agrees a.e. on `Ω` with a smooth
harmonic function. -/
theorem IsWeakLaplacian.exists_harmonic_ae_eq [Nontrivial E] (hΩ : IsOpen Ω)
    (h : IsWeakLaplacian Ω u 0) :
    ∃ v : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v Ω ∧ HarmonicOnNhd v Ω ∧ u =ᵐ[volume.restrict Ω] v :=
  sorry

/-- **Mean-value property** of harmonic functions: `v * η_R(x) = v(x)` when `B̄(x, R) ⊆ Ω`. -/
theorem mollify_eq_of_harmonicOnNhd [Nontrivial E] (hΩ : IsOpen Ω) {v : E → ℝ}
    (hv : HarmonicOnNhd v Ω) {R : ℝ} (hR : 0 < R) {x : E} (hx : closedBall x R ⊆ Ω) :
    mollify R v x = v x :=
  sorry

/-- **Liouville**: a weakly harmonic function on `E` in `L^p(E)`, `1 ≤ p < ∞`, vanishes a.e. -/
theorem IsWeakLaplacian.ae_eq_zero_of_memLp [Nontrivial E] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) (h : IsWeakLaplacian univ u 0) (hu : MemLp u p) : u =ᵐ[volume] 0 :=
  sorry

/-- **Liouville** for harmonic functions: a harmonic `v ∈ L^p(E)`, `1 ≤ p < ∞`, is `0`. -/
theorem eq_zero_of_harmonicOnNhd_of_memLp [Nontrivial E] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {v : E → ℝ} (hv : HarmonicOnNhd v univ) (hu : MemLp v p) : v = 0 :=
  sorry

end BrOC
```

<!-- LEAN-STATEMENTS:END -->

---

## 11. NOTEBOOK candidates

**N2-1 (D, route; pp. 576–577, l. 312–345).** The averaged Green formula of §3.3 (sphere means of the subharmonic
representative, Green functions of balls `G_r`) is replaced by smooth radial averages `u * η_R` and the radial test
functions `ψ_{r,R} = Γ_R − Γ_r`. The resulting kernel is `ψ_{0,R} = Γ_R − Γ`, not the paper's
`(1/((n−2)σ_n)) ρ^{2−n}{1 + (n/2−1)(ρ/R)ⁿ − (n/2)(ρ/R)^{n−2}}`. It has the same two properties used in the proof:
- `≥ 0`;
- `≳ ρ^{2−n}` on `ρ ≤ τR`, and `≳ log(τR/ρ)` for `n = 2`.

The paper's formulas themselves were checked (M01 N1-4).

**N2-2 (D; p. 576).** The mean-value inequality holds for a.e. `x`, at the Lebesgue points of `u`. The
formalization never uses pointwise values of the subharmonic representative (README §2.3). This suffices for
`L^p` statements. For the `L^∞` statement (Theorem 3.5, condition (2) "for all `x`"), lower semicontinuity of the
left side upgrades a.e. to everywhere (§9, M10).

**N2-3 (G; p. 572, l. 97–103).** "If `h` is harmonic in `L^p(ℝⁿ)`, the mean-value property implies `h ≡ 0`." This
needs `p < ∞`: `h ≡ 1` is harmonic and lies in `L^∞`. The paper announces `1 ≤ p ≤ ∞` in §1 (p. 571, l. 26) and in §3 (p. 574, l. 192), but §2 tacitly assumes
`p < ∞`.
- The next sentence ("the sub-mean value property implies that `u` is non-positive") also needs `p < ∞`.
- Counterexample for `p = ∞` (rv1 F3): the constants. `u ≡ 1` is harmonic (hence subharmonic) and lies in
  `L^∞(ℝⁿ)`; it contradicts "`h` harmonic in `L^p` ⇒ `h ≡ 0`" and "`u` is non-positive", and it is not a Newtonian
  potential. (A non-harmonic example: `max(Γ, −1) + 1`. The earlier candidate `max(Γ, −1)` was wrong: it is the
  Newtonian potential `Γ * σ` of the normalized surface measure on `{Γ = −1}`, `≤ 0` with harmonic part `0`,
  consistent with every claim of §2.)
- What really fails at `p = ∞` are the Liouville-type claims: Liouville, `u ≤ 0`, uniqueness, the representation
  `u = Γ * μ`, and "no nonzero subharmonic function in `L^∞(ℝ²)`". Claim 5 ("`T₂μ ∈ L^p`", resp. `μ = 0` for
  `n = 2`), the exponent claim and the converse remain true at `p = ∞` (rv4 F5; M11 N11-1 and
  `exists_subharmonic_Linfty_iff`).

Formalized with `1 ≤ p`, `p ≠ ∞` (`IsWeakLaplacian.ae_eq_zero_of_memLp`). Proposed classification: G (implicit
hypothesis). M11 carries `p < ∞` (`p : ℝ`) in claims 1–4. The NOTEBOOK entry is M11's N11-1; this one is merged
into it.

**N2-4.** Merged into M00 N0-1 (rv1 §5): `IsWeakLaplacian` pairs with a Bochner integral, so the local finiteness
hypothesis `hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞` (README §2.4; not `IsRadonOn`) accompanies every use:
`IsWeakLaplacian Ω 0 (∞ • δ_a)` holds.

## 12. Requests

- **M11.** Liouville (`IsWeakLaplacian.ae_eq_zero_of_memLp`) and the identity / kernel limits needed for the
  Newtonian representation are provided here. Nothing is requested from M11.
- **M12.** Nothing (M12 does not use the mollification; see §9).
- **Root file / README.** Done: `BrunaOrtegaCerda.lean` imports `BrunaOrtegaCerda.MeanValue` (which imports
  `WeakLaplacian` and all of M01).
- **M10 (rv6 F5).** `exists_ae_lintegral_measure_ball_le` now takes only `hτ1 : τ < 1` (rv1 F2); M10 §5.4 calls
  it with one argument. `exists_le_meanValueKernel_lintegral` likewise. `exists_le_meanValueKernel_rpow` and
  `exists_ae_lintegral_edist_rpow_le` keep `hτ0` (used through `τ'/τ > 1`).
