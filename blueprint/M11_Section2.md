# M11 — Subharmonic functions in `L^p(ℝⁿ)`: the claims of §2 before Theorem 2.1

**Paper pages.** pp. 572–573 (PDF pp. 3–4), TeX l. 91–137: from "2. Subharmonic functions in `L^p(ℝⁿ)`" to
"… the Riesz potential of order 2 is in `L^p(ℝⁿ)`". The definitions of `T_α μ` and `μ*_α` that follow (l. 138–146)
are in `Defs.lean` (M00); Theorem 2.1 is M04.

**Files.**
- `BrunaOrtegaCerda/Section2.lean` (Lean `module`, imports `MeanValue` and `Basic`): everything except the last
  corollary.
- `BrunaOrtegaCerda/Section2Maximal.lean` (plain file, README §2.9, because it imports the plain file
  `Theorem21.lean`): the corollary `exists_subharmonic_Lp_iff_fracMaximal` (§2 + Theorem 2.1 with `α = 2`).

**Depends on.**
- M00 (`Defs.lean`): `IsWeakLaplacian`, `IsTestFunction`, `rieszPotential`, `fracMaximal`. `Basic.lean`:
  `measurable_rieszPotential`, `ennreal_rpow_le_rpow_of_nonpos` (the shared `ℝ≥0∞` antitonicity, rv4 F1).
- M01:
  - `Radial.lean`: `sphereArea`, `sphereArea_pos`, `lintegral_compl_ball_comp_norm_sub`.
  - `Mollifier.lean`: `mollify`, `ae_tendsto_mollify`, `tendsto_mollify_atTop_of_memLp`, `enorm_mollify_le`,
    `mollifierMass` (for the `L^∞` forms).
  - `Fundamental.lean`: `fundSol`, `fundSol_sub_comm`, `integral_fundSol_mul_laplacian`.
  - `Calculus.lean`: `laplacian_eq_zero_of_notMem_tsupport`.
- M02:
  - `WeakLaplacian.lean`: `IsTestFunction.contDiff`, `.hasCompactSupport`, `.laplacian`, `IsWeakLaplacian.sub`,
    `isWeakLaplacian_zero_iff`.
  - `MeanValue.lean`: `IsWeakLaplacian.mollify_mono`, `meanValueKernel`, `meanValueKernel_mono`,
    `meanValueKernel_zero`, `measurable_meanValueKernel`, `tendsto_meanValueKernel_atTop_of_three_le`,
    `tendsto_meanValueKernel_atTop_of_eq_two`, `IsWeakLaplacian.ae_mollify_sub_eq_lintegral`,
    `IsWeakLaplacian.ae_eq_zero_of_memLp`, `eq_zero_of_harmonicOnNhd_of_memLp`.
- M04 (`Theorem21.lean`, only for `Section2Maximal.lean`): `theorem2_1`.
- Mathlib (all names below were checked with `#check` in this Mathlib; note the 2026 renamings `enorm → eNorm`,
  `edist_eq_enorm_sub → eDist_eq_eNorm_sub`, `ofReal_norm_eq_enorm → ofReal_norm`; the old names are deprecated
  aliases and produce warnings):
  - limits: `tendsto_natCast_atTop_atTop`, `Filter.tendsto_atTop_add_const_right`, `tendsto_atTop_iSup`,
    `tendsto_nhds_unique`, `le_of_tendsto`, `ge_of_tendsto`, `ge_of_tendsto'`, `Filter.Tendsto.sub_const`,
    `Filter.Tendsto.congr`, `ENNReal.tendsto_ofReal`, `Ioc_mem_nhdsGT`, `Filter.eventually_gt_atTop`,
    `Filter.Eventually.exists`, `Filter.eventually_gt_atTop` (the instance `(ae volume).NeBot` is found by `inferInstance` when `E` is
    nontrivial);
  - Lebesgue integral: `lintegral_iSup`, `lintegral_mono`, `lintegral_mono_ae`, `lintegral_mono_set`,
    `lintegral_const`, `lintegral_const_mul`, `lintegral_const_mul'`, `lintegral_mul_const'`, `lintegral_add_left`,
    `lintegral_indicator`, `lintegral_singleton`, `setLIntegral_const`, `setLIntegral_mono'`,
    `setLIntegral_le_lintegral`, `setLIntegral_congr_fun`, `lintegral_prod`, `ae_lt_top`;
  - Bochner integral: `integral_neg`, `integral_const_mul`, `integral_mul_const`, `integral_toReal`,
    `integral_congr_ae`, `integral_integral_swap`, `hasFiniteIntegral_iff_ofReal`, `integrableOn_Ioi_rpow_iff`;
  - `L^p`: `MemLp.eLpNorm_lt_top`, `MemLp.sub`, `MemLp.zero`, `MemLp.locallyIntegrable`,
    `LocallyIntegrable.locallyIntegrableOn`, `lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top`,
    `eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top`, `ENNReal.one_le_ofReal`, `ENNReal.ofReal_ne_top`;
  - measures: `Measure.measure_univ_eq_zero`, `measure_iUnion_null`, `Metric.iUnion_ball_nat_succ`,
    `measure_mono`, `measure_mono_null`, `ae_iff`, `IsCompact.measure_lt_top`, `IsFiniteMeasureOnCompacts.mk`,
    `SigmaFinite.of_isFiniteMeasureOnCompacts` (instance), `isCompact_closedBall`, `IsCompact.isBounded`,
    `Bornology.IsBounded.subset_closedBall`, `IsCompact.measurableSet`, `measurableSet_ball`;
  - `ℝ≥0∞` arithmetic: `ENNReal.ofReal_mul`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_eq_zero`,
    `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_toReal_le`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_ofReal_mul`,
    `ENNReal.toReal_mono`, `ENNReal.toReal_pos`, `ENNReal.toReal_top`, `ENNReal.ofReal_rpow_of_pos`,
    `ENNReal.ofReal_ofNat`, `ENNReal.top_mul`, `ENNReal.mul_top`, `ENNReal.mul_lt_top`,
    `ENNReal.lt_top_of_mul_ne_top_right`, `ENNReal.add_lt_top`, `ENNReal.zero_rpow_of_neg`,
    `ENNReal.zero_rpow_of_pos`, `ENNReal.rpow_neg`, `ENNReal.inv_le_inv`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`,
    `ENNReal.mul_rpow_of_nonneg`, `ENNReal.mul_rpow_of_ne_top`, `ENNReal.rpow_pos`, `ENNReal.rpow_eq_zero_iff`,
    `ENNReal.rpow_ne_top_of_ne_zero`, `ENNReal.rpow_lt_top_of_nonneg`, `ENNReal.rpow_lt_top_iff_of_pos`,
    `ENNReal.le_rpow_self_of_one_le`, `ENNReal.measurable_ofReal`, `le_self_add`, `le_add_self`;
  - norms and distances: `ofReal_norm`, `eNorm_neg`, `eNorm_mul`, `eNorm_zero`, `eNorm_ne_top`,
    `Real.eNorm_eq_ofReal`, `Real.eNorm_eq_ofReal_abs`, `Measurable.eNorm`, `eDist_eq_eNorm_sub`, `edist_dist`,
    `edist_self`, `edist_pos`, `edist_ne_top`, `edist_triangle`, `dist_eq_norm`, `dist_zero_left`,
    `measurable_edist_right`, `Measurable.edist`;
  - real powers: `Real.rpow_natCast`, `Real.rpow_add`, `Real.mul_rpow`, `Real.rpow_nonneg`, `Real.rpow_pos_of_pos`,
    `Real.zero_rpow`, `div_lt_iff₀`, `Module.finrank_pos`, `Module.nontrivial_of_finrank_pos`, `Nat.cast_sub`,
    `Nat.cast_add_one_pos`;
  - `Continuous.bounded_above_of_compact_support`, `ContDiff.continuous`, `isClosed_tsupport`;
  - order and algebra: `edist_self`, `edist_comm`, `mem_closedBall`, `abs_of_nonpos`, `nonpos_iff_eq_zero`,
    `Nat.one_le_iff_ne_zero`, `ENNReal.toReal_nonneg`, `mul_le_mul_of_nonneg_left`, `add_le_add_left`
    (`add_le_add_left : b ≤ c → ∀ a, b + a ≤ c + a` in this Mathlib; `add_le_add_right` is the other orientation,
    rv4 F2), `le_iSup_of_le`, `eq_top_iff`, `top_unique`, `mul_ne_zero`, `le_max_left`;
  - for the `L^∞` forms (§7a) and the `L¹_loc` form of the converse: `ae_le_eLpNormEssSup`, `eLpNorm_exponent_top`,
    `MemLp.eLpNorm_ne_top`, `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.toReal_le_of_le_ofReal`,
    `memLp_top_of_bound`, `Measure.addHaar_ball_of_pos`, `ENNReal.le_div_iff_mul_le`, `ENNReal.ofReal_div_of_pos`,
    `ae_restrict_iUnion_iff`, `Metric.iUnion_closedBall_nat`, `ae_lt_top'`, `locallyIntegrable_iff`,
    `locallyIntegrableOn_univ`, `le_abs_self`, `neg_abs_le`.

**Provides.**

| Lean name | content | used by |
|---|---|---|
| `subharmonic_Lp_plane` | **main**: `n = 2` ⇒ `u = 0` a.e., `μ = 0` | comparator |
| `subharmonic_Lp_newtonian` | **main**: `n ≥ 3` ⇒ `−u = c_n T₂μ` a.e., `T₂μ ∈ L^p`, `p > n/(n−2)` unless `μ = 0` | comparator |
| `exists_subharmonic_Lp_iff` | claim 5: `∃ u` ⟺ `T₂μ ∈ L^p` (`n ≥ 3`) | comparator (README main results), M04 corollary |
| `subharmonic_Lp_of_rieszPotential` | converse: `−c_n T₂μ` is an `L^p` solution | comparator (README main results) |
| `exists_subharmonic_Linfty_iff`, `exists_subharmonic_Linfty_iff_of_eq_two` (added, rv4 F5) | claim 5 at `p = ∞`: a bounded `u` exists iff `T₂μ` is bounded a.e. (`n ≥ 3`), iff `μ = 0` (`n = 2`) | optional comparator additions (README decision) |
| `exists_subharmonic_Lp_iff_of_eq_two`, `exists_subharmonic_Lp_iff_fracMaximal` | `n = 2`: `∃ u ⟺ μ = 0`; `n ≥ 3`, `p > 1`: `∃ u ⟺ μ*_2 ∈ L^p` | formalization.yaml |
| `harmonic_Lp_eq_zero`, `weakHarmonic_Lp_ae_eq_zero`, `subharmonic_Lp_unique`, `subharmonic_Lp_nonpos` | claims 1, 2 | — |
| `subharmonic_Lp_ae_eq_integral_fundSol`, `subharmonic_Lp_dominates`, `subharmonic_Lp_exponent` | claim 4 in M01's normalisation; the domination `|u| ≳ |x|^{2−n}`; the exponent | — |
| `measure_lt_top_of_rieszPotential_lt_top`, `measure_singleton_eq_zero_of_rieszPotential_lt_top`, `ae_rieszPotential_lt_top`, `setLIntegral_rieszPotential_lt_top`, `measure_ball_mul_le_rieszPotential`, `lintegral_compl_ball_edist_rpow_eq_top` | facts on `T_α μ` for any measure | anyone |
| `integrable_fundSol_mul_laplacian`, `isWeakLaplacian_newtonPotential` | the converse under the weaker hypothesis "`T₂μ` integrable on compact sets" (generalized from `T₂μ ∈ L^p`, so that it covers `L^∞`) | — |

---

## 0. Overview and route

**What the paper says** (p. 572–573). Let `u ∈ L^p(ℝⁿ)` be subharmonic with `μ = Δu`.
1. A harmonic `h ∈ L^p(ℝⁿ)` is `0` (mean-value property); so `u` is determined by `μ`.
2. `u ≤ 0` (sub-mean-value property).
3. Green decomposition in `B(0, R)`: `u = h_R + ∫_{|y|≤R} G_R(·, y) dμ(y)`, `h_R` the least harmonic majorant;
   `u ≤ h_R ≤ h_{R'} ≤ 0` (`R ≤ R'`); `h = lim h_R` is harmonic and in `L^p`, hence `0`; so
   `u(x) = lim_R ∫_{|y|≤R} G_R(x, y) dμ(y)`.
4. `G_R(x, y) → c_n |x − y|^{2−n}` (`n > 2`) and `→ −∞` (`n = 2`, with `c₂ < 0`, see N11-4); by monotone convergence
   there are no nonzero subharmonic functions in `L^p(ℝ²)`, and for `n > 2` they are exactly the Newtonian potentials
   `u = c_n ∫ |x − y|^{2−n} dμ(y)` in `L^p`.
5. Unless `μ = 0`, `|u(x)|` dominates `|x|^{2−n}` for large `|x|`, so `p > n/(n − 2)`; the question is equivalent to
   `T₂μ ∈ L^p(ℝⁿ)`.

**Route (NOTEBOOK N11-2, D).** No Green functions of balls and no harmonic majorants. We use M02's mollified
identity (README §2.7): for a.e. `x` and **every** `R > 0`,

`u(x) ≤ u * η_R(x)` and `∫ ψ_{0,R}(x − y) dμ(y) = u * η_R(x) − u(x)`
(`IsWeakLaplacian.ae_mollify_sub_eq_lintegral`, `ψ_{0,R} = meanValueKernel R = Γ_R − Γ ≥ 0`).

The roles are: `u * η_R ↔ h_R` (both `≥ u`, nondecreasing in `R`, tending to `0` as `R → ∞`), and
`ψ_{0,R}(x − ·) ↔ −G_R(x, ·)` (both `≥ 0`, nondecreasing in `R`). Then:
- `u * η_R(x) → 0` as `R → ∞` for **every** `x`, by Hölder (`tendsto_mollify_atTop_of_memLp`, `p < ∞`). With
  `u ≤ u * η_R` this gives `u ≤ 0` a.e. (claim 2; this part needs no finiteness of `μ`).
- With `R_k = k + 1`: `∫ ψ_{0,R_k}(x − y) dμ(y) = ofReal(u * η_{R_k}(x) − u(x)) → ofReal(−u(x))`, and by monotone
  convergence (`lintegral_iSup`) the left side tends to `∫ sup_k ψ_{0,R_k}(x − y) dμ(y)`.
- `sup_k ψ_{0,R_k}(z)`, computed from M02's limits:
  - `n ≥ 3`: `= c_n ‖z‖ₑ^{2−n}` for **every** `z` (`= ∞` at `z = 0` on both sides), `c_n = 1/((n−2)σ_n)`;
  - `n = 2`: `= ∞` for every `z`.
- Hence, for a.e. `x`:
  - `n ≥ 3`: `ofReal(−u(x)) = ofReal(c_n) · T₂μ(x)` (no discussion of atoms is needed);
  - `n = 2`: `ofReal(−u(x)) = ∞ · μ(E)`, which forces `μ(E) = 0` and then `u(x) = 0`. Liouville is not even needed.
- The converse (`T₂μ ∈ L^p` ⇒ `−c_n T₂μ` solves `Δu = μ`), which the paper leaves implicit in "exactly those"
  (N11-5), is Fubini plus M01's representation formula `Φ(y) = ∫ Γ(y − x) ΔΦ(x) dx`.
- The exponent bound is the paper's argument with explicit constants:
  `T₂μ(x) ≥ μ(B(0,ρ)) (2|x|)^{2−n}` for `|x| ≥ ρ`, and `∫_{|x|≥ρ} |x|^{−s} dx = ∞` for `s ≤ n`.

**Conventions.**
- `E` is a finite-dimensional real inner product space, `n = finrank ℝ E`, `volume` its Lebesgue measure.
- `p : ℝ`, `1 ≤ p`, and "`u ∈ L^p`" is `MemLp u (ENNReal.ofReal p) volume` (README §2.5). Since
  `ENNReal.ofReal p ≠ ∞`, this builds in `p < ∞`, which claims 1–4 need (N11-1). Claim 5 also holds at `p = ∞`;
  it is stated separately with `MemLp u ∞ volume` (§7a). M02's lemmas take `p : ℝ≥0∞`; pass
  `ENNReal.one_le_ofReal.2 hp` and `ENNReal.ofReal_ne_top`.
- "Subharmonic `u` with `Δu = μ`" is `IsWeakLaplacian univ u μ` (README §2.3).
- Local finiteness on `Ω = univ` is `hμ : ∀ K : Set E, IsCompact K → μ K < ∞` (README §2.4 with the vacuous
  `K ⊆ univ` dropped). When calling M02, pass `fun K hK _ ↦ hμ K hK`. It is needed exactly in claims 3–5 (N11-3).
- Main statements (`subharmonic_Lp_plane`, `subharmonic_Lp_newtonian`, `subharmonic_Lp_of_rieszPotential`,
  `exists_subharmonic_Lp_iff`) use only `Defs.lean` and Mathlib. The constant `c_n` is written there as
  `(((finrank ℝ E : ℝ) - 2) * (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹` (M00 §2.3). This is `newtonConst E`
  by `rfl` (`newtonConst_eq`), because `sphereArea E = finrank ℝ E * volume.real (ball 0 1)` by definition. Proofs
  use `newtonConst`; to pass between the two forms use `newtonConst_eq ▸ …` or `rw [← newtonConst_eq]`.
- Dimension hypotheses: main statements take `hn : finrank ℝ E = 2` or `hn : 3 ≤ finrank ℝ E`. When a proof needs
  `[Nontrivial E]`: `have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)` (the style
  linter wants `have`, not `haveI`).
- `(2 : ℝ) < n` and `(2 : ℝ) ≤ n` from `3 ≤ n`: `by exact_mod_cast (show 2 < finrank ℝ E by omega)`. Likewise
  `(0 : ℝ) < n − 2`: `have : (3 : ℝ) ≤ n := by exact_mod_cast hn; linarith`.

**What is left to prove.** The assembly theorems are already proved in the scaffold, from the stated helpers:
`subharmonic_Lp_unique`, `lintegral_iSup_meanValueKernel_of_three_le`, `lintegral_iSup_meanValueKernel_of_eq_two`,
`subharmonic_Lp_plane`, `ae_ofReal_neg_eq_rieszPotential`, `subharmonic_Lp_exponent`, `subharmonic_Lp_newtonian`,
`subharmonic_Lp_of_rieszPotential`, `exists_subharmonic_Lp_iff`, `exists_subharmonic_Lp_iff_of_eq_two`, the claim-1
wrappers, and `exists_subharmonic_Lp_iff_fracMaximal`. These proofs also check that the main statements fit the
helpers. The 23 `sorry`s, each estimated at ≤ 50 lines of Lean, are listed below in proof order:
- §1: `newtonConst_pos`, `neg_fundSol_eq`, `fundSol_sub_eq_neg_toReal`, `enorm_fundSol_sub_le`;
- §2: `subharmonic_Lp_nonpos`;
- §3: `ae_ofReal_neg_eq_lintegral_iSup`, `iSup_meanValueKernel_of_three_le`, `iSup_meanValueKernel_of_eq_two`;
- §5: `lintegral_rieszPotential_rpow_lt_top_of_subharmonic`, `ae_rieszPotential_lt_top`,
  `measure_singleton_eq_zero_of_rieszPotential_lt_top`, `integral_fundSol_eq_neg_rieszPotential`,
  `subharmonic_Lp_ae_eq_integral_fundSol`;
- §6: `exists_measure_ball_pos`, `measure_ball_mul_le_rieszPotential`, `lintegral_compl_ball_edist_rpow_eq_top`,
  `subharmonic_Lp_dominates`, `div_lt_of_lintegral_rieszPotential_rpow_lt_top`;
- §7: `measure_lt_top_of_rieszPotential_lt_top`, `setLIntegral_rieszPotential_lt_top`, `memLp_newtonPotential`,
  `integrable_fundSol_mul_laplacian`, `isWeakLaplacian_newtonPotential`;
- §7a (`p = ∞`, rv4 F5): `exists_ae_lintegral_iSup_meanValueKernel_le`, `memLp_top_newtonPotential`,
  `exists_subharmonic_Linfty_iff` (`exists_subharmonic_Linfty_iff_of_eq_two` is proved in the scaffold).

**Instances.** `exists_measure_ball_pos` omits `[InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]`;
`measure_ball_mul_le_rieszPotential`, `measure_singleton_eq_zero_of_rieszPotential_lt_top` and
`measure_lt_top_of_rieszPotential_lt_top` omit `[FiniteDimensional ℝ E]` (`omit … in`). Statements that mention
`volume`, `fundSol`, `sphereArea` or `meanValueKernel` need `[FiniteDimensional ℝ E]`.

**Antitonicity of `ℝ≥0∞` powers with a nonpositive exponent** is used twice (§6, `measure_ball_mul_le_rieszPotential`,
and §7, `measure_lt_top_of_rieszPotential_lt_top`). Use M00's shared lemma
`BrOC.ennreal_rpow_le_rpow_of_nonpos (hxy : x ≤ y) (hz : z ≤ 0) : y ^ z ≤ x ^ z` (`Basic.lean`, a module, already
imported; rv4 F1, rv6 F4; M03's plain-file copy was deleted). Mathlib has no `ENNReal.rpow_le_rpow_of_nonpos`.
(The earlier inline snippet `rw [← neg_neg z, ENNReal.rpow_neg, ENNReal.rpow_neg]` did not compile: the second
rewrite hits the term produced by the first; the M00 proof passes explicit arguments.)

---

## 1. The constant `c_n` and the kernel `Γ`

**`newtonConst E := (((n : ℝ) − 2) · sphereArea E)⁻¹`**, `newtonConst_eq` (`rfl`, already proved).

**`newtonConst_pos`** (`3 ≤ n`). With `Nontrivial E` (from `hn`): `(n : ℝ) − 2 > 0` and `sphereArea_pos`, so
`inv_pos.2 (mul_pos _ sphereArea_pos)`.

**`neg_fundSol_eq`** (`n ≠ 2`). Unfold `fundSol`; `ite_eq_right hn` (`if_neg` is deprecated) leaves `−(‖z‖^{2−n}) / ((n−2)σ_n)`. Then
`neg_div`, `neg_neg`, `div_eq_inv_mul`; the result is `newtonConst E * ‖z‖^{2−n}` by definition (`rfl`).
(If `σ_n = 0`, both sides are `0`; no case split is needed since the rewriting is an identity.)

**`fundSol_sub_eq_neg_toReal`** (`n ≠ 2`). Let `s := 2 − (n : ℝ)`; `s ≠ 0` (from `hn` by `exact_mod_cast`).
Rewrite `fundSol (x − y) = −(−fundSol (x − y))` and use `neg_fundSol_eq hn`. It remains to show
`‖x − y‖ ^ s = (edist x y ^ s).toReal`.
- `x = y`: the left side is `0 ^ s = 0` (`Real.zero_rpow`, `s ≠ 0`). On the right, `edist x x = 0` (`edist_self`)
  and `0 ^ s` is `⊤` for `s < 0` (`ENNReal.zero_rpow_of_neg`) or `0` for `s > 0` (`ENNReal.zero_rpow_of_pos`);
  `toReal` of either is `0` (`ENNReal.toReal_top`).
- `x ≠ y`: `edist x y = ofReal ‖x − y‖` (`edist_dist`, `dist_eq_norm`), `‖x − y‖ > 0`, so
  `ofReal ‖x − y‖ ^ s = ofReal (‖x − y‖ ^ s)` (`ENNReal.ofReal_rpow_of_pos`) and `ENNReal.toReal_ofReal`
  (`Real.rpow_nonneg`).

**`enorm_fundSol_sub_le`** (`3 ≤ n`). By the previous lemma (`n ≠ 2`),
`‖fundSol (x − y)‖ₑ = ‖c t‖ₑ` with `c = newtonConst E > 0`, `t = (edist x y ^ s).toReal ≥ 0` (`eNorm_neg`). Then
`‖c t‖ₑ = ofReal (c t) = ofReal c · ofReal t` (`Real.eNorm_eq_ofReal`, `ENNReal.ofReal_mul`) and
`ofReal t ≤ edist x y ^ s` (`ENNReal.ofReal_toReal_le`); `gcongr`.

---

## 2. Claims 1 and 2

**`harmonic_Lp_eq_zero`, `weakHarmonic_Lp_ae_eq_zero`.** Proved in the scaffold (one-line wrappers of M02's
Liouville with `ENNReal.one_le_ofReal.2 hp`, `ENNReal.ofReal_ne_top`).

**`subharmonic_Lp_unique`** (proved in the scaffold). `huμ.sub hvμ : IsWeakLaplacian univ (fun x ↦ u x − v x) 0` (M02, no finiteness
hypothesis), `hu.sub hv : MemLp (u − v) (ofReal p) volume` (`MemLp.sub`; `u − v` and `fun x ↦ u x − v x` agree by
`rfl`). `weakHarmonic_Lp_ae_eq_zero hp` gives `u x − v x = 0` a.e.; `filter_upwards` and `sub_eq_zero.1`.

**`subharmonic_Lp_nonpos`** (no `hμ`).
1. `ae_tendsto_mollify isOpen_univ h.1` (`h.1 : LocallyIntegrableOn u univ`): for a.e. `x`,
   `mollify r u x → u x` as `r → 0⁺` (apply to `mem_univ x`). Filter upwards in this set.
2. For `R > 0`: `u x ≤ mollify R u x`. Use `le_of_tendsto` with the eventual bound
   `∀ᶠ r in 𝓝[>] 0, mollify r u x ≤ mollify R u x`, from `Ioc_mem_nhdsGT hR` and
   `h.mollify_mono hr.1 hr.2 (subset_univ _)` (M02; the Bochner pairing of the nonnegative kernel is `≥ 0`
   whatever `μ` is).
3. `mollify R u x → 0` as `R → ∞` (`tendsto_mollify_atTop_of_memLp (ENNReal.one_le_ofReal.2 hp)
   ENNReal.ofReal_ne_top hu x`). `ge_of_tendsto` with `(eventually_gt_atTop 0).mono` and step 2 gives
   `u x ≤ 0`. (The goal `u x ≤ (0 : E → ℝ) x` is closed after `Pi.zero_apply`.)

---

## 3. The limit identity and the kernels as `R → ∞`

Notation: `g k := (k : ℝ) + 1`; `hgpos : 0 < g k` (`Nat.cast_add_one_pos`);
`hg : Tendsto g atTop atTop` (`Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop`);
`g` is monotone (`add_le_add_left (Nat.cast_le.2 hkl) 1`, which gives `k + 1 ≤ l + 1` in this Mathlib; or
`by gcongr`. `add_le_add_right` would give `1 + k ≤ 1 + l` and fails to elaborate here, rv4 F2).

**`ae_ofReal_neg_eq_lintegral_iSup`** (`[Nontrivial E]`, `hμ`).
1. Filter upwards in `h.ae_mollify_sub_eq_lintegral (fun K hK _ ↦ hμ K hK)`. Fix such an `x`. For each `k`, the
   hypothesis at `R = g k` (`hgpos k`, `subset_univ _`) gives `u x ≤ mollify (g k) u x` and
   `a k = ofReal (mollify (g k) u x − u x)`, where `a k := ∫⁻ y, meanValueKernel (g k) (x − y) ∂μ`.
2. `hm : Tendsto (fun k ↦ mollify (g k) u x) atTop (𝓝 0)`: `(tendsto_mollify_atTop_of_memLp _ _ hu x).comp hg`.
3. `u x ≤ 0`: `ge_of_tendsto' hm (fun k ↦ (key k).1)`.
4. `a k → ofReal (−u x)`: `ENNReal.tendsto_ofReal (hm.sub_const (u x))`, `zero_sub`, then
   `Tendsto.congr (fun k ↦ (key k).2.symm)`.
5. Monotone convergence. `F k y := meanValueKernel (g k) (x − y)`.
   - Measurable: `(measurable_meanValueKernel _).comp (measurable_const.sub measurable_id)`.
   - Monotone in `k`: `meanValueKernel_mono (hgpos k) (g_mono hkl) _` (M02).
   - `lintegral_iSup` gives `∫⁻ ⨆ₖ F k = ⨆ₖ a k`, and `tendsto_atTop_iSup` (with `lintegral_mono`) gives
     `a k → ⨆ₖ a k`.
6. `tendsto_nhds_unique` of 4 and 5.

**`iSup_meanValueKernel_of_three_le`** (`3 ≤ n`). `Nontrivial E` from `hn`. `c := newtonConst E > 0`.
- `z = 0`. Right side: `‖0‖ₑ = 0` (`eNorm_zero`), `0 ^ (2 − n) = ⊤` (`ENNReal.zero_rpow_of_neg`, `2 − n < 0`),
  `ofReal c · ⊤ = ⊤` (`ENNReal.mul_top`, `(ENNReal.ofReal_pos.2 hc).ne'`). Left side: the term `k = 0` is
  `meanValueKernel 1 0 = ⊤` (`Nat.cast_zero`, `zero_add`, `meanValueKernel_zero (by omega) one_pos`), so
  `eq_top_iff.2 (le_iSup_of_le 0 _)`.
- `z ≠ 0`. The sequence `k ↦ meanValueKernel (g k) z` is monotone (as above) and tends to `ofReal (−fundSol z)`
  (`(tendsto_meanValueKernel_atTop_of_three_le hn hz).comp hg`). A monotone sequence tends to its supremum
  (`tendsto_atTop_iSup`), so `⨆ = ofReal (−fundSol z)` (`tendsto_nhds_unique`). Then
  `−fundSol z = c ‖z‖^{2−n}` (`neg_fundSol_eq (by omega)`), `ofReal (c t) = ofReal c · ofReal t`
  (`ENNReal.ofReal_mul hc.le`), `ofReal (‖z‖^{2−n}) = ofReal ‖z‖ ^ (2−n)`
  (`(ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hz)).symm`) and `ofReal ‖z‖ = ‖z‖ₑ` (`ofReal_norm`).

**`iSup_meanValueKernel_of_eq_two`** (`n = 2`). `Nontrivial E` from `hn`. Monotone sequence with limit `∞`
(`(tendsto_meanValueKernel_atTop_of_eq_two hn z).comp hg`); `tendsto_nhds_unique` with `tendsto_atTop_iSup`.

**`lintegral_iSup_meanValueKernel_of_three_le`** (proved). `simp_rw [iSup_meanValueKernel_of_three_le hn, ← eDist_eq_eNorm_sub]`,
then `lintegral_const_mul' _ _ ENNReal.ofReal_ne_top`; the remaining integral is `rieszPotential 2 μ x` by
definition (the exponent is `(2 : ℝ) − (finrank ℝ E : ℝ)` in both).

**`lintegral_iSup_meanValueKernel_of_eq_two`** (proved). `simp_rw [iSup_meanValueKernel_of_eq_two hn]; exact lintegral_const ∞`.

---

## 4. Claim 3: the plane (`subharmonic_Lp_plane`, proved in the scaffold)

`Nontrivial E` from `hn`. Let `H := ae_ofReal_neg_eq_lintegral_iSup hp hμ hu h`, rewritten under the binder with
`lintegral_iSup_meanValueKernel_of_eq_two hn μ`:
`H : ∀ᵐ x, u x ≤ 0 ∧ ofReal (−u x) = ∞ * μ univ`.
1. `μ univ = 0`. Take a point of the a.e. set: `obtain ⟨x, -, hx⟩ := H.exists`. If `μ univ ≠ 0`, then
   `∞ * μ univ = ∞` (`ENNReal.top_mul`), contradicting `ENNReal.ofReal_ne_top`.
2. `μ = 0` by `Measure.measure_univ_eq_zero.1`.
3. `u = 0` a.e.: `filter_upwards [H] with x ⟨hle, hx⟩`. Rewrite `hx` with step 1 and `mul_zero`:
   `ofReal (−u x) = 0`, so `−u x ≤ 0` (`ENNReal.ofReal_eq_zero`). With `hle`, `u x = 0` (`le_antisymm`).

(This also re-proves claim 1 for subharmonic functions in the plane without Weyl's lemma.)

---

## 5. Claim 4: `n ≥ 3`, Newtonian potentials

**`ae_ofReal_neg_eq_rieszPotential`** (proved). `Nontrivial E`; `(ae_ofReal_neg_eq_lintegral_iSup hp hμ hu h).mono` and
`lintegral_iSup_meanValueKernel_of_three_le hn μ x` in the second component.

**`lintegral_rieszPotential_rpow_lt_top_of_subharmonic`.** Let `A := ofReal (newtonConst E)`, `A ≠ 0`, `A ≠ ⊤`;
`p > 0`.
1. A.e. `A · T₂μ(x) ≤ ‖u x‖ₑ`: from the previous lemma, `A · T₂μ(x) = ofReal (−u x) ≤ ofReal |u x| = ‖u x‖ₑ`
   (`ENNReal.ofReal_le_ofReal (neg_le_abs _)`, `Real.eNorm_eq_ofReal_abs`).
2. Raise to the power `p ≥ 0` (`ENNReal.rpow_le_rpow`) and split (`ENNReal.mul_rpow_of_nonneg`):
   `A^p · T₂μ(x)^p ≤ ‖u x‖ₑ^p` a.e.
3. `A^p · ∫⁻ T₂μ^p = ∫⁻ A^p · T₂μ^p` (`lintegral_const_mul _ ((measurable_rieszPotential 2 μ).pow_const p)`)
   `≤ ∫⁻ ‖u‖ₑ^p` (`lintegral_mono_ae`) `< ∞`: `lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top` with `ofReal p ≠ 0`,
   `≠ ∞`, `hu.eLpNorm_lt_top`, and `(ENNReal.ofReal p).toReal = p` (`ENNReal.toReal_ofReal`).
4. `A^p ≠ 0` (`ENNReal.rpow_pos`), so `ENNReal.lt_top_of_mul_ne_top_right`.

**`ae_rieszPotential_lt_top`** (`p > 0`). `ae_lt_top ((measurable_rieszPotential α μ).pow_const p) hT.ne` gives
`T^p < ∞` a.e.; `(ENNReal.rpow_lt_top_iff_of_pos hp).1`.

**`measure_singleton_eq_zero_of_rieszPotential_lt_top`** (`α < n`).
`∫⁻ y in {x}, edist x y ^ (α − n) ∂μ ≤ T_α μ(x)` (`setLIntegral_le_lintegral`). The left side is
`edist x x ^ (α − n) · μ{x} = ⊤ · μ{x}` (`lintegral_singleton`, `edist_self`, `ENNReal.zero_rpow_of_neg`). If
`μ{x} ≠ 0` it is `⊤` (`ENNReal.top_mul`), contradicting `hx`.

**`integral_fundSol_eq_neg_rieszPotential`** (`3 ≤ n`, `T₂μ(x) < ∞`).
1. `μ{x} = 0` (previous lemma, `(2 : ℝ) < n`).
2. `simp_rw [fundSol_sub_eq_neg_toReal (by omega) x]`, then `integral_neg`, `integral_const_mul`.
3. `integral_toReal` (`f y := edist x y ^ (2 − n)`):
   - `AEMeasurable`: `(measurable_edist_right.pow_const _).aemeasurable`;
   - `∀ᵐ y ∂μ, f y < ∞`: by `ae_iff` and `measure_mono_null` it suffices that `{y | ¬ f y < ∞} ⊆ {x}`. For
     `y ≠ x`, `edist x y ≠ 0` (`edist_pos.2`), `≠ ⊤` (`edist_ne_top`), so `f y ≠ ⊤`
     (`ENNReal.rpow_ne_top_of_ne_zero`).
4. `∫⁻ f dμ = rieszPotential 2 μ x` by definition.

**`subharmonic_Lp_ae_eq_integral_fundSol`.** `hT := lintegral_rieszPotential_rpow_lt_top_of_subharmonic …`.
Filter upwards in `ae_ofReal_neg_eq_rieszPotential` and `ae_rieszPotential_lt_top (by linarith) hT`. At such `x`,
rewrite the right side with `integral_fundSol_eq_neg_rieszPotential hn hfin`. Apply `ENNReal.toReal` to
`ofReal (−u x) = ofReal c · T₂μ(x)`: `ENNReal.toReal_ofReal (neg_nonneg.2 hle)` and
`ENNReal.toReal_ofReal_mul _ _ hc.le` give `−u x = c (T₂μ x).toReal`; `linarith`.

---

## 6. `p > n/(n − 2)` unless `μ = 0`

**`exists_measure_ball_pos`.** By contradiction (`push Not`; `push_neg` is deprecated in this Mathlib, rv4 F4): `μ (ball 0 ρ) = 0` for every `ρ > 0`
(`nonpos_iff_eq_zero`). Then `μ univ = μ (⋃ₖ ball 0 (k + 1)) = 0` (`Metric.iUnion_ball_nat_succ`,
`measure_iUnion_null`), so `μ = 0` (`Measure.measure_univ_eq_zero`).

**`measure_ball_mul_le_rieszPotential`** (`α ≤ n`, `ρ ≤ dist a x`). Write `w := (2 · edist a x) ^ (α − n)`.
`μ(B(a,ρ)) · w = ∫⁻_{B(a,ρ)} w dμ` (`setLIntegral_const`, `mul_comm`) `≤ ∫⁻_{B(a,ρ)} edist x y ^ (α − n) dμ`
(`setLIntegral_mono' measurableSet_ball`) `≤ T_α μ(x)` (`setLIntegral_le_lintegral`). Pointwise, for
`y ∈ B(a, ρ)` (`mem_ball`: `dist y a < ρ`):
`edist x y ≤ edist x a + edist a y ≤ edist a x + edist a x = 2 · edist a x` (`edist_triangle`, `edist_comm`,
`two_mul`; `edist a y = ofReal (dist a y) ≤ ofReal (dist a x) = edist a x` by `edist_dist`,
`ENNReal.ofReal_le_ofReal`, `dist_comm`, `hy.le.trans hx`), and then the antitonicity of `t ↦ t^{α−n}`
(`α − n ≤ 0`; `ennreal_rpow_le_rpow_of_nonpos`, M00, §0). (If `x = a`, then `ρ ≤ 0` and the ball is empty; no case split is needed.)

**`lintegral_compl_ball_edist_rpow_eq_top`** (`[Nontrivial E]`, `ρ > 0`, `s ≤ n`). Let
`f t := ENNReal.ofReal t ^ (−s)` (measurable: `ENNReal.measurable_ofReal.pow_const _`) and `a := (n : ℝ) − 1 − s`,
so `a ≥ −1`.
1. `edist x y = ofReal ‖x − y‖` (`edist_dist`, `dist_eq_norm`), so the integrand is `f ‖x − y‖`.
   `lintegral_compl_ball_comp_norm_sub x hρ.le hf` gives
   `= ofReal σ_n · ∫⁻_{t ∈ Ici ρ} ofReal (t^{n−1}) · f t` (`t^{n−1}` is a natural power).
2. On `Ici ρ` (`t ≥ ρ > 0`): `ofReal (t^{n−1}) · f t = ofReal (t^a)`. Use `ENNReal.ofReal_rpow_of_pos`,
   `← ENNReal.ofReal_mul (pow_nonneg _ _)`, `← Real.rpow_natCast`, and
   `((n − 1 : ℕ) : ℝ) = n − 1` (`Nat.cast_sub (Nat.one_le_iff_ne_zero.2 Module.finrank_pos.ne')`). Then
   `← Real.rpow_add ht`; `ring_nf` on the exponent. Apply `setLIntegral_congr_fun measurableSet_Ici`.
3. `∫⁻_{Ici ρ} ofReal (t^a) ≥ ∫⁻_{Ioi ρ} ofReal (t^a)` (`lintegral_mono_set Ioi_subset_Ici_self`) `= ⊤`. Suppose it
   is `< ⊤`. Then `IntegrableOn (fun t ↦ t ^ a) (Ioi ρ)`: build it as
   `⟨(measurable_id.pow_const a).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).2 hlt⟩`, where
   `h0 : 0 ≤ᵐ[volume.restrict (Ioi ρ)] fun t ↦ t ^ a` holds by `ae_restrict_of_forall_mem measurableSet_Ioi` and
   `Real.rpow_nonneg`. But `integrableOn_Ioi_rpow_iff hρ` says this forces `a < −1`. Contradiction.
4. `ofReal σ_n ≠ 0` (`sphereArea_pos`), so the product is `⊤` (`ENNReal.mul_top`).

**`subharmonic_Lp_dominates`.**
1. `obtain ⟨ρ, hρ, hm⟩ := exists_measure_ball_pos hμ0`, `m := μ (ball 0 ρ)`. `m < ∞`, since
   `m ≤ μ (closedBall 0 ρ) < ∞` (`measure_mono ball_subset_closedBall`, `hμ _ (isCompact_closedBall 0 ρ)`).
2. `C := newtonConst E · m.toReal · 2^{2−n} > 0` (`newtonConst_pos`, `ENNReal.toReal_pos hm.ne' hmfin.ne`,
   `Real.rpow_pos_of_pos two_pos`).
3. Filter upwards in `ae_ofReal_neg_eq_rieszPotential` and `ae_rieszPotential_lt_top` (with `hT` from
   `lintegral_rieszPotential_rpow_lt_top_of_subharmonic`). Fix `x` with `ρ ≤ ‖x‖`, so `‖x‖ > 0`.
   - `|u x| = −u x = c (T₂μ x).toReal`: `abs_of_nonpos hle`, and `toReal` as in §5.
   - `measure_ball_mul_le_rieszPotential (α := 2) _ μ 0 (by rwa [dist_zero_left])` gives
     `m · (2 · edist 0 x)^{2−n} ≤ T₂μ(x)`. Apply `ENNReal.toReal_mono hfin.ne`.
   - The left `toReal` is `m.toReal · (2‖x‖)^{2−n} = m.toReal · 2^{2−n} ‖x‖^{2−n}`. Use `edist 0 x = ofReal ‖x‖`
     (`edist_dist`, `dist_zero_left`), `2 = ofReal 2` (`ENNReal.ofReal_ofNat`), `ENNReal.ofReal_mul`,
     `ENNReal.ofReal_rpow_of_pos`, `ENNReal.toReal_mul`, `ENNReal.toReal_ofReal`, `Real.mul_rpow`.
   - Multiply by `c > 0` (`mul_le_mul_of_nonneg_left`).

**`div_lt_of_lintegral_rieszPotential_rpow_lt_top`** (`3 ≤ n`, `p > 0`, `μ ≠ 0`).
1. `Nontrivial E`; `ρ, m` as above (`m > 0`, possibly `m = ∞`).
2. `rw [div_lt_iff₀ (n − 2 > 0)]`; by contradiction assume `p (n − 2) ≤ n`. Put `s := (n − 2) p`, so `s ≤ n`.
3. For `x ∈ (ball 0 ρ)ᶜ` (so `ρ ≤ dist 0 x`, via `mem_compl_iff`, `mem_ball`, `not_lt`, `dist_comm`):
   `(m^p · 2^{−s}) · edist 0 x ^ {−s} = (m · (2 · edist 0 x)^{2−n})^p ≤ T₂μ(x)^p`.
   - The equality uses `ENNReal.mul_rpow_of_nonneg _ _ hp.le`, `← ENNReal.rpow_mul`, `(2 − n) p = −s` (`ring`),
     `ENNReal.mul_rpow_of_ne_top ENNReal.ofNat_ne_top (edist_ne_top _ _)` and `mul_assoc`.
   - The inequality uses `ENNReal.rpow_le_rpow (measure_ball_mul_le_rieszPotential _ μ 0 hx) hp.le`.
4. `K := m^p · 2^{−s} ≠ 0`: by `ENNReal.rpow_eq_zero_iff` neither factor vanishes (`m ≠ 0`, `p > 0`; `2 ≠ 0, ⊤`).
5. `⊤ = K · ∫⁻_{(ball 0 ρ)ᶜ} edist 0 x ^ {−s}` (`lintegral_compl_ball_edist_rpow_eq_top 0 hρ hs`, `ENNReal.mul_top`)
   `= ∫⁻_{(ball 0 ρ)ᶜ} K · edist 0 x ^ {−s}`
   (`lintegral_const_mul _ (measurable_edist_right.pow_const _)`; use the measurable version, since `K` may be `⊤`)
   `≤ ∫⁻_{(ball 0 ρ)ᶜ} T₂μ^p` (`setLIntegral_mono'`, step 3) `≤ ∫⁻ T₂μ^p` (`setLIntegral_le_lintegral`).
   This contradicts `hT`.

**`subharmonic_Lp_exponent`** (proved). `div_lt_of_lintegral_rieszPotential_rpow_lt_top hn (by linarith) hμ0` applied to
`lintegral_rieszPotential_rpow_lt_top_of_subharmonic hn hp hμ hu h`.

**`subharmonic_Lp_newtonian`** (main; proved from the helpers). The three components are `ae_ofReal_neg_eq_rieszPotential` (the constant
matches by `newtonConst_eq`, `rfl`), `lintegral_rieszPotential_rpow_lt_top_of_subharmonic`, and
`fun hμ0 ↦ subharmonic_Lp_exponent … hμ0`.

---

## 7. The converse: Newtonian potentials in `L^p` are solutions

Throughout (except where `hT` is said to be local), `hT : ∫⁻ x, T₂μ(x)^p < ∞`. **No** local finiteness
hypothesis is assumed, since it follows from `hT`. The two Fubini lemmas `integrable_fundSol_mul_laplacian` and
`isWeakLaplacian_newtonPotential` only need the local form `hT : ∀ K, IsCompact K → ∫⁻ x in K, T₂μ(x) < ∞`
(generalized from `T₂μ ∈ L^p` so that they also serve the `L^∞` case, §7a); for `T₂μ ∈ L^p`, `1 ≤ p`, pass
`fun K hK ↦ setLIntegral_rieszPotential_lt_top hp hT hK`.

**`measure_lt_top_of_rieszPotential_lt_top`** (`α ≤ n`).
1. `hK.isBounded.subset_closedBall x₀` gives `r` with `K ⊆ closedBall x₀ r`. Put `ρ := max r 1 > 0`, so
   `K ⊆ closedBall x₀ ρ` (`closedBall_subset_closedBall (le_max_left _ _)`).
2. `b := (ofReal ρ)^{α−n} > 0` (`ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hρ) ENNReal.ofReal_ne_top`).
3. `b · μ K = ∫⁻_K b dμ ≤ ∫⁻_K edist x₀ y ^ {α−n} dμ ≤ T_α μ(x₀) < ∞`. The middle step: for `y ∈ K`,
   `edist x₀ y = ofReal (dist x₀ y) ≤ ofReal ρ` (`mem_closedBall`, `dist_comm`); then antitonicity
   (`ennreal_rpow_le_rpow_of_nonpos`, §0) and
   `setLIntegral_mono' hK.measurableSet`.
4. `ENNReal.lt_top_of_mul_ne_top_right _ hb.ne'`.

**`setLIntegral_rieszPotential_lt_top`** (`1 ≤ p`, `K` compact).
- Pointwise, `T ≤ 1 + T^p`: if `T ≤ 1`, use `le_self_add`; if `1 ≤ T`, use `T ≤ T^p`
  (`ENNReal.le_rpow_self_of_one_le h1 hp`) and `le_add_self`.
- `∫⁻_K T ≤ ∫⁻_K (1 + T^p) = volume K + ∫⁻_K T^p` (`lintegral_add_left measurable_const`, `setLIntegral_const`,
  `one_mul`).
- This is `< ∞` (`ENNReal.add_lt_top`): `hK.measure_lt_top`, and `∫⁻_K T^p ≤ ∫⁻ T^p < ∞`
  (`setLIntegral_le_lintegral`).

**`memLp_newtonPotential`** (`p > 0`, any `c`). `v x := −(c (T₂μ x).toReal)`.
- `AEStronglyMeasurable`: `(((measurable_rieszPotential 2 μ).ennreal_toReal.const_mul c).neg).aestronglyMeasurable`.
- `‖v x‖ₑ ≤ ‖c‖ₑ · T₂μ(x)` for every `x`: `eNorm_neg`, `eNorm_mul`, `Real.eNorm_eq_ofReal ENNReal.toReal_nonneg`,
  `ENNReal.ofReal_toReal_le`. (Where `T₂μ = ∞`, `v = 0`.)
- `eLpNorm < ∞` by `eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top` (`ofReal p ≠ 0` from `p > 0`, `≠ ∞`), with
  `(ofReal p).toReal = p`. Then `∫⁻ ‖v‖ₑ^p ≤ ∫⁻ (‖c‖ₑ T₂μ)^p = ‖c‖ₑ^p ∫⁻ T₂μ^p < ∞`
  (`ENNReal.rpow_le_rpow`, `ENNReal.mul_rpow_of_nonneg`, `lintegral_const_mul`, `ENNReal.mul_lt_top`,
  `ENNReal.rpow_lt_top_of_nonneg hp.le eNorm_ne_top`).

**`integrable_fundSol_mul_laplacian`** (`3 ≤ n`, `[SFinite μ]`, local `hT`, `Φ` a test function on `univ`).
Let `F (x, y) := fundSol (x − y) · ΔΦ(x)`.
1. **Measurability.** `hΔ : Continuous (Δ Φ) := (hΦ.laplacian.contDiff (k := 0)).continuous`. By
   `fundSol_sub_eq_neg_toReal`, `F = fun z ↦ −(c (edist z.1 z.2 ^ s).toReal) · ΔΦ z.1` (`funext`). It is measurable:
   `((measurable_fst.edist measurable_snd).pow_const s).ennreal_toReal.const_mul c |>.neg |>.mul
   (hΔ.measurable.comp measurable_fst)`. Then `.aestronglyMeasurable`.
2. **Finite integral.** `HasFiniteIntegral F (volume.prod μ)` is `∫⁻ ‖F‖ₑ < ∞`.
   - `lintegral_prod _ hF.eNorm.aemeasurable` gives `∫⁻ x, ∫⁻ y, ‖F(x,y)‖ₑ ∂μ ∂volume`.
   - Inner integral: `‖F(x,y)‖ₑ = ‖fundSol (x−y)‖ₑ · ‖ΔΦ x‖ₑ` (`eNorm_mul`) `≤ ofReal c · edist x y^{2−n} · ‖ΔΦ x‖ₑ`
     (`enorm_fundSol_sub_le`). Hence `∫⁻ y … ≤ ‖ΔΦ x‖ₑ · ofReal c · T₂μ(x)` (`lintegral_mono`,
     `lintegral_mul_const'` / `lintegral_const_mul'`, both constants `≠ ⊤`).
   - `obtain ⟨M, hM⟩ := hΔ.bounded_above_of_compact_support hΦ.laplacian.hasCompactSupport` (`‖ΔΦ x‖ ≤ M` for all
     `x`). Let `K := tsupport Φ`, which is compact (`hΦ.hasCompactSupport`) and closed. Off `K`, `ΔΦ = 0`
     (`laplacian_eq_zero_of_notMem_tsupport`). So `‖ΔΦ x‖ₑ ≤ K.indicator (fun _ ↦ ofReal M) x`.
   - Therefore `∫⁻ ‖F‖ₑ ≤ ∫⁻ K.indicator (fun x ↦ ofReal M · ofReal c · T₂μ x)`
     `= ofReal M · ofReal c · ∫⁻_K T₂μ` (`lintegral_indicator (isClosed_tsupport _).measurableSet`,
     `lintegral_const_mul'`) `< ∞` (`hT K hΦ.hasCompactSupport`, `ENNReal.mul_lt_top`).
3. `Integrable` is the conjunction `⟨AEStronglyMeasurable, HasFiniteIntegral⟩` (a `def`; use `⟨_, _⟩`).

**`isWeakLaplacian_newtonPotential`** (`3 ≤ n`, local `hT`). `Nontrivial E`; `c := newtonConst E`;
`v x := −(c (T₂μ x).toReal)`.
1. `hfin : ∀ᵐ x, T₂μ(x) < ∞`. For each `k : ℕ`, `hT (closedBall 0 k) (isCompact_closedBall 0 k) |>.ne` and
   `ae_lt_top (measurable_rieszPotential 2 μ)` (on `volume.restrict (closedBall 0 k)`) give
   `∀ᵐ x ∂volume.restrict (closedBall 0 k), T₂μ(x) < ∞`; `ae_restrict_iUnion_iff` and
   `Metric.iUnion_closedBall_nat` (with `Measure.restrict_univ`) give `hfin`. (For `T₂μ ∈ L^p` this is also
   `ae_rieszPotential_lt_top`.) `obtain ⟨x₀, hx₀⟩ := hfin.exists`.
2. `μ` is finite on compact sets: `measure_lt_top_of_rieszPotential_lt_top (α := 2) _ hx₀`. Hence
   `have : IsFiniteMeasureOnCompacts μ := ⟨…⟩`, and `SFinite μ` follows by `inferInstance` (σ-compact `E`,
   `SigmaFinite.of_isFiniteMeasureOnCompacts`). (Alternatively build `IsRadonOn univ μ` and use
   `IsRadonOn.sigmaFinite isOpen_univ`.)
3. Local integrability: `locallyIntegrableOn_univ.2` and `locallyIntegrable_iff.2`: for compact `K`,
   `IntegrableOn v K` is `⟨measurability, ∫⁻_K ‖v‖ₑ < ∞⟩`; `v` is measurable as in `memLp_newtonPotential`, and
   `‖v x‖ₑ ≤ ‖c‖ₑ T₂μ(x)` (as there) gives `∫⁻_K ‖v‖ₑ ≤ ‖c‖ₑ ∫⁻_K T₂μ < ∞` (`lintegral_mono`,
   `lintegral_const_mul'`, `hT K hK`, `ENNReal.mul_lt_top`).
4. Identity, for a test function `Φ` on `univ`:
   - `∫ v ΔΦ = ∫ x, (∫ y, fundSol (x − y) ∂μ) · ΔΦ x`
     (`integral_congr_ae`, with `hfin` and `integral_fundSol_eq_neg_rieszPotential hn`);
   - `= ∫ x, ∫ y, fundSol (x − y) · ΔΦ x ∂μ` (`integral_mul_const`, pointwise in `x`);
   - `= ∫ y, ∫ x, fundSol (x − y) · ΔΦ x ∂volume ∂μ`
     (`integral_integral_swap (integrable_fundSol_mul_laplacian hn hT hΦ)`);
   - `= ∫ y, Φ y ∂μ`: pointwise in `y`, `fundSol (x − y) = fundSol (y − x)` (`fundSol_sub_comm`) and
     `integral_fundSol_mul_laplacian (hΦ.contDiff (k := 2)) hΦ.hasCompactSupport y`.

   No integrability of `Φ` with respect to `μ` is needed: the last step is a pointwise equality of integrands.

**`subharmonic_Lp_of_rieszPotential`** (main form; proved; statement unchanged). `⟨memLp_newtonPotential
(by linarith) _ hT, isWeakLaplacian_newtonPotential hn fun _ hK ↦ setLIntegral_rieszPotential_lt_top hp hT hK⟩`;
the constant matches by `newtonConst_eq` (`rfl`).

**`exists_subharmonic_Lp_iff`** (proved).
- (⇒) `lintegral_rieszPotential_rpow_lt_top_of_subharmonic hn hp hμ hu h`.
- (⇐) `⟨_, subharmonic_Lp_of_rieszPotential hn hp hT⟩`.

**`exists_subharmonic_Lp_iff_of_eq_two`** (proved).
- (⇒) `(subharmonic_Lp_plane hn hp hμ hu h).2`.
- (⇐) `rintro rfl`. Take `u = 0`: `MemLp.zero`, and `isWeakLaplacian_zero_iff.2 ⟨locallyIntegrableOn_zero, fun Φ _ ↦ by simp⟩`.

## 7a. `p = ∞`: claim 5 for bounded solutions (rv4 F5)

The paper announces `1 ≤ p ≤ ∞` (p. 571) and its conclusion "the question is equivalent to `T₂μ ∈ L^p`" survives
at `p = ∞`, although Liouville, `u ≤ 0`, uniqueness and the representation fail there (N11-1). The `p < ∞`
assumption is used only by the argument `u * η_R → 0`; for bounded `u` the uniform bound
`|u * η_R − u| ≲ ‖u‖_∞` replaces it. (Classically: Riesz decomposition plus Liouville for harmonic functions
bounded below; for `n = 2`, bounded subharmonic functions on `ℝ²` are constant.)

**`exists_ae_lintegral_iSup_meanValueKernel_le`** (`[Nontrivial E]`, `hμ`, `hu : MemLp u ∞ volume`, `h`).
1. *Bound on `u`.* `M := (eLpNorm u ∞ volume).toReal ≥ 0`. `ae_le_eLpNormEssSup` (with `eLpNorm_exponent_top`)
   gives `∀ᵐ x, ‖u x‖ₑ ≤ eLpNorm u ∞ volume`, and `hu.eLpNorm_ne_top` with the
   rewriting (`Real.eNorm_eq_ofReal_abs`, `ENNReal.ofReal_le_iff_le_toReal`) gives `hM : ∀ᵐ x, |u x| ≤ M`.
2. *Uniform bound on the mollifications.* Let `M₁ := (mollifierMass E)⁻¹ · volume.real (ball 0 1) · M`. For every
   `x` and `R > 0`, `|mollify R u x| ≤ M₁`:
   - `‖mollify R u x‖ₑ ≤ ofReal(c_E R^{−n}) ∫⁻_{B(x,R)} ‖u‖ₑ` (`enorm_mollify_le hR`, M01);
   - `∫⁻_{B(x,R)} ‖u‖ₑ ≤ ofReal M · volume (B(x,R))` (`lintegral_mono_ae (ae_restrict_of_ae …)` from `hM`,
     `setLIntegral_const`);
   - `volume (B(x,R)) = ofReal(Rⁿ) · volume (ball 0 1)` (`Measure.addHaar_ball_of_pos`), and
     `volume (ball 0 1) = ofReal (volume.real (ball 0 1))` (`ofReal_measureReal`, finite);
   - so `‖mollify R u x‖ₑ ≤ ofReal(c_E R^{−n} M Rⁿ V₁) = ofReal M₁` (`ENNReal.ofReal_mul`, `R^{−n} Rⁿ = 1`), i.e.
     `|mollify R u x| ≤ M₁` (`Real.eNorm_eq_ofReal_abs`, `ENNReal.ofReal_le_ofReal_iff`, `M₁ ≥ 0`).
3. `C := M₁ + M`. Filter upwards in `h.ae_mollify_sub_eq_lintegral (fun K hK _ ↦ hμ K hK)` and `hM`. For each `k`,
   with `R = k + 1` (`Nat.cast_add_one_pos`, `subset_univ`): `a k := ∫⁻ y, meanValueKernel (k + 1) (x − y) ∂μ =
   ofReal (mollify (k+1) u x − u x) ≤ ofReal C` (`ENNReal.ofReal_le_ofReal`; `mollify … ≤ M₁` by `le_abs_self`,
   `−u x ≤ M` by `neg_abs_le` and `hM`; `linarith`).
4. Monotone convergence as in §3, step 5 (`lintegral_iSup`; measurable and monotone in `k` by
   `measurable_meanValueKernel`, `meanValueKernel_mono`): `∫⁻ ⨆_k … = ⨆_k a k ≤ ofReal C` (`iSup_le`).

**`memLp_top_newtonPotential`** (any `c`, `hC : ∀ᵐ x, T₂μ(x) ≤ ofReal C`). `v x := −(c (T₂μ x).toReal)`.
- `AEStronglyMeasurable` as in `memLp_newtonPotential`.
- A.e. bound: `(T₂μ x).toReal ≤ max C 0` (`ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)` after
  `ofReal C ≤ ofReal (max C 0)`), so `‖v x‖ = |c| (T₂μ x).toReal ≤ |c| · max C 0` (`norm_neg`, `norm_mul`,
  `Real.norm_eq_abs`, `ENNReal.toReal_nonneg`).
- `memLp_top_of_bound hmeas (|c| * max C 0) hbound`.

**`exists_subharmonic_Linfty_iff`** (`3 ≤ n`, `hμ`; the review's statement verbatim).
- (⇒) `Nontrivial E` from `hn`. From `⟨u, hu, h⟩`, `exists_ae_lintegral_iSup_meanValueKernel_le hμ hu h` gives `C`
  with `∀ᵐ x, ∫⁻ ⨆_k … ≤ ofReal C`; rewrite the left side with `lintegral_iSup_meanValueKernel_of_three_le hn μ x`:
  `ofReal(c_n) · T₂μ(x) ≤ ofReal C`. With `c_n = newtonConst E > 0` (`newtonConst_pos hn`):
  `T₂μ(x) ≤ ofReal C / ofReal c_n = ofReal (C / c_n)` (`ENNReal.le_div_iff_mul_le` with `ofReal c_n ≠ 0`
  (`ENNReal.ofReal_pos.2`), `≠ ∞`; `mul_comm`; `ENNReal.ofReal_div_of_pos (newtonConst_pos hn)`). Take
  `C' := C / newtonConst E`.
- (⇐) From `⟨C, hC⟩`, take `u := fun x ↦ −(newtonConst E * (T₂μ x).toReal)`:
  `memLp_top_newtonPotential _ hC`, and `isWeakLaplacian_newtonPotential hn hT'` with the local bound
  `hT' K hK : ∫⁻_K T₂μ ≤ ∫⁻_K ofReal C = ofReal C · volume K < ∞` (`lintegral_mono_ae (ae_restrict_of_ae hC)`,
  `setLIntegral_const`, `ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top`). This direction does not use
  `hμ` (local finiteness follows from `T₂μ(x₀) < ∞`, as in §7).

**`exists_subharmonic_Linfty_iff_of_eq_two`** (`n = 2`, `hμ`; proved in the scaffold).
- (⇒) From `⟨u, hu, h⟩`, `exists_ae_lintegral_iSup_meanValueKernel_le` gives `C`; with
  `lintegral_iSup_meanValueKernel_of_eq_two` the a.e. bound reads `∞ · μ univ ≤ ofReal C`. Take one point
  (`Filter.Eventually.exists`); if `μ univ ≠ 0` the left side is `∞` (`ENNReal.top_mul`), contradicting
  `ofReal C ≠ ∞` (`top_le_iff`). So `μ univ = 0`, i.e. `μ = 0` (`Measure.measure_univ_eq_zero`).
- (⇐) `μ = 0`: `u = 0`, `MemLp.zero`, `isWeakLaplacian_zero_iff`.

`hμ` is necessary in both `⇒` directions (`u = 0`, `μ = ∞ • δ₀`, N11-3).

## 8. `Section2Maximal.lean`

**`exists_subharmonic_Lp_iff_fracMaximal`** (`3 ≤ n`, `1 < p`). Proved in the scaffold:
`(exists_subharmonic_Lp_iff hn hp.le hμ).trans (theorem2_1 two_pos _ hp μ)` with `(2 : ℝ) < n` by `exact_mod_cast`.
This is the bridge "the question … is equivalent to the description of the positive measures `μ` for which the Riesz
potential of order 2 is in `L^p(ℝⁿ)`", followed by Theorem 2.1 with `α = 2`.

---

## 9. Lean statements (verbatim from the scaffold)

<!-- LEAN-STATEMENTS:BEGIN (generated from the scaffold; do not edit by hand) -->

### `BrunaOrtegaCerda/Section2.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.MeanValue
public import BrunaOrtegaCerda.Basic

/-!
# Subharmonic functions in `L^p(ℝⁿ)`: the claims of §2 before Theorem 2.1 (M11)

See `blueprint/M11_Section2.md`.  Paper: pp. 572–573 (TeX l. 91–137).

Throughout, `1 ≤ p < ∞` (`p : ℝ`, `MemLp u (ENNReal.ofReal p) volume`), `Δu = μ` weakly on `E`
(`IsWeakLaplacian univ u μ`) and `μ` is finite on compact sets.  Liouville, `u ≤ 0`, uniqueness
and the representation are false for `p = ∞` (constants, NOTEBOOK N11-1); claim 5 survives at
`p = ∞` (item 6).

1. A (weakly) harmonic function in `L^p(E)` vanishes (`harmonic_Lp_eq_zero`,
   `weakHarmonic_Lp_ae_eq_zero`, from M02's Liouville); hence `u` is determined by `μ`
   (`subharmonic_Lp_unique`).
2. `u ≤ 0` a.e. (`subharmonic_Lp_nonpos`).
3. `n = 2`: `u = 0` a.e. and `μ = 0` (`subharmonic_Lp_plane`).
4. `n ≥ 3`: `u` is the Newtonian potential, `−u = c_n T₂μ` a.e. with `c_n = 1/((n − 2)σ_n)`, so
   `T₂μ ∈ L^p`, and `p > n/(n − 2)` unless `μ = 0` (`subharmonic_Lp_newtonian`); conversely
   `−c_n T₂μ` solves `Δu = μ` whenever `T₂μ ∈ L^p` (`subharmonic_Lp_of_rieszPotential`).
5. Hence, for `n ≥ 3`, a subharmonic `u ∈ L^p(E)` with `Δu = μ` exists iff `T₂μ ∈ L^p(E)`
   (`exists_subharmonic_Lp_iff`); for `n = 2` iff `μ = 0`.
6. `p = ∞` (p. 571 announces `1 ≤ p ≤ ∞`): a bounded `u` with `Δu = μ` exists iff `T₂μ` is
   bounded (`n ≥ 3`, `exists_subharmonic_Linfty_iff`), resp. iff `μ = 0` (`n = 2`,
   `exists_subharmonic_Linfty_iff_of_eq_two`): the bound `|u * η_R − u| ≲ ‖u‖_∞` replaces the
   limit `u * η_R → 0`.

**Route** (README §2.7, NOTEBOOK N11-2).  Instead of the Green decomposition in `B(0, R)` and the
least harmonic majorants `h_R`, we use M02's a.e. identity
`u * η_R(x) − u(x) = ∫ ψ_{0,R}(x − y) dμ(y)` (`IsWeakLaplacian.ae_mollify_sub_eq_lintegral`):
`u * η_R(x) → 0` as `R → ∞` (`p < ∞`), while `ψ_{0,R} = Γ_R − Γ` increases to `c_n |·|^{2−n}`
(`n ≥ 3`) or to `∞` (`n = 2`).  Monotone convergence gives `ofReal(−u(x)) = c_n T₂μ(x)`, resp.
`= ∞ · μ(E)`.  The converse uses Fubini and the representation formula `Φ = Γ * ΔΦ` (M01).
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## The Newtonian constant and the kernel `Γ` in terms of `edist` -/

variable (E) in
/-- `c_n = 1/((n − 2)σ_n)`: for `n ≥ 3`, `−Γ(z) = c_n |z|^{2−n}` (`neg_fundSol_eq`), so the
Newtonian potential `∫ Γ(x − y) dμ(y)` of `μ` is `−c_n T₂μ(x)`.  (The paper's `c_n` of p. 572 is
`−c_n`, NOTEBOOK N11-4.) -/
def newtonConst : ℝ :=
  (((finrank ℝ E : ℝ) - 2) * sphereArea E)⁻¹

/-- `newtonConst` in the Mathlib terms of the main statements (`σ_n = n · vol(B(0,1))`). -/
theorem newtonConst_eq :
    newtonConst E = (((finrank ℝ E : ℝ) - 2) * (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹ :=
  rfl

theorem newtonConst_pos (hn : 3 ≤ finrank ℝ E) : 0 < newtonConst E :=
  sorry

/-- `−Γ(z) = c_n ‖z‖^{2−n}` for `n ≠ 2` (at `z = 0` both sides are `0`). -/
theorem neg_fundSol_eq (hn : finrank ℝ E ≠ 2) (z : E) :
    -fundSol z = newtonConst E * ‖z‖ ^ (2 - (finrank ℝ E : ℝ)) :=
  sorry

/-- `Γ(x − y) = −c_n |x − y|^{2−n}` with the `ℝ≥0∞` power of `edist` (`n ≠ 2`; at `y = x` both
sides are `0`: `0 ^ (2 − n) = ∞` has `toReal = 0`). -/
theorem fundSol_sub_eq_neg_toReal (hn : finrank ℝ E ≠ 2) (x y : E) :
    fundSol (x - y) = -(newtonConst E * (edist x y ^ (2 - (finrank ℝ E : ℝ))).toReal) :=
  sorry

theorem enorm_fundSol_sub_le (hn : 3 ≤ finrank ℝ E) (x y : E) :
    ‖fundSol (x - y)‖ₑ ≤ ENNReal.ofReal (newtonConst E) * edist x y ^ (2 - (finrank ℝ E : ℝ)) :=
  sorry

/-! ## Claims 1 and 2: harmonic functions vanish, subharmonic functions are nonpositive -/

/-- **§2, claim 1** (p. 572): a harmonic function in `L^p(E)`, `1 ≤ p < ∞`, vanishes. -/
theorem harmonic_Lp_eq_zero [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {h : E → ℝ}
    (hh : HarmonicOnNhd h univ) (hL : MemLp h (ENNReal.ofReal p) volume) : h = 0 :=
  eq_zero_of_harmonicOnNhd_of_memLp (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top hh hL

/-- **§2, claim 1**, weak form: a weakly harmonic `u ∈ L^p(E)`, `1 ≤ p < ∞`, vanishes a.e. -/
theorem weakHarmonic_Lp_ae_eq_zero [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    (h : IsWeakLaplacian univ u 0) (hu : MemLp u (ENNReal.ofReal p) volume) : u =ᵐ[volume] 0 :=
  h.ae_eq_zero_of_memLp (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top hu

/-- p. 572: "any subharmonic function `u` in `L^p(ℝⁿ)` is completely determined by its
Laplacian" (no finiteness of `μ` is needed). -/
theorem subharmonic_Lp_unique [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {u v : E → ℝ}
    {μ : Measure E} (hu : MemLp u (ENNReal.ofReal p) volume)
    (hv : MemLp v (ENNReal.ofReal p) volume) (huμ : IsWeakLaplacian univ u μ)
    (hvμ : IsWeakLaplacian univ v μ) : u =ᵐ[volume] v := by
  filter_upwards [weakHarmonic_Lp_ae_eq_zero hp (huμ.sub hvμ) (hu.sub hv)] with x hx
  exact sub_eq_zero.1 hx

/-- **§2, claim 2** (p. 572): a subharmonic `u ∈ L^p(E)`, `1 ≤ p < ∞`, is `≤ 0` a.e.
(`u ≤ u * η_R → 0`; no finiteness of `μ` is needed). -/
theorem subharmonic_Lp_nonpos [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} {μ : Measure E}
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    u ≤ᵐ[volume] 0 :=
  sorry

/-! ## The limit `R → ∞` of the mean-value identity -/

/-- **The limit identity** (any `n ≥ 1`): for a.e. `x`, `u(x) ≤ 0` and
`−u(x) = ∫ sup_k ψ_{0,k+1}(x − y) dμ(y)` (M02's identity with `R = k + 1 → ∞`, monotone
convergence, `u * η_R(x) → 0`). -/
theorem ae_ofReal_neg_eq_lintegral_iSup [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    ∀ᵐ x, u x ≤ 0 ∧
      ENNReal.ofReal (-u x) = ∫⁻ y, ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) (x - y) ∂μ :=
  sorry

/-- `n ≥ 3`: `sup_k ψ_{0,k+1}(z) = −Γ(z) = c_n |z|^{2−n}`, for every `z` (both sides are `∞` at
`z = 0`). -/
theorem iSup_meanValueKernel_of_three_le (hn : 3 ≤ finrank ℝ E) (z : E) :
    ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) z =
      ENNReal.ofReal (newtonConst E) * ‖z‖ₑ ^ (2 - (finrank ℝ E : ℝ)) :=
  sorry

/-- `n = 2`: `sup_k ψ_{0,k+1}(z) = ∞` for every `z`. -/
theorem iSup_meanValueKernel_of_eq_two (hn : finrank ℝ E = 2) (z : E) :
    ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) z = ∞ :=
  sorry

theorem lintegral_iSup_meanValueKernel_of_three_le (hn : 3 ≤ finrank ℝ E) (μ : Measure E)
    (x : E) :
    ∫⁻ y, ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) (x - y) ∂μ =
      ENNReal.ofReal (newtonConst E) * rieszPotential 2 μ x := by
  simp_rw [iSup_meanValueKernel_of_three_le hn, ← eDist_eq_eNorm_sub]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

theorem lintegral_iSup_meanValueKernel_of_eq_two (hn : finrank ℝ E = 2) (μ : Measure E)
    (x : E) :
    ∫⁻ y, ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) (x - y) ∂μ = ∞ * μ univ := by
  simp_rw [iSup_meanValueKernel_of_eq_two hn]
  exact lintegral_const ∞

/-! ## Claim 3: the plane -/

/-- **§2, claim 3** (p. 573): there are no nonzero subharmonic functions in `L^p(ℝ²)`,
`1 ≤ p < ∞`: if `Δu = μ` weakly on `E`, `dim E = 2`, `μ` finite on compact sets and
`u ∈ L^p(E)`, then `u = 0` a.e. and `μ = 0`. -/
theorem subharmonic_Lp_plane (hn : finrank ℝ E = 2) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    u =ᵐ[volume] 0 ∧ μ = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have H := ae_ofReal_neg_eq_lintegral_iSup hp hμ hu h
  simp_rw [lintegral_iSup_meanValueKernel_of_eq_two hn μ] at H
  have hμ0 : μ univ = 0 := by
    obtain ⟨x, -, hx⟩ := H.exists
    by_contra hne
    rw [ENNReal.top_mul hne] at hx
    exact ENNReal.ofReal_ne_top hx
  refine ⟨?_, Measure.measure_univ_eq_zero.1 hμ0⟩
  filter_upwards [H] with x ⟨hle, hx⟩
  rw [hμ0, mul_zero, ENNReal.ofReal_eq_zero] at hx
  exact le_antisymm hle (neg_nonpos.1 hx)

/-! ## Claim 4: `n ≥ 3`, Newtonian potentials -/

/-- **Newtonian representation** (p. 573), `ℝ≥0∞` form: for a.e. `x`, `u(x) ≤ 0` and
`−u(x) = c_n ∫ |x − y|^{2−n} dμ(y)`. -/
theorem ae_ofReal_neg_eq_rieszPotential (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p)
    {u : E → ℝ} {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    ∀ᵐ x, u x ≤ 0 ∧
      ENNReal.ofReal (-u x) = ENNReal.ofReal (newtonConst E) * rieszPotential 2 μ x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact (ae_ofReal_neg_eq_lintegral_iSup hp hμ hu h).mono fun x hx ↦
    ⟨hx.1, hx.2.trans (lintegral_iSup_meanValueKernel_of_three_le hn μ x)⟩

/-- `T₂μ ∈ L^p(E)` when `Δu = μ` for some `u ∈ L^p(E)`, `n ≥ 3`. -/
theorem lintegral_rieszPotential_rpow_lt_top_of_subharmonic (hn : 3 ≤ finrank ℝ E) {p : ℝ}
    (hp : 1 ≤ p) {u : E → ℝ} {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    ∫⁻ x, rieszPotential 2 μ x ^ p < ∞ :=
  sorry

/-- `T_α μ(x) < ∞` a.e. when `T_α μ ∈ L^p`, `p > 0`. -/
theorem ae_rieszPotential_lt_top {α p : ℝ} (hp : 0 < p) {μ : Measure E}
    (hT : ∫⁻ x, rieszPotential α μ x ^ p < ∞) : ∀ᵐ x, rieszPotential α μ x < ∞ :=
  sorry

omit [FiniteDimensional ℝ E] in
/-- `T_α μ(x) < ∞` forces `μ{x} = 0` when `α < n`. -/
theorem measure_singleton_eq_zero_of_rieszPotential_lt_top {α : ℝ} (hα : α < finrank ℝ E)
    {μ : Measure E} {x : E} (hx : rieszPotential α μ x < ∞) : μ {x} = 0 :=
  sorry

/-- The Newtonian potential as a Bochner integral: `∫ Γ(x − y) dμ(y) = −c_n T₂μ(x)` when
`T₂μ(x) < ∞`, `n ≥ 3`. -/
theorem integral_fundSol_eq_neg_rieszPotential (hn : 3 ≤ finrank ℝ E) {μ : Measure E} {x : E}
    (hx : rieszPotential 2 μ x < ∞) :
    ∫ y, fundSol (x - y) ∂μ = -(newtonConst E * (rieszPotential 2 μ x).toReal) :=
  sorry

/-- **§2, claim 4** (p. 573), with M01's normalisation: `u = Γ * μ` a.e., i.e.
`u(x) = ∫ Γ(x − y) dμ(y) = −c_n ∫ |x − y|^{2−n} dμ(y)` for a.e. `x`. -/
theorem subharmonic_Lp_ae_eq_integral_fundSol (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p)
    {u : E → ℝ} {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    u =ᵐ[volume] fun x ↦ ∫ y, fundSol (x - y) ∂μ :=
  sorry

/-! ### `p > n/(n − 2)` unless `μ = 0` -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem exists_measure_ball_pos {μ : Measure E} (hμ0 : μ ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ 0 < μ (ball (0 : E) ρ) :=
  sorry

omit [FiniteDimensional ℝ E] in
/-- Far from `B(a, ρ)`: `μ(B(a, ρ)) (2|x − a|)^{α−n} ≤ T_α μ(x)` when `ρ ≤ |x − a|`, `α ≤ n`. -/
theorem measure_ball_mul_le_rieszPotential {α : ℝ} (hα : α ≤ finrank ℝ E) (μ : Measure E)
    (a : E) {ρ : ℝ} {x : E} (hx : ρ ≤ dist a x) :
    μ (ball a ρ) * (2 * edist a x) ^ (α - finrank ℝ E) ≤ rieszPotential α μ x :=
  sorry

/-- `∫_{|x − y| ≥ ρ} |x − y|^{−s} dy = ∞` for `s ≤ n`, `ρ > 0`. -/
theorem lintegral_compl_ball_edist_rpow_eq_top [Nontrivial E] (x : E) {ρ s : ℝ} (hρ : 0 < ρ)
    (hs : s ≤ finrank ℝ E) : ∫⁻ y in (ball x ρ)ᶜ, edist x y ^ (-s) = ∞ :=
  sorry

/-- p. 573: "unless `μ` is identically zero, `|u(x)|` dominates `|x|^{2−n}` for large `|x|`". -/
theorem subharmonic_Lp_dominates (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) (hμ0 : μ ≠ 0) :
    ∃ C ρ : ℝ, 0 < C ∧ ∀ᵐ x, ρ ≤ ‖x‖ → C * ‖x‖ ^ (2 - (finrank ℝ E : ℝ)) ≤ |u x| :=
  sorry

/-- If `T₂μ ∈ L^p(E)`, `n ≥ 3`, `p > 0` and `μ ≠ 0`, then `p > n/(n − 2)`. -/
theorem div_lt_of_lintegral_rieszPotential_rpow_lt_top (hn : 3 ≤ finrank ℝ E) {p : ℝ}
    (hp : 0 < p) {μ : Measure E} (hμ0 : μ ≠ 0) (hT : ∫⁻ x, rieszPotential 2 μ x ^ p < ∞) :
    (finrank ℝ E : ℝ) / (finrank ℝ E - 2) < p :=
  sorry

/-- **§2, claim 4b** (p. 573): if `n ≥ 3` and there is a subharmonic `u ∈ L^p(E)` with
`Δu = μ ≠ 0`, then `p > n/(n − 2)`. -/
theorem subharmonic_Lp_exponent (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) (hμ0 : μ ≠ 0) :
    (finrank ℝ E : ℝ) / (finrank ℝ E - 2) < p :=
  div_lt_of_lintegral_rieszPotential_rpow_lt_top hn (by linarith) hμ0
    (lintegral_rieszPotential_rpow_lt_top_of_subharmonic hn hp hμ hu h)

/-- **§2, claim 4** (p. 573): for `n ≥ 3` and `1 ≤ p < ∞`, a subharmonic `u ∈ L^p(E)` with
`Δu = μ` (`μ` finite on compact sets) is the Newtonian potential of `μ`:
`u ≤ 0` and `−u(x) = c_n ∫ |x − y|^{2−n} dμ(y)` for a.e. `x`, `c_n = 1/((n − 2)σ_n)`,
`σ_n = n · vol(B(0,1))`; the Riesz potential `T₂μ` is in `L^p(E)`; and `p > n/(n − 2)` unless
`μ = 0`. -/
theorem subharmonic_Lp_newtonian (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    (∀ᵐ x, u x ≤ 0 ∧ ENNReal.ofReal (-u x) =
        ENNReal.ofReal
            ((((finrank ℝ E : ℝ) - 2) * (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹) *
          rieszPotential 2 μ x) ∧
      ∫⁻ x, rieszPotential 2 μ x ^ p < ∞ ∧
      (μ ≠ 0 → (finrank ℝ E : ℝ) / (finrank ℝ E - 2) < p) :=
  ⟨ae_ofReal_neg_eq_rieszPotential hn hp hμ hu h,
    lintegral_rieszPotential_rpow_lt_top_of_subharmonic hn hp hμ hu h,
    fun hμ0 ↦ subharmonic_Lp_exponent hn hp hμ hu h hμ0⟩

/-! ## The converse: Newtonian potentials in `L^p` solve `Δu = μ` -/

omit [FiniteDimensional ℝ E] in
/-- `T_α μ(x₀) < ∞` at one point forces `μ` to be finite on compact sets (`α ≤ n`). -/
theorem measure_lt_top_of_rieszPotential_lt_top {α : ℝ} (hα : α ≤ finrank ℝ E) {μ : Measure E}
    {x₀ : E} (hx₀ : rieszPotential α μ x₀ < ∞) {K : Set E} (hK : IsCompact K) : μ K < ∞ :=
  sorry

/-- `T_α μ ∈ L^p`, `p ≥ 1`, is integrable on compact sets. -/
theorem setLIntegral_rieszPotential_lt_top {α p : ℝ} (hp : 1 ≤ p) {μ : Measure E}
    (hT : ∫⁻ x, rieszPotential α μ x ^ p < ∞) {K : Set E} (hK : IsCompact K) :
    ∫⁻ x in K, rieszPotential α μ x < ∞ :=
  sorry

/-- `c · T₂μ ∈ L^p` when `T₂μ ∈ L^p` (`toReal` is harmless: `T₂μ < ∞` a.e.). -/
theorem memLp_newtonPotential {p : ℝ} (hp : 0 < p) {μ : Measure E} (c : ℝ)
    (hT : ∫⁻ x, rieszPotential 2 μ x ^ p < ∞) :
    MemLp (fun x ↦ -(c * (rieszPotential 2 μ x).toReal)) (ENNReal.ofReal p) volume :=
  sorry

/-- Fubini's hypothesis for `∫∫ Γ(x − y) ΔΦ(x) dx dμ(y)`, when `T₂μ` is integrable on compact
sets (e.g. `T₂μ ∈ L^p`, `p ≥ 1`, by `setLIntegral_rieszPotential_lt_top`, or `T₂μ` bounded). -/
theorem integrable_fundSol_mul_laplacian (hn : 3 ≤ finrank ℝ E) {μ : Measure E} [SFinite μ]
    (hT : ∀ K : Set E, IsCompact K → ∫⁻ x in K, rieszPotential 2 μ x < ∞) {Φ : E → ℝ}
    (hΦ : IsTestFunction univ Φ) :
    Integrable (Function.uncurry fun x y ↦ fundSol (x - y) * Δ Φ x) (volume.prod μ) :=
  sorry

/-- The Newtonian potential `−c_n T₂μ` solves `Δu = μ` weakly on `E` when `T₂μ` is integrable
on compact sets (e.g. `T₂μ ∈ L^p`, `p ≥ 1`, or `T₂μ` bounded), `n ≥ 3` (Fubini and `Φ = Γ * ΔΦ`;
no finiteness hypothesis on `μ` is needed). -/
theorem isWeakLaplacian_newtonPotential (hn : 3 ≤ finrank ℝ E) {μ : Measure E}
    (hT : ∀ K : Set E, IsCompact K → ∫⁻ x in K, rieszPotential 2 μ x < ∞) :
    IsWeakLaplacian univ (fun x ↦ -(newtonConst E * (rieszPotential 2 μ x).toReal)) μ :=
  sorry

/-- **§2, converse of claim 4** (p. 573, "exactly those Newtonian potentials belonging to
`L^p`"): for `n ≥ 3`, `1 ≤ p < ∞`, if `T₂μ ∈ L^p(E)` then `u = −c_n T₂μ` is in `L^p(E)` and
solves `Δu = μ` weakly on `E`. -/
theorem subharmonic_Lp_of_rieszPotential (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure E} (hT : ∫⁻ x, rieszPotential 2 μ x ^ p < ∞) :
    MemLp (fun x ↦ -((((finrank ℝ E : ℝ) - 2) * (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹ *
        (rieszPotential 2 μ x).toReal)) (ENNReal.ofReal p) volume ∧
      IsWeakLaplacian univ (fun x ↦ -((((finrank ℝ E : ℝ) - 2) *
        (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹ * (rieszPotential 2 μ x).toReal)) μ :=
  ⟨memLp_newtonPotential (by linarith) _ hT,
    isWeakLaplacian_newtonPotential hn fun _ hK ↦ setLIntegral_rieszPotential_lt_top hp hT hK⟩

/-! ## Claim 5: existence of subharmonic `L^p` solutions -/

/-- **§2, claim 5** (p. 573): for `n ≥ 3` and `1 ≤ p < ∞`, there is a subharmonic `u ∈ L^p(E)`
with `Δu = μ` iff the Riesz potential of order `2` of `μ` is in `L^p(E)`. -/
theorem exists_subharmonic_Lp_iff (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) volume ∧ IsWeakLaplacian univ u μ) ↔
      ∫⁻ x, rieszPotential 2 μ x ^ p < ∞ :=
  ⟨fun ⟨_, hu, h⟩ ↦ lintegral_rieszPotential_rpow_lt_top_of_subharmonic hn hp hμ hu h,
    fun hT ↦ ⟨_, subharmonic_Lp_of_rieszPotential hn hp hT⟩⟩

/-- **§2, claim 5 for `n = 2`** (p. 573, "the question only makes sense for `n > 2`"): a
subharmonic `u ∈ L^p(E)` with `Δu = μ` exists iff `μ = 0`. -/
theorem exists_subharmonic_Lp_iff_of_eq_two (hn : finrank ℝ E = 2) {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) volume ∧ IsWeakLaplacian univ u μ) ↔ μ = 0 := by
  refine ⟨fun ⟨_, hu, h⟩ ↦ (subharmonic_Lp_plane hn hp hμ hu h).2, ?_⟩
  rintro rfl
  exact ⟨0, MemLp.zero, isWeakLaplacian_zero_iff.2 ⟨locallyIntegrableOn_zero, fun Φ _ ↦ by simp⟩⟩

/-! ## `p = ∞`: claim 5 for bounded solutions -/

/-- **`L^∞` form of the limit identity** (any `n ≥ 1`): if `u ∈ L^∞(E)` and `Δu = μ` weakly on `E`
(`μ` finite on compact sets), there is `C` with `∫ sup_k ψ_{0,k+1}(x − y) dμ(y) ≤ C` for a.e. `x`
(M02's identity, `|u * η_R(x)| ≤ c_E |B₁| ‖u‖_∞` uniformly in `R`, monotone convergence). -/
theorem exists_ae_lintegral_iSup_meanValueKernel_le [Nontrivial E] {u : E → ℝ} {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) (hu : MemLp u ∞ volume)
    (h : IsWeakLaplacian univ u μ) :
    ∃ C : ℝ, ∀ᵐ x, ∫⁻ y, ⨆ k : ℕ, meanValueKernel ((k : ℝ) + 1) (x - y) ∂μ ≤ ENNReal.ofReal C :=
  sorry

/-- `c · T₂μ ∈ L^∞` when `T₂μ` is bounded a.e. -/
theorem memLp_top_newtonPotential {μ : Measure E} (c : ℝ) {C : ℝ}
    (hC : ∀ᵐ x, rieszPotential 2 μ x ≤ ENNReal.ofReal C) :
    MemLp (fun x ↦ -(c * (rieszPotential 2 μ x).toReal)) ∞ volume :=
  sorry

/-- **§2, claim 5 for `p = ∞`, `n ≥ 3`** (p. 571 announces `1 ≤ p ≤ ∞`; NOTEBOOK N11-1): there is
a bounded `u` with `Δu = μ` weakly on `E` iff the Riesz potential `T₂μ` is bounded a.e. -/
theorem exists_subharmonic_Linfty_iff (hn : 3 ≤ finrank ℝ E) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u ∞ volume ∧ IsWeakLaplacian univ u μ) ↔
      ∃ C : ℝ, ∀ᵐ x, rieszPotential 2 μ x ≤ ENNReal.ofReal C :=
  sorry

/-- **§2, claim 5 for `p = ∞`, `n = 2`**: there is a bounded `u` with `Δu = μ` weakly on `E` iff
`μ = 0`. -/
theorem exists_subharmonic_Linfty_iff_of_eq_two (hn : finrank ℝ E = 2) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u ∞ volume ∧ IsWeakLaplacian univ u μ) ↔ μ = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine ⟨fun ⟨_, hu, h⟩ ↦ ?_, ?_⟩
  · obtain ⟨C, hC⟩ := exists_ae_lintegral_iSup_meanValueKernel_le hμ hu h
    simp_rw [lintegral_iSup_meanValueKernel_of_eq_two hn μ] at hC
    obtain ⟨_, hx⟩ := hC.exists
    refine Measure.measure_univ_eq_zero.1 (by_contra fun hne ↦ ?_)
    rw [ENNReal.top_mul hne, top_le_iff] at hx
    exact ENNReal.ofReal_ne_top hx
  · rintro rfl
    exact ⟨0, MemLp.zero, isWeakLaplacian_zero_iff.2 ⟨locallyIntegrableOn_zero, fun Φ _ ↦ by simp⟩⟩

end BrOC
```

### `BrunaOrtegaCerda/Section2Maximal.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Section2
import BrunaOrtegaCerda.Theorem21

/-!
# §2: subharmonic `L^p` solutions and the fractional maximal function (M11)

See `blueprint/M11_Section2.md` §8.  Paper: p. 573.

The paper reduces the existence of a subharmonic `u ∈ L^p(ℝⁿ)` with `Δu = μ` to "the description of
the positive measures `μ` for which the Riesz potential of order 2 is in `L^p(ℝⁿ)`"
(`exists_subharmonic_Lp_iff`), which Theorem 2.1 (`theorem2_1`, M04) characterizes by
`μ*_2 ∈ L^p` for `1 < p < ∞`.  This file combines the two.

It is a plain file (not a `module`) because `Theorem21.lean` is one (README §2.9).
-/

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- §2 and Theorem 2.1 with `α = 2`: for `n ≥ 3` and `1 < p < ∞`, there is a subharmonic
`u ∈ L^p(E)` with `Δu = μ` iff the fractional maximal function `μ*_2` is in `L^p(E)`. -/
theorem exists_subharmonic_Lp_iff_fracMaximal (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 < p)
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) volume ∧ IsWeakLaplacian univ u μ) ↔
      ∫⁻ x, fracMaximal 2 μ x ^ p < ∞ :=
  (exists_subharmonic_Lp_iff hn hp.le hμ).trans
    (theorem2_1 two_pos (by exact_mod_cast (show 2 < finrank ℝ E by omega)) hp μ)

end BrOC
```

<!-- LEAN-STATEMENTS:END -->

---

## 10. NOTEBOOK candidates

All items were checked against the render of PDF pp. 3–4 (journal pp. 572–573) and the TeX lines given.

**N11-1 (G; p. 572, l. 97–103, and p. 573, l. 122–137). The Liouville-type claims of §2 tacitly need `p < ∞`.**
This extends and corrects M02's N2-3. §1 announces `1 ≤ p ≤ ∞` (p. 571, l. 26, checked on the render). At `p = ∞`
the following claims fail, and the counterexamples are the **constants**:
- "if `h` is harmonic in `L^p(ℝⁿ)` … `h ≡ 0`": `h ≡ 1`;
- "any such `u` is non-positive": `u ≡ 1` (subharmonic, `Δu = 0`);
- "completely determined by its Laplacian" and "they are exactly those Newtonian potentials": `u ≡ −1` has
  `Δu = 0`, but `Γ * 0 = 0 ≠ −1`;
- "no non-zero subharmonic functions in `L^p(ℝ²)`": `u ≡ −1`.

*Correction to N2-3.* M02 gives `u = max(Γ, −1)` (`n ≥ 3`) as the `p = ∞` counterexample. It is not one:
`max(Γ, −1) = Γ * σ`, where `σ` is the normalized surface measure of the sphere `|y| = r₀`, `Γ(r₀) = −1` (Newton's
theorem: the potential of `σ` is `Γ` outside the sphere and `Γ(r₀)` inside). It is a Newtonian potential in every
`L^p`, `p > n/(n−2)`, consistent with all the claims.

**What survives at `p = ∞`** (rv4 F5; the earlier wording "every claim of §2 fails" was too strong). Claim 5 —
the paper's conclusion "the question is equivalent to `T₂μ ∈ L^p`", which §1 announces for `1 ≤ p ≤ ∞` in the words
"having a Newtonian potential in `L^p(ℝⁿ)`" — holds at `p = ∞`: a bounded `u` with `Δu = μ` exists iff `T₂μ` is
bounded (`n ≥ 3`), iff `μ = 0` (`n = 2`). So do the exponent claim `p > n/(n − 2)` (trivially) and the converse
(`T₂μ ∈ L^∞ ⇒ −c_n T₂μ` solves `Δu = μ`, by the same Fubini argument since `L^∞ ⊂ L¹_loc`). The `p < ∞` assumption
is needed by the paper's *argument* (`h_R → 0`), not by these conclusions: for bounded `u`, M02's identity with
`|u * η_R − u| ≲ ‖u‖_∞` gives `c_n T₂μ ≤ C` a.e., resp. `∞ · μ(E) ≤ C`.

The formalization uses `p : ℝ` with `MemLp u (ENNReal.ofReal p)` for claims 1–5, which excludes `p = ∞` by
construction, and states claim 5 at `p = ∞` separately (`exists_subharmonic_Linfty_iff`,
`exists_subharmonic_Linfty_iff_of_eq_two`, §7a). Classification: G (implicit hypothesis) for the Liouville-type
claims.

**N11-2 (D, route; p. 572, l. 102–114; p. 573, l. 115–126).** The Green decomposition
`u = h_R + ∫_{|y|≤R} G_R(·, y) dμ(y)` with least harmonic majorants is replaced by M02's a.e. identity
`u * η_R(x) − u(x) = ∫ ψ_{0,R}(x − y) dμ(y)` (`ψ_{0,R} = Γ_R − Γ`, smooth radial regularisations; README §2.7). The
correspondence is `h_R ↔ u * η_R` and `−G_R(x, ·) ↔ ψ_{0,R}(x − ·)`.
- `h → 0` ("the least harmonic majorant … is in `L^p`, hence identically zero") is replaced by
  `u * η_R(x) → 0`, from Hölder's inequality: `|u * η_R(x)| ≤ ‖η_R‖_{p'} ‖u‖_p = O(R^{−n/p})`.
- The limit `G_R → c_n |x−y|^{2−n}` is replaced by `ψ_{0,R} ↑ −Γ = c_n|·|^{2−n}` (`n ≥ 3`) and `↑ ∞` (`n = 2`)
  (M02).
- The identity holds for a.e. `x` (Lebesgue points). Pointwise values of the subharmonic representative are never
  used (README §2.3).

**N11-3 (D; README §2.4).** "Positive Borel measure in `ℝⁿ`" is formalized as `∀ K compact, μ K < ∞`. This
hypothesis is needed for claims 3–5: `IsWeakLaplacian univ 0 (∞ • δ₀)` holds by the Bochner convention, which
would give `u = 0 ∈ L^p` with `μ ≠ 0` and `T₂μ ≡ ∞`. It is not needed, and not assumed, for claims 1 and 2, for
uniqueness, or for the converse `T₂μ ∈ L^p ⇒ Δ(−c_n T₂μ) = μ` (where `T₂μ(x₀) < ∞` at one point already forces local
finiteness, `measure_lt_top_of_rieszPotential_lt_top`).

**N11-4 (= E-19 / M01 N1-1, D; p. 572, l. 109–113; p. 573, l. 128). Sign and normalisation of `c_n`; a clash of
notation.**
- The paper's `G_R ≤ 0`, with `u = h_R + ∫ G_R dμ` and `u ≤ h_R`, forces `c_n = −1/((n−2)σ_n) < 0` and
  `c₂ = −1/(2π)`. So `u = c_n ∫|x−y|^{2−n} dμ` is `≤ 0`, as it should be.
- The formalization writes `−u = newtonConst · T₂μ` with `newtonConst = 1/((n−2)σ_n) = −c_n > 0`. In M01's
  normalisation this is `u = Γ * μ` (`subharmonic_Lp_ae_eq_integral_fundSol`).
- The display of `μ*_α` on the same page (l. 144–145) reuses `c_n` for the unrelated constant `|B(0,1)|^{α/n−1}`,
  which also depends on `α`. Classification T (harmless).

**N11-5 (G, minor; p. 573, l. 126–130).** "For `n > 2` they are exactly those Newtonian potentials
`u = c_n ∫|x−y|^{2−n} dμ` belonging to `L^p(ℝⁿ)`". The argument shows only that every subharmonic `L^p` function is
such a potential. The converse, that a Newtonian potential in `L^p` is subharmonic with Laplacian `μ`, is not argued.
It needs:
- Fubini with the representation formula `Φ = Γ * ΔΦ`;
- integrability of `T₂μ |ΔΦ|`, which follows from `T₂μ ∈ L^p ⊂ L¹_loc`;
- σ-finiteness of `μ`, which follows from `T₂μ(x₀) < ∞` at one point.

Formalized as `subharmonic_Lp_of_rieszPotential` and used for claim 5 (`exists_subharmonic_Lp_iff`).

**N11-6 (checked, no error; p. 573, l. 132–134).** "Unless `μ` is identically zero, `|u(x)|` dominates `|x|^{2−n}`
for large `|x|` and so `p` must be greater than `n/(n−2)`." Explicitly: choose `ρ` with `m = μ(B(0,ρ)) ∈ (0, ∞)`.
Then `|u(x)| ≥ c m 2^{2−n} |x|^{2−n}` for a.e. `|x| ≥ ρ`, because `|x − y| ≤ 2|x|` for `|y| < ρ ≤ |x|`. Moreover
`∫_{|x|≥ρ} |x|^{(2−n)p} dx = σ_n ∫_ρ^∞ t^{n−1−(n−2)p} dt` is finite iff `(n−2)p > n`. The inequality is strict and
correct: at `p = n/(n−2)` the integral diverges logarithmically.

**N11-7 (checked, no error; p. 573, l. 115–126).**
- *Monotonicity.* `u ≤ h_R ≤ h_{R'} ≤ 0` for `R ≤ R'`: `0` is a harmonic majorant because `u ≤ 0`, and `h_{R'}`
  restricted to `B(0,R)` is a harmonic majorant.
- *Limit of the Green function.* `lim_{R→∞} G_R(x,y) = c_n|x−y|^{2−n}`. With `y' = yR²/|y|²`, `|x − y'| ∼ R²/|y|`,
  so `R^{n−2}|y|^{2−n}|x−y'|^{2−n} ∼ R^{2−n} → 0`. For `n = 2`,
  `log(|x−y'||y|/(R|x−y|)) ∼ log(R/|x−y|) → ∞`.
- *Monotone convergence.* `−G_R(x, ·) 1_{|y|≤R}` increases with `R` (Green functions increase with the domain), so
  monotone convergence applies as claimed.

**N11-8 (= E-24; p. 572, l. 95).** The citation `[Hay]` dangles; the intended reference is `[HK]` (Hayman–Kennedy).

**N11-9 (D).**
- *Ambient space.* The statements are made in a general finite-dimensional inner product space `E`, with
  `finrank ℝ E = 2` or `3 ≤ finrank ℝ E`, and its Lebesgue measure.
- *A.e. statements.* "`u ≤ 0`", "`u = 0`" and the representation hold a.e. (`L^p` does not see null sets).
- *`n = 2`.* "The question only makes sense for `n > 2`" (p. 573, l. 134–137; also announced in the
  introduction, p. 571, l. 40–43: "the problem only makes sense for `n ≥ 3` and `p > n/(n−2)`") is formalized as
  `exists_subharmonic_Lp_iff_of_eq_two` (`∃ u ⟺ μ = 0`) and `div_lt_of_lintegral_rieszPotential_rpow_lt_top`.
- *Bridge to Theorem 2.1.* The combination with Theorem 2.1 for `α = 2`, `1 < p < ∞`, is
  `exists_subharmonic_Lp_iff_fracMaximal`. Theorem 2.1 is stated for `n > 2`, which is exactly the case where the
  bridge applies.

## 11. Requests

- **Root file** (owner of `BrunaOrtegaCerda.lean`): done (`import BrunaOrtegaCerda.Section2`,
  `import BrunaOrtegaCerda.Section2Maximal`).
- **README** (§3 table, dependency graph, main results):
  - M11's files are `Section2.lean` (a `module`) and `Section2Maximal.lean` (plain; it imports `Theorem21.lean`).
  - The dependencies are `M11 ◄─ M02` and `M04` (the latter only for `Section2Maximal.lean`).
  - Done (rv4 F7): README "Main results" lists `BrOC.exists_subharmonic_Lp_iff` (claim 5, the bridge to Theorem
    2.1) and `BrOC.subharmonic_Lp_of_rieszPotential` (the "exactly those" converse).
  - New optional candidates (rv4 F5): `BrOC.exists_subharmonic_Linfty_iff`, `BrOC.exists_subharmonic_Linfty_iff_of_eq_two`
    (claim 5 at `p = ∞`). They use only `Defs.lean` and Mathlib notions; README decides whether to list them.
- **M02 owner.**
  - N2-3: the `p = ∞` counterexample for `n ≥ 3` should be a constant (`u ≡ −1`, or `h ≡ 1`), not `max(Γ, −1)`
    (see N11-1). Done (= rv1 F3; M02 N2-3 now uses the constants and is merged into N11-1).
  - M02's doc cites Mathlib names that are deprecated in this Mathlib: `edist_eq_enorm_sub` → `eDist_eq_eNorm_sub`,
    `ofReal_norm_eq_enorm` → `ofReal_norm`, `enorm_eq_ofReal_abs` → `Real.eNorm_eq_ofReal_abs`. Done (fixA).
  - Nothing is requested in the Lean files: every M02 statement used here has the needed form.
- **M01 owner (optional).** `neg_fundSol_eq` and `fundSol_sub_eq_neg_toReal` (stated here, `n ≠ 2`) are facts about
  `fundSol` that could live in `Foundations/Fundamental.lean`. If another wave-3 module (M08, M10) also needs them,
  move them there to avoid duplicates. No change is needed for M11.
- **`Defs.lean`:** none.
