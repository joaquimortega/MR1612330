## Quality pass (Tau Ceti filters)

Final pass (November 2026, on the completed formalization: no `sorry`, all 31 main theorems accepted by
`lake comparator`), with the criteria of the previous project's pass (`../MR2006561/README.md`). Mechanical
filters, all passing on the final tree: no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint`
or `have _ := h` / `_h` workarounds in `BrunaOrtegaCerda/` (`grep`); axioms of all 31 main results:
`propext`, `Classical.choice`, `Quot.sound` (`comparator/last_run.log`); `lake build` of `BrunaOrtegaCerda`
(Mathlib standard linter set: `weak.linter.mathlibStandardSet`, `unusedVariables.analyzeTactics`,
`longFile = 1500`), `OrtegaCerdaMultipliers`, `BrOCChallenge` and `BrOCSolution`: 0 errors, 0 warnings,
0 infos (only the 31 intended `sorry` warnings of `BrOCChallenge.lean`); every file has a Mathlib-style
copyright header and a module docstring; no file is longer than 1500 lines (longest: `Kernel.lean`, 1306);
Mathlib environment linters (`#lint in BrunaOrtegaCerda`): 0 errors in 1289 declarations (plus 791
automatically generated ones); `scripts/check_statements.py scaffold-reviewed .`: OK (only the approved changes
I-01–I-07); `scripts/make_challenge.py` regenerates `BrOCChallenge.lean` and `comparator/config.json`
unchanged; `lake comparator`: "Your solution is okay!".

```
Quality pass:
- Q1 Mathlib duplicates: changed — exists_pos_le_of_isCompact was Mathlib's IsCompact.exists_forall_le';
  removed, its two callers use the Mathlib lemma (approved change I-06). Checked by a library search
  (exact?-style, all solutions, Mathlib-only proofs) over the 270 project lemmas whose statements use only
  Mathlib notions (52 of them through `disc`, unfolded to `ball 0 1`) and over the pure-Mathlib helpers
  added by Q5, and by matching statements and conclusions against Mathlib and the vendored library: no
  other hit within the search budget (`maxHeartbeats 100000` per lemma). Exact duplicates of the vendored
  library are replaced by it (OC.mk_norm_one_sub_conj_mul_comm, OC.volume_ball_complex,
  OC.norm_lt_one_of_mem_disc; see Q2).
- Q2 project duplicates: changed — reduced to one copy each: |1 − ā b| = |1 − b̄ a| (4 copies, now
  OC.mk_norm_one_sub_conj_mul_comm), Re((1 + w)/(1 − w)) (3, Disc.re_div_one_add),
  v P(z, ·) ∈ L¹(𝔻) (3, Disc.integrableOn_mul_harmonicBergmanKernel, moved to Disc/RegKernel with
  integrableOn_mul_of_bdd, 2), compact/closed subsets of 𝔻 lie in |z| ≤ r < 1 (3,
  exists_subset_closedBall_of_subset_disc, moved to Basic), area of a disc (2, OC.volume_ball_complex),
  ‖z‖ < 1 on 𝔻 (OC.norm_lt_one_of_mem_disc), ball z (ε(1 − |z|)) ⊆ 𝔻 (2, Disc.ball_subset_disc),
  ofReal_inv_two_pow (2), rpow_add_le_two_mul (2), laplacian_comp_smul (frozen copy and private _aux),
  Harmonic.lintegral_Ioo_rpow (frozen M03 copy moved to Basic, a module file, so that Foundations/Radial
  drops its private copy; lintegral_Ioi_rpow moved with it and Radial's Ici version now follows from it),
  lintegral_ball_edist_rpow_two_sub (the frozen n ≥ 2 version now follows from the general one, moved to
  Section32), the power-mean inequality (∫_S f)^p ≤ ν(S)^{p−1} ∫_S f^p (3 copies: M07's frozen
  lintegral_rpow_le_measure_mul moved to Basic, the frozen Disc.rpow_setLIntegral_le now a one-line
  corollary, Zeros.rpow_lintegral_le_mul removed), integrable_mul_of_continuousOn (now a corollary of M02's
  frozen integrable_mul_of_locallyIntegrableOn, moved to Foundations/Calculus), sigmaFinite_restrict_disc
  (now sigmaFinite_restrict isOpen_ball), RegKernel's private one_sub_conj_mul_ne_zero (now from
  OC.one_sub_conj_mul_ne_zero). Kept: BrOC.disc (= OC.𝔻) and contDiff_primitive
  (= OC.contDiff_integral_of_contDiff): Defs.lean must import only Mathlib, and module files cannot import
  the vendored (plain) files; the frozen pairs harmonic_Lp_eq_zero /
  eq_zero_of_harmonicOnNhd_of_memLp and weakHarmonic_Lp_ae_eq_zero / IsWeakLaplacian.ae_eq_zero_of_memLp
  (ℝ vs ℝ≥0∞ exponents; one is a one-line corollary of the other); Stab.contDiffAt_mobius' and
  Stab.eventually_differentiableAt_mobius' (stronger than the OC lemmas: only 1 − z̄ζ ≠ 0 is assumed);
  Stab.memLp_iff_lintegral_ofReal_rpow_lt_top, memLp_of_lintegral_enorm_rpow_lt_top,
  Disc.memLp_two_iff_lintegral (three different specializations — g ≥ 0 on 𝔻 / one direction on Ω /
  p = 2 — of Mathlib's eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top, 2–10 lines each).
  No duplicated instance.
- Q3 hypotheses: changed — unused instance arguments flagged by #lint dropped from frozen non-main helpers
  (approved changes, scripts/check_statements.py APPROVED and NOTEBOOK): [OpensMeasurableSpace E] of
  IsRadonOn.sigmaFinite (I-04), [Nontrivial E] of mollifier_le_div_volume (I-05) and, as a consequence, of
  ae_tendsto_mollify_of_locallyIntegrable and ae_tendsto_mollify (I-07). The unused-variables linter (with
  analyzeTactics) reports no unused hypothesis, have or pattern variable; main statements untouched.
- Q4 section variables: checked — no declaration picks up an unused `variable` binder (linter
  unusedSectionVars and #lint unusedArguments; the new helpers carry `omit … in` where needed).
- Q5 proofs: changed — the 9 declarations over 100 lines were split into named helper lemmas with docstrings
  (tendsto_integral_mul_laplacian_regGreen 128 lines, lemma3_2 116 (proof only), HasUniformBalls.
  lintegral_bdist_rpow_neg_le_of_le 110, measure_ball_inter_le_of_cond3 110, exists_abs_remKernel_le 109,
  lintegral_rpow_le_of_forall_lintegral_mul_le 105, IsC2Domain.exists_lintegral_kerBound_mul_rpow_le 104,
  radialCondition_of_memW 102, integrable_ballGreen_mul_laplacian 102; 16 helpers); no declaration now
  exceeds 100 lines (longest 99, docstring included); 123 declarations of 51–100 lines remain.
```

Not applied: Tau Ceti requires every file to be a `module`; here 21 of the 51 files are (among them
`Defs.lean`, which must be one for the comparator challenge); the other 30 include every file that imports
the vendored library, which is not a module. No hypothesis of a main theorem was dropped and no main
statement or docstring changed (they are copied verbatim into `comparator/statements.lean`). The vendored
library `OrtegaCerdaMultipliers/` was outside the pass (a verbatim copy of the companion projects' library,
which had its own pass).

### Helper lemmas introduced by the Q5 splits

| Declaration | File | New helpers |
|---|---|---|
| `Disc.tendsto_integral_mul_laplacian_regGreen` | `Disc/Biharmonic.lean` | `memLp_two_laplacian_regGreen`, `sq_le_of_abs_le_log`, `ae_sq_laplacian_regGreen_sub_le`, `norm_integral_mul_laplacian_regGreen_sub_le` |
| `lemma3_2` (main; proof only) | `Lemma32.lean` | `setLIntegral_truncMaximal_rpow_eq_top`, `lemma3_2_of_lt_top` |
| `HasUniformBalls.lintegral_bdist_rpow_neg_le_of_le` | `Domain/Boundary.lean` | `ofReal_bdist_rpow_neg_le_tsum`, `lintegral_dyadic_shell_le` |
| `measure_ball_inter_le_of_cond3` | `Ball/Carleson.lean` | `ball_subset_cond3_region` |
| `exists_abs_remKernel_le` | `Section35Kernel.lean` | `abs_fundSolLoc_sub_le` |
| `Harmonic.lintegral_rpow_le_of_forall_lintegral_mul_le` | `Harmonic/LayerCake.lean` | `iSup_indicator_spanningSets_min`, `rpow_le_of_le_mul_rpow` |
| `IsC2Domain.exists_lintegral_kerBound_mul_rpow_le` | `Kernel.lean` | `lintegral_inter_ball_kerBound_mul_rpow_le`, `lintegral_diff_ball_kerBound_mul_rpow_le` |
| `Zeros.radialCondition_of_memW` | `Zeros/Theorem51.lean` | `inv_two_pow_rpow_add_one_mul` |
| `integrable_ballGreen_mul_laplacian` | `Ball/Potential.lean` | `lintegral_lintegral_enorm_ballGreen_lt_top` |
