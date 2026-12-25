# On `L^p`-solutions of the Laplace equation and zeros of holomorphic functions — Lean 4 formalization

A Lean 4 / Mathlib formalization of

> J. Bruna and J. Ortega-Cerdà, *On `L^p`-solutions of the Laplace equation and zeros of holomorphic functions*,
> Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **24** (1997), no. 3, 571–591, MR1612330.

Repository: <https://github.com/joaquimortega/MR1612330>.

Given a positive measure `μ` on a domain `Ω ⊆ ℝⁿ`, the paper asks when `Δu = μ` has a solution `u ∈ L^p(Ω)`. On `ℝⁿ`
(§2) the answer is the `L^p` condition on the Riesz potential `T₂μ`, or equivalently (Theorem 2.1) on a fractional
maximal function. On a bounded smooth domain (§3, Theorem 3.1) it is a local condition of the same kind in terms of
`δ(x) = dist(x, ∂Ω)`. For `p = ∞` (Theorem 3.5) the answer is a Carleson condition on `δ dμ` together with a local
potential condition. On the unit disc (§4) the paper gives an explicit solution operator and characterizes the
measures `ν` with `(1 − |z|²)²Δu = ν` solvable in `L^p` (Theorem 4.4). As an application (§5) it studies the zero
sequences of the classes `𝒜_p` (`log|f| ∈ L^p(𝔻)`), `ℬ_p` (`log⁺|f| ∈ L^p(𝔻)`) and `𝒲_p` of holomorphic functions on
the disc (Theorems 5.1–5.3).

## Status

- **Complete for the scope below.** The library `BrunaOrtegaCerda` (namespace `BrOC`) has no `sorry`, `admit`,
  `axiom` or `native_decide`, and the build has no warnings (Mathlib standard linter set, no linter suppressed).
  Every statement in scope is proved, in the corrected form recorded in `NOTEBOOK.md`.
- **Main results** (`comparator/statements.lean`): 33 theorems, listed below. They depend only on `propext`,
  `Classical.choice` and `Quot.sound`, and `lake comparator` accepts them against the self-contained statement file
  `BrOCChallenge.lean` (`comparator/README.md`, `comparator/last_run.log`). The statements were frozen after nine
  independent reviews (git tag `scaffold-reviewed`). No main statement has changed since then. The only changes are
  the approved changes to helper lemmas listed in `scripts/check_statements.py` (NOTEBOOK I-01–I-08), and two new main
  theorems (December 2026): Theorem 3.5 for bounded `C²` domains and the equivalence (3) ⟺ Carleson for them.
- **Errata.** `NOTEBOOK.md` has 104 entries: 11 errata (E), 24 gaps (G), 23 typos (T), 25 simplifications (S) and
  21 formalization divergences (D). It also records 8 rejected candidates, 6 differences between the authors' TeX
  file and the print, and the implementation log. Theorem 4.4 is false as printed. A corrected version of the paper,
  with these corrections incorporated, is in [`fixed/bruna_ortega_fixed.pdf`](fixed/bruna_ortega_fixed.pdf).

### Scope (decided with the author, 2026-11-25)

- §§2–3 in **general dimension**: `E` is any finite-dimensional real inner product space with its Lebesgue
  measure, `n = finrank ℝ E ≥ 2`. Theorem 2.1 is proved for `0 < α < n`, without the paper's hypothesis `n > 2`.
- Theorem 3.1, Lemma 3.2, Theorems 3.3, 3.4 and 3.5 for **bounded `C²` domains** (`IsC2Domain`; the paper says
  "smooth"), all `n ≥ 2`. Theorem 3.5 (`p = ∞`) is also proved separately for the unit ball, with its Green function.
  For general domains the paper relies on Green-function and Poisson-kernel estimates cited from [Swe] and on the
  Green decomposition of bounded subharmonic functions; the proof here needs neither (NOTEBOOK N-104).
- Theorem 4.4 in corrected form: (a) for some `λ` ⟺ (a) for all `λ` ⟺ (b), `1 ≤ p < ∞`; (e) ⇒ (a), `p ≥ 1`;
  (a) ⇒ (e), `p > 1`; (a) ⇒ (c). Part (d) is **false as printed** (`ν = dA`: `T_ν = π·Id` is not compact, while
  (a), (b), (c), (e) hold). (c) ⇒ (a) is a cited result ([Lue1]) and is not formalized. (a) ⇒ (e) **fails at
  `p = 1`**, and the counterexample is formalized (`theorem4_4_e_one_counterexample`).
- Everything else in §§2–5 is in scope, including the unnumbered claims of the text. Not formalized are the
  cited results above, the `p = 1` remark on `ℙ₀`, `𝕂₀` at the end of §4.1 (its kernels are only described through
  cited estimates; its conclusion is a case of Theorem 3.1), the remarks citing H. Shapiro, the extensions mentioned
  in §1, and the open problem on `ℬ_p` (NOTEBOOK, "Not formalized").

## Main results

| Paper | Lean (`BrOC.…`) | File (`BrunaOrtegaCerda/`) |
|---|---|---|
| Theorem 2.1 (p. 573): `T_αμ ∈ L^p` ⟺ `μ*_α ∈ L^p`, `1 < p < ∞`, `0 < α < n` | `theorem2_1` | `Theorem21.lean` |
| §2 (p. 573): no nonzero subharmonic `L^p` function on `ℝ²` | `subharmonic_Lp_plane` | `Section2.lean` |
| §2: for `n ≥ 3`, subharmonic `L^p` functions are Newtonian potentials, `T₂μ ∈ L^p`, `p > n/(n−2)` | `subharmonic_Lp_newtonian` | `Section2.lean` |
| §2: conversely `T₂μ ∈ L^p` gives the solution `−c_n T₂μ` | `subharmonic_Lp_of_rieszPotential` | `Section2.lean` |
| §2: for `n ≥ 3` an `L^p` solution exists iff `T₂μ ∈ L^p` | `exists_subharmonic_Lp_iff` | `Section2.lean` |
| §2, `p = ∞` (announced on p. 571), `n ≥ 3` and `n = 2` | `exists_subharmonic_Linfty_iff`, `exists_subharmonic_Linfty_iff_of_eq_two` | `Section2.lean` |
| Lemma 3.2 (p. 575) | `lemma3_2` | `Lemma32.lean` |
| Theorem 3.1 (p. 574), `1 ≤ p < ∞`: (a) ⟺ (b), (c) for some / all `λ` | `theorem3_1` | `Theorem31.lean` |
| Theorem 3.1, `p = 1`: (a) ⟺ (d) `∫ δ² dμ < ∞` | `theorem3_1_one` | `Theorem31.lean` |
| Theorem 3.3 (p. 577), Theorem 3.4 (p. 580) | `theorem3_3`, `theorem3_4` | `Theorem33.lean`, `Theorem34.lean` |
| Remark after Theorem 3.4 (p. 581), `n = 2` | `remark3_4` | `Theorem31.lean` |
| Theorem 3.5 (pp. 580–581) for bounded `C²` domains; for the unit ball | `theorem3_5`, `theorem3_5_ball` | `Theorem35.lean` |
| §3.6: (3) ⟺ `δ dμ` Carleson (bounded `C²` domains; the unit ball) | `isCarlesonOn_iff_cond3_of_isC2Domain`, `isCarlesonOn_iff_cond3` | `Domain/Carleson.lean`, `Ball/Carleson.lean` |
| §3.6: (2) is necessary (any `Ω`) | `exists_cond2_of_bounded` | `Ball/Necessity.lean` |
| Lemma 4.1 (p. 582) | `lemma4_1` | `Disc/Projection.lean` |
| §4.1 (p. 582): `v = ℙ[v] + 𝕂[Δv]` for subharmonic `v ∈ L¹(𝔻)` | `disc_decomposition` | `Disc/Decomposition.lean` |
| Theorem 4.2 (p. 583) | `theorem4_2` | `Disc/Theorem42.lean` |
| Lemma 4.3 (p. 584): the biharmonic Green function | `lemma4_3` | `Disc/Biharmonic.lean` |
| Theorem 4.4 (p. 585), corrected form | `theorem4_4` | `Disc/Theorem44.lean` |
| Theorem 4.4 as printed is false at `p = 1` | `theorem4_4_e_one_counterexample` | `Disc/Theorem44.lean` |
| §4.4 (p. 585): dyadic form of `μ*_λ ∈ L^p(𝔻)` | `dyadic_iff` | `Disc/Dyadic.lean` |
| Theorem 5.1 (p. 586): zero sequences of `𝒜_p` ⟺ (6), of `𝒲_p` ⟺ (7) | `theorem5_1_A`, `theorem5_1_W` | `Zeros/Theorem51.lean` |
| Theorem 5.2 (p. 588): random zero sequences | `theorem5_2` | `Zeros/Random.lean` |
| p. 588: (7) is the exact condition on the radii (`𝒜_p`, `ℬ_p`) | `radialCondition_iff_exists_memA`, `radialCondition_iff_exists_memB` | `Zeros/Random.lean` |
| Theorem 5.3 (p. 589): subsequences of zero sequences of `ℬ_p` | `theorem5_3` | `Zeros/Theorem53.lean` |
| §5.3 (p. 589): subsequences and hyperbolic stability for `𝒜_p` | `zeroSeq_A_subtype`, `zeroSeq_A_hyperbolic` | `Zeros/Theorem53.lean` |

Page numbers are the journal's. The exact statements, with docstrings, are in `comparator/statements.lean`.

## Errata at a glance

From `NOTEBOOK.md`, section "Main errata at a glance":

- **The kernel constant** (N-38, N-78): the constant `1/2π` of the kernel `K` in (4) must be `1/4π` for the
  standard Laplacian. With `1/2π`, `ℙ[v] + 𝕂[Δv] ≠ v` (`v = |z|²` at `0`), and Lemma 4.3 fails. The same change is
  needed in §5.3, where one identity also lacks the constant altogether.
- **Theorem 4.4 is false as printed** (N-54): (d) fails for `ν = dA`, and (a) ⇒ (e) fails at `p = 1`
  (`‖ν̃‖₁ ≃ ∫(1 + log(1/(1−|w|))) dν`, while (a) at `p = 1` says `ν(𝔻) < ∞`). (e) ⇒ (a) holds for all `p`.
- **Proof of Theorem 5.1** (N-65): Jensen's comparison `N(r)(1−r) ≃ ∫₀^r log(r/|ζ|) dμ` fails in both directions.
  Only a one-sided bound holds, and it suffices.
- **The cut-off of §3.5** (N-26): `Φ((x−y)/(τδ(x)))` needs two derivatives of `δ`, which is only Lipschitz. The
  formalization puts the cut-off at `τδ(y)` instead.
- **Covering argument of §3.2** (N-17): the radii at the centre and at the integration point do not match. Fixed
  with two parameters.
- **`p = 1` cases** (N-81, N-69): Schur's lemma fails at `p = 1` in Theorem 5.3, and so does Hardy's inequality in
  the sufficiency of (7). Both cases follow from other parts of the paper.
- **§2** (N-02): the Liouville-type claims need `p < ∞`, although §1 announces `1 ≤ p ≤ ∞`; the constants are
  counterexamples. The final characterization survives at `p = ∞`.
- Also: the missing square in `H(ζ, η) ≃ …` (N-50), the moment bound of Theorem 5.2, meaningless for real `p`
  (N-74), and harmless slips in Lemma 3.2 (N-13, N-14), in the Taylor remainder of Theorem 3.4 (N-32) and in the
  Green-function estimate for `n = 2` (N-34).

## Proof routes that differ from the paper

The formalization avoids machinery that Mathlib lacks (`blueprint/README.md` §2.7; NOTEBOOK N-89–N-98, N-103, N-104):

- **No Calderón–Zygmund theory.** Theorems 3.3 and 3.4 use one explicit kernel
  `k(x, y) = Γ(x − y) − h_x(y)`, where `h_x` is the second-order Taylor polynomial of `Γ(· − y)` at the reflected
  point `z(x)`. Theorem 3.4 follows from a **Schur test with weights `δ^{−a}`**. Neither `‖∇²Φ‖_q ≃ ‖ΔΦ‖_q` nor
  Hardy's inequality in tubular coordinates is needed.
- **Explicit solution operators instead of duality.** The Hahn–Banach / Riesz-representation arguments of
  §§3.4–3.5 are replaced by `S f(y) = ∫ k(x, y) f(x) dx` and `S μ(y) = ∫ k(x, y) dμ(x)`. These solve `ΔSf = f` and
  `ΔSμ = μ` weakly (by Fubini and the representation formula) and satisfy the norm bounds dual to Theorems 3.3
  and 3.4.
- **Radial test functions** `ψ_{r,R}` with `Δψ_{r,R} = η_R − η_r` (radial mollifiers) replace the Green functions
  of balls. They give a mollified Green identity and the paper's mean-value inequalities almost everywhere, with no
  pointwise Green decomposition of subharmonic functions. The fundamental solution and the representation
  `Φ = Γ * ΔΦ` are obtained in the same way, from radial regularizations.
- **[CMS, §6] is proved**, not assumed. The direction used for Theorem 2.1 and Lemma 3.2 comes from the
  Hardy–Littlewood maximal theorem (Vitali covering), a tent estimate, a Carleson embedding and duality.
- **Theorem 3.5 without the Green function of `Ω`.** The bounded solution is `u(y) = ∫ (Γ(x − y) − Γ(z(x) − y)) dμ(x)`, with
  the reflected point `z(x)` again. This kernel is as small as the Green function away from the diagonal, up to a term
  that a Carleson measure integrates. The Carleson condition is necessary by a test function made from a cut-off of
  the defining function of `Ω`. Only the interior and exterior ball conditions and a `C²` defining function are used.
- Also: Theorem 3.5 on the ball uses the explicit Green function (Kelvin reflection) and test functions instead of
  the Riesz decomposition. §4.1 extends Green's identity to functions vanishing to second order on `∂𝔻` instead of
  the orthogonal-decomposition argument, and §5.3 uses the same tool instead of the automorphism argument.

## Layout

| Path | Content |
|---|---|
| `BrunaOrtegaCerda/Defs.lean` | statement-level definitions (imports only Mathlib; copied verbatim into `BrOCChallenge.lean`) |
| `BrunaOrtegaCerda/**` | the formalization (namespace `BrOC`), one or more files per blueprint module (`blueprint/README.md` §3) |
| `OrtegaCerdaMultipliers/` | subset of the companion library (namespace `OC`: 2D potential theory, log-modulus, polar coordinates, disc geometry, Schur test), vendored (`VENDORED.md`) |
| `blueprint/` | `README.md` (scope, design decisions, module table, dependency graph), one detailed doc per module (`M00`–`M18`), the agent guides `GUIDE_*.md`, `QUALITY_PASS.md` |
| `reviews/` | independent referee reports: blueprint and scaffold (`rv1`–`rv9`), Theorem 3.5 for `C²` domains (`rv10` plan, `rv11` code) |
| `comparator/`, `BrOCChallenge.lean`, `BrOCSolution.lean` | main statements, comparator configuration and log, challenge and solution files |
| `NOTEBOOK.md` | errata, gaps and simplifications found in the paper; implementation log |
| `fixed/bruna_ortega_fixed.pdf` | the corrected paper (its TeX source, the version with the changes marked and the change list are kept locally) |
| `formalization.yaml` | metadata ([formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4) |
| `scripts/` | statement-freeze check, challenge generator, worktree and merge helpers, comparator sandbox wrapper |

## Building

Lean `v4.37.0-rc2`, Mathlib commit `a7bad5ae` (the only dependency). The last version for Lean `v4.36.0` is commit `2c01c60`.

```sh
lake exe cache get
lake build
COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config.json   # see comparator/README.md
```

## Statistics

- `BrunaOrtegaCerda/`: 57 files, 30,752 lines (30 of the files are `module`s); 1,323 declarations (`#lint`, plus
  830 generated automatically); longest file `Kernel.lean`, 1,306 lines.
- `OrtegaCerdaMultipliers/` (vendored): 20 files, 9,026 lines.
- `comparator/statements.lean`: 33 main theorems; `BrOCChallenge.lean`: 547 lines.
- Blueprint: 19 module documents (18,345 lines) besides `README.md`; 11 referee reports (3,901 lines); `NOTEBOOK.md`:
  104 entries, 8 rejected candidates, 8 implementation-log items.
- History: 164 commits from the project skeleton (2026-11-25 23:18 CET) to the merge of the quality pass
  (2026-11-26 17:01 CET), followed by the documentation; port to Lean v4.37.0-rc2 and Theorem 3.5 for bounded `C²`
  domains in December 2026.

## Quality pass (Tau Ceti filters)

Final pass (November 2026, on the completed formalization: no `sorry`, all 31 main theorems accepted by
`lake comparator`), with the criteria of the pass of the previous project (MR2006561). Mechanical filters, all
passing on the final tree of November. In December 2026, after the port and Theorem 3.5 for `C²` domains, they were run
again with the same outcome: 33 main theorems accepted, 0 errors of `#lint` in 1323 declarations, no build warnings, only
the approved changes I-01–I-08.


- no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `have _ := h` / `_h` workarounds in
  `BrunaOrtegaCerda/` (`grep`);
- axioms of all 31 main results: `propext`, `Classical.choice`, `Quot.sound` (`comparator/last_run.log`);
- `lake build` of `BrunaOrtegaCerda` (Mathlib standard linter set: `weak.linter.mathlibStandardSet`,
  `unusedVariables.analyzeTactics`, `longFile = 1500`), `OrtegaCerdaMultipliers`, `BrOCChallenge` and
  `BrOCSolution`: 0 errors, 0 warnings, 0 infos (only the 31 intended `sorry` warnings of `BrOCChallenge.lean`);
- every file has a Mathlib-style copyright header and a module docstring;
- no file is longer than 1500 lines (longest: `Kernel.lean`, 1306);
- Mathlib environment linters (`#lint in BrunaOrtegaCerda`): 0 errors in 1289 declarations (plus 791
  automatically generated ones);
- `scripts/check_statements.py scaffold-reviewed .`: OK (only the approved changes I-01–I-07);
- `scripts/make_challenge.py` regenerates `BrOCChallenge.lean` and `comparator/config.json` unchanged;
- `lake comparator`: "Your solution is okay!".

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

Not applied: Tau Ceti requires every file to be a `module`. Here 30 of the 57 files are (among them `Defs.lean`,
which must be one for the comparator challenge); the other 30 include every file that imports the vendored library,
which is not a module. No hypothesis of a main theorem was dropped and no main statement or docstring changed (they
are copied verbatim into `comparator/statements.lean`). The vendored library `OrtegaCerdaMultipliers/` was outside
the pass: it is a verbatim copy of the companion projects' library, which had its own pass. The helper lemmas
introduced by the Q5 splits are listed in `blueprint/QUALITY_PASS.md`.

## Credits and license

Formalized with Claude (Anthropic) in Claude Code, directed by J. Ortega-Cerdà. License: Apache-2.0 (`LICENSE`).
