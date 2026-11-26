# Review rv9: reconciliation of the whole blueprint (M00–M17) before the statement freeze

Referee: independent agent (did not write any module). Branch `review/rv9`, base `d86fd7c` (after fixA/fixB and the
eight per-module reviews rv1–rv8).

**Read.** `blueprint/README.md`, `blueprint/GUIDE_review.md`, `BrunaOrtegaCerda/Defs.lean`, the "Depends on",
"Provides", "Requests" and "Lean statements" sections of all 18 docs (plus the proof passages that the scripts below
flagged), the pre-freeze lists of rv1–rv8, `scripts/check_statements.py`, `scripts/make_challenge.py`,
`OrtegaCerdaMultipliers/VENDORED.md`.

**Scope.** Cross-module consistency only (interfaces, duplicates, verbatim copies, import graph, main statements,
global linter hazards, build). Mathematical truth and faithfulness of individual statements were the job of rv1–rv8
and were not re-reviewed.

## Verdict

**OK to freeze after two small scaffold changes (F1, F2) and some doc fixes.** No blocker, no major.

F1 and F2 are minor by severity, but they **gate the `scaffold-reviewed` tag**. Each deletes a declaration or removes
instance arguments, which `check_statements.py` (deletions) or the frozen-statement rule (changed elaborated types)
forbids afterwards. F3 is recommended at the same time.

- The interfaces are consistent. Every project name cited by a doc exists with the form used, and every
  "Depends on" attribution names the right module.
- The "Lean statements" sections are exact copies of the scaffold.
- The import structure respects the plain/module rule and has no cycles.
- All 31 main results exist, the 6 pinned ones match README §5, and all of them use only `Defs.lean` + Mathlib.
- `lake build BrunaOrtegaCerda` passes. Its only warnings are 832 `declaration uses 'sorry'`.

**Main statements that need a `Defs.lean` move (point 5): none.** `subharmonic_Lp_newtonian` and
`subharmonic_Lp_of_rieszPotential` already inline `newtonConst` as
`(((finrank ℝ E : ℝ) - 2) * (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹`. `zeroSeq_A_hyperbolic` already
inlines `OC.pseudoHyp` as `‖(a i - b i) / (1 - conj (a i) * b i)‖`. No main statement mentions `discKernel`'s `OC`
twin, `localPotential_*` helpers, operators (`solFun`, `mollify`, `qOp`, …) or any non-`Defs` constant.

Findings, by severity:

| # | Severity | Where | One line |
|---|---|---|---|
| F1 | minor, **pre-freeze** | `Disc/RegKernel.lean:34` | `BrOC.Disc.laplacian_sFun_normSq_sub` is an exact duplicate of the vendored `OC.laplacian_sFun_normSq_sub` |
| F2 | minor, **pre-freeze** | `Ball/Green.lean:40`, `Ball/Necessity.lean:66`, `Ball/Carleson.lean:34` | a file-wide `variable [MeasurableSpace E] [BorelSpace E]` (and `[FiniteDimensional ℝ E]`) is auto-included into measure-free lemmas: `unusedSectionVars` warnings once the proofs exist |
| F3 | minor (pre-freeze recommended) | `Disc/Theorem44.lean`, `Zeros/Theorem51.lean` | the deferred `import BrunaOrtegaCerda.Theorem31` (M14, M15) is safe; add it now |
| F4 | minor (doc) | README §3 graph | the graph does not list the actual direct imports |
| F5 | minor | `BrunaOrtegaCerda.lean` | the root has no copyright header or module docstring, and 9 files are imported only transitively |
| F6 | minor (doc) | M12, M13, M16, M17 "Lean statements" | the `open …` / `noncomputable section` lines are omitted |
| F7 | minor (doc) | M00 §3 | the main-statement table lacks 5 names that README lists |
| F8 | minor (comparator) | future `comparator/statements.lean` | three main statements need `open scoped ComplexConjugate`, and every main statement needs its exact binder context |
| F9 | minor, optional | M03, M04 files | the files are plain without need; making them modules would remove M10's twin of `lintegral_Ioo_rpow_eq_top` |
| F10 | minor, info | `BrOC` vs `OC` | 9 names exist in both namespaces; harmless today (no file opens `OC` or `BrOC`) |

## 1. Cited names (interfaces)

**Method.**
1. Extract every backticked span and every Lean code line outside the "Lean statements" sections of the 18 docs.
   Keep the identifier-like tokens: 11 746 occurrences, 3 337 distinct.

   The filter keeps only tokens of at least 4 characters that contain `_` or `.` or are camelCase. Single-word
   lowercase names (`bdist`, `disc`, `mollify`, `section33`, …) were therefore checked in a second pass: 150
   distinct backticked single words. Those that resolve in the project are `arg02pi`, `bdist`, `berezin`, `cone`,
   `cutoff`, `disc`, `mollifier`, `mollify`, `nontangential`, `section33`, `section34`, `section35` and `tent`. The
   rest are file names, keywords, tactics, hypothesis names and structure fields (`centers`, `cover`, `rpos`, …).
   No single-word citation of a missing project name was found.
2. Resolve each token with a `MetaM` command in an env importing the root `BrunaOrtegaCerda`:
   - first `env.contains (p ++ tok)` for `p ∈ {BrOC, BrOC.Disc, BrOC.Zeros, BrOC.Harmonic, BrOC.Stab,
     BrOC.RandomZeros, OC, _root_, MeasureTheory, …}`;
   - then Lean's own `ResolveName.resolveGlobalName` with the current namespace set to `BrOC` and each sub-namespace,
     and with the opens of the files. This resolves exports, aliases and field projections.
3. Run `#check @n` in a scratch file importing `BrunaOrtegaCerda` on every resolved project name: **1 028 names
   (933 `BrOC.*`, 95 `OC.*`), 0 errors.**

**Unresolved tokens.** All were inspected by hand. Each falls in one of these classes:
- file and module names (`Balls.lean`, `Disc.Dyadic`, …);
- local constants and math (`C_pτ²`, `T_λμ`, `n_kj`, …), tactics (`tfae_have`, `field_simp`, …);
- structure fields used in proofs (`centers_subset`, `pairwiseDisjoint`, `r_bound`, `finite_support`,
  `laplacian_eq`, …);
- `smoothTransition` API fragments (`zero_of_nonpos`, `one_of_one_le`, …);
- Mathlib names that the docs themselves mark as non-existent (`mul_le_mul_right'`, `ENNReal.eq_inv_mul_iff`,
  `ENNReal.rpow_le_rpow_of_nonpos`, `ContDiff.continuousMultilinear_apply_const`,
  `MeasureTheory.tendsto_setLIntegral_of_monotone`, `lintegral_iUnion_mono`);
- **historical notes about deleted names**: `BrOC.Disc.{bdist_disc_eq, localMaximal_mono, laplacian_mul,
  aemeasurable_localMaximal_disc, isWeakLaplacian_withDensity_of_contDiffOn, lowerSemicontinuous_measure_ball}`,
  `BrOC.Harmonic.ennreal_rpow_le_rpow_of_nonpos`, `Stab.{diracSum, zeroCount, arg02pi_mem_Ioc, …}`,
  `sigmaFinite_restrict_of_isOpen`, `enorm_le_eLpNormEssSup`. Each occurrence is phrased "was deleted / former copy",
  and no proof step uses one. `MMO.*` (M15 l. 45, 124–125) names a lemma of the companion project as a pattern to
  copy, not as a dependency.

**Dot notation.** For every `h….name` whose head is a local hypothesis, the scan checked that a declaration
`X.name` exists in a project namespace `X` of the expected kind. It did not check the type of `h` at each call
site. I checked by hand the sites where several namespaces offer the same last component:
- `hΦ.mono` (M08 l. 190, `hΦ : IsTestFunction`);
- `hz.pos` (M08 l. 335, `IsReflection` field);
- `hf.integrable` (M08 l. 564, `hf : MemLp`, so Mathlib's `MemLp.integrable`);
- `h.subtype` (M17 l. 18, `DyadicCondition`; already checked by compiling).

The project namespaces that the dot calls resolve to include:
- `hΩ.isOpen`, `.isBounded`, `.ne_univ`, `.isCompact_closure`, `.exists_reflection`, `.exists_isReflection`,
  `.exists_hasUniformBalls` → `BrOC.IsC2Domain.*`;
- `hz.integrable_solMeasure`, `.isWeakLaplacian_solMeasure`, `.exists_abs_reflKernel_le_far`, `.le_dist` →
  `BrOC.IsReflection.*`;
- `hΦ.contDiff`, `.hasCompactSupport`, `.laplacian`, `.integrable` → `BrOC.IsTestFunction.*`;
- `h.ae_mollify_sub_eq_lintegral`, `.mollify_mono`, `.congr_ae` → `BrOC.IsWeakLaplacian.*`;
- `ha.isWeakLaplacian_log_norm`, `.finite_norm_le` → `BrOC.IsZeroSeqOf.*`;
- `hf.memB` / `hf.memW` → `BrOC.MemA.memB` / `BrOC.MemB.memW`;
- `h.of_pseudoHyp_lt`, `h.subtype` → `BrOC.DyadicCondition.*` / `BrOC.RadialCondition.*`;
- `h2.symm` → `BrOC.Stab.IsNear.symm`;
- `B.cover`, `B.pairwiseDisjoint_ball`, `B.lintegral_le_of_forall_ball` → `BrOC.BesicovitchFamilies.*`.

Where `hΩ` is `IsOpen Ω` (M02 l. 208–238), `hΩ.measurableSet` and `hΩ.mem_nhds` are Mathlib's.

**Call forms.** A script parsed every cited application `name a₁ … a_k` of a project declaration (named arguments
`(x := …)` dropped) and compared `k` with the explicit binders of the declaration (binder lists dumped from the env):
- 44 calls had more arguments than explicit binders. All of them are false positives: named arguments, math
  (`meanValueKernel R (x − y) dμ`), a measure applied to a set (`zeroMeasure a K`), or a `⊆`-lemma applied to a
  membership proof (`dyadicRegion_subset_dyadicAnnulus k j hz`).
- About 70 calls differ only in the names of the hypothesis arguments. Spot checks (`isWeakLaplacian_of_contDiffOn
  isOpen_ball … hpos`, `integral_mul_laplacian_eq hΩ hu …`, `theorem3_1 (E := ℂ) … isC2Domain_disc hμ hp`,
  `dyadic_iff (λ := 1/2) … hp hμ`, `localMaximal_mono disc μ z h`, `sigmaFinite_restrict isOpen_ball hμ`,
  `measurable_localMaximal disc λ μ`, `withDensity_laplacian_lt_top isOpen_ball hu hK hKΩ`) are positionally and
  type-correct.
- Nit, no action needed: M02 l. 187/296 and M10 l. 627 write `IsTestFunction.integrable hμ` for `hΦ.integrable hμ`.

**Restated signatures.** M09 §10.2 restates 5 signatures from other modules in code blocks. All 5 are identical to
the scaffold. No other doc restates a foreign signature in a code block.

**"Depends on" attributions.** The bullets `- Mxx …: names` were parsed, and each name was looked up in the module
that defines it. All agree. The only apparent mismatches are "used for …" mentions of the doc's own lemmas (M12
l. 21, 23) and the joint bullet "M12/M13" of M14 l. 20.

**Names used without an import.** Some docs cite names that are not in the import closure of their own files:
- **M14 and M15 cite `BrOC.theorem3_1`** (M09). This is deliberate and documented (M14 l. 11–13, M15 l. 19–21):
  "the implementation additionally imports `BrunaOrtegaCerda.Theorem31`". See F3.
- M01, M02 and M10 cite `OC.*` lemmas and M03's `Harmonic.lintegral_Ioo_rpow_eq_top` only as patterns to copy,
  since their own files are modules and cannot import plain files. All of these are phrased as "copy" or "same as".
- M00 §3 lists the main results and M06/M07 refer forward to `theorem3_1`. These are not dependencies.

## 2. Duplicates and shadowing

**Exact duplicates.** A `MetaM` scan hashed the types of all theorems in the env (Mathlib + `OC` + project), with
universe parameters normalised, and then compared candidates with `Expr.eqv`. Exactly one project theorem has a type
identical to that of another declaration: **F1**.

**Near duplicates.** All theorem pairs from different files whose sets of non-generic constants have Jaccard
similarity ≥ 0.8 (321 pairs) were screened by hand. None needs a change; the relevant ones are:
- `BrOC.lintegral_Ioo_zero_ofReal_rpow_eq_top` (M10, `Ball/Green.lean:109`) and
  `BrOC.Harmonic.lintegral_Ioo_rpow_eq_top` (M03): the integrands differ (`ofReal s ^ q` vs `ofReal (s ^ q)`). The
  pair is acknowledged by cross-reference docstrings (rv6 F4) and is forced by the plain/module barrier. See F9.
- `BrOC.harmonic_Lp_eq_zero` and `BrOC.weakHarmonic_Lp_ae_eq_zero` (M11) are one-line wrappers (`p : ℝ`) of M02's
  `eq_zero_of_harmonicOnNhd_of_memLp` and `IsWeakLaplacian.ae_eq_zero_of_memLp` (`p : ℝ≥0∞`). They are intentional
  paper-claim forms and are already proved in the scaffold.
- `BrOC.IsReflection.memLp_one_solFun` (M08, Theorem 3.3 file) is the `p = 1` case of `memLp_solFun`. M08 §3.6 uses
  it as the base case.
- `BrOC.Disc.lintegral_inv_normSq_mul_rpow_le(')` (M12) is a product-form restatement of
  `OC.lintegral_disc_rpow_div_normSq`, proved from it by rewriting (M12 §2.2).
- `BrOC.Disc.schur_test_weighted` vs `OC.schur_test`: the M12 lemma is the weighted version (different statement).
- `ball_subset_setOf_dist_lt` (M06) and `setOf_dist_lt_subset_ball` (M05) are converse inclusions.
- The general-`E` lemmas `BrOC.{hasCompactSupport_laplacian, tsupport_laplacian_subset,
  laplacian_eq_zero_of_notMem_tsupport, integral_mul_laplacian_of_contDiffOn, lintegral_ball_comp_norm_sub}` (M01/M02)
  generalise their `ℂ`-versions in `OC`. They are not duplicates.

**Shadowing.** For every project declaration `BrOC[.Sub].x`, the scan checked whether `x` also exists at the root, in
`BrOC`, in any `BrOC.Sub` (`Disc`, `Zeros`, `Harmonic`, `Stab`, `RandomZeros`), in `OC`, or in `MeasureTheory`,
`Set`, `Metric`, `Filter`, `Real`, `Complex`, `ENNReal`, …:
- no `BrOC` ↔ `BrOC.Sub` clash and no `BrOC.Sub` ↔ `BrOC.Sub'` clash;
- no clash with a Mathlib name in those namespaces;
- 9 `BrOC`/`OC` same-name pairs (F10).

## 3. "Lean statements" sections vs the files

**Method.**
- Declaration level: for each module, compare the statements (keyword to `:=`, whitespace-normalised, comments
  removed; the extractor of `check_statements.py`) of all declarations of its files, as listed in the README table,
  with those in the doc's "Lean statements" section.
- Line level: diff the full text after removing the copyright header, `module`/`import` lines, module docstrings
  (`/-! … -/`) and `sorry` bodies (`:= by` + `sorry` vs `:=`). This also covers declaration docstrings, `variable`
  blocks, `omit … in` lines, `section`/`namespace`/`end` lines and the order of declarations.

**Result.**
- Declaration level: **956 declarations in the files, 956 in the docs, 0 missing, 0 extra, 0 different.**
- Line level: identical for all 18 docs, with two exceptions:
  - M14 has the same lines, but the doc gives `Disc/Dyadic.lean` before `Disc/Theorem44.lean`. That is fine.
  - The preamble lines `open …` / `open scoped …` / `noncomputable section` (`@[expose] public …` for modules) are
    omitted in M05, M12, M13, M16 and M17. M05 states them in prose; M12, M13, M16 and M17 do not (F6).

## 4. Imports, README §3, root file

- **README table vs disk.** The table lists exactly the 50 files of `BrunaOrtegaCerda/`. No file is missing on disk
  and no file is missing from the table.
- **Root.** Every file is in the import closure of `BrunaOrtegaCerda.lean`. Nine are imported only transitively:
  `Foundations/{Calculus,Radial,Mollifier,Fundamental}` and `WeakLaplacian` (via `MeanValue`), and `Ball/*` (via
  `Theorem35`). See F5.
- **Plain/module rule.** No `module` imports a plain file. All imports of module files are `public import`.
  - `Defs.lean` is a `module`.
  - Modules (21 files): `Defs`, `Basic`, `Foundations/*`, `WeakLaplacian`, `MeanValue`, `Domain/*`, `Section33`,
    `Kernel`, `Theorem33`, `Ball/*`, `Theorem35`, `Section2`.
  - Everything else is plain.
- **Cycles.** There is no cycle between modules Mxx. The file level cannot have one, since the build passes.
- **Graph (README §3, "planned") vs the actual direct imports.** No actual import falls outside the transitive
  closure of the planned graph. The direct edges differ:

  | Module | README | actual direct | difference |
  |---|---|---|---|
  | M08 | M01 M02 M05 M12 | M02 M05 M12 | M01 only via M02 |
  | M09 | M01 M02 M05 M06 M07 M08 | M06 M07 M08 | M01, M02, M05 transitive |
  | M10 | M01 M02 M05 | M00 M02 M05 | `Ball/Carleson` imports `Basic` (M00) directly; M01 via M02 |
  | M11 | M02 M04 | M00 M02 M04 | `Section2` imports `Basic` directly |
  | M13 | M00 M12 | M00 M12 OC | `Disc/Theorem42` imports `OC.Foundations.LocalEstimates` |
  | M14 | M00 M09 M12 M13 OC | M00 M13 OC | **M09 not imported yet** (F3); M12 via M13 |
  | M15 | M00 M02 M09 M12 M14 OC | M00 M02 M12 M14 OC | **M09 not imported yet** (F3) |
  | M17 | M12 M14 M15 | M12 M14 M15 OC | `Zeros/Stability` imports `OC.Foundations.DiscGeometry` |

  All other rows agree. See F4.

## 5. Main results

- All 31 names in README "Main results" exist and live in `BrOC` (not in a sub-namespace): `theorem2_1`, the six M11
  names, `lemma3_2`, `theorem3_1`, `theorem3_1_one`, `theorem3_3`, `theorem3_4`, `remark3_4`, `theorem3_5_ball`,
  `isCarlesonOn_iff_cond3`, `exists_cond2_of_bounded`, `lemma4_1`, `theorem4_2`, `disc_decomposition`, `lemma4_3`,
  `theorem4_4`, `theorem4_4_e_one_counterexample`, `dyadic_iff`, `theorem5_1_A`, `theorem5_1_W`, `theorem5_2`,
  `theorem5_3`, `radialCondition_iff_exists_memA/B`, `zeroSeq_A_subtype`, `zeroSeq_A_hyperbolic`.
- **Pins.** The README §5 pins of `theorem3_1`, `theorem3_1_one`, `theorem5_1_A`, `theorem5_1_W`, `theorem5_2` and
  `theorem5_3` equal the scaffold statements character for character (whitespace-normalised). `section33` has no
  `IsOpen Ω`, as README requires.
- **Constants used.** For each main declaration, `ci.type.getUsedConstants` was filtered to constants from
  `BrunaOrtegaCerda.*` or `OrtegaCerdaMultipliers.*` other than `BrunaOrtegaCerda.Defs`. **The list is empty for all
  31.**
- **Nontrivial and finrank.** No theorem in the project carries both `[Nontrivial E]` and a `finrank` hypothesis
  (scanned with `forallTelescope`). So there is no redundant `Nontrivial`.
- M00 §3 (main-statement table) is missing five of these names (F7). For the comparator file, see F8.

## 6. Global linter hazards

**Section instances.** A `MetaM` scan listed every instance binder of every theorem that is not referenced in the
rest of its type (306 cases). Two kinds of cases were dropped:
- the binders written in the theorem's own signature (`[Nontrivial E]`, `[SFinite μ]`, …), which the
  `unusedSectionVars` linter does not report;
- definitions, whose instances are used in the body.

What remains are binders auto-included from `variable` blocks. The proof can use such a binder only if the statement
or the proof sketch needs it.

A scratch test shows that `linter.unusedSectionVars` fires on this layout in this toolchain as soon as a proof is
sorry-free:

```
theorem bracket_test … := by rfl   -- in a section with Green.lean's variable block
-- warning: automatically included section variable(s) unused in theorem `bracket_test`:
--   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
```

The `sorry` bodies hide this today. Most modules already handle it: M02 and M05 use sectioned `variable`s, and M04,
M06, M08, M09 and M11 use `omit … in`. **M10 is the exception** (F2).
- Some theorems have `[MeasurableSpace E] [BorelSpace E]` auto-included although their statement contains no
  measure, integral or measurability. Apart from M10, the only one is `IsC2Domain.exists_isReflection`, whose proof
  calls M05's `IsC2Domain.exists_reflection`, and that lemma carries `[BorelSpace E]`, so the instance is used there.
- Auto-included `[FiniteDimensional ℝ E]` also remains in some M05, M02 (`isTestFunction_comp_sub_left`), M03 and
  Section35 lemmas. I did not verify these lemma by lemma. Their placement is a deliberate design: M05 §0 ("instances
  … appear only where needed"), M03 §0, and rv2/rv8 (F9), which reviewed those modules. The plausible uses are
  compact closed balls (`ProperSpace`), Besicovitch, Haar measure, or a called lemma that carries the instance.

**Hypotheses with only a vacuous use.**
- A per-declaration heuristic matched hypothesis names against the docs' proof passages. It was inconclusive: the
  docs reason in mathematical notation, and the script skips declarations without a matching heading. So for all
  but the main statements, this point rests on rv1–rv8.
- A grep of docs and reviews for "unused / not needed / vacuous / redundant" found these notes: M04 S-entry
  `n > 2`, M11 N11-3, M16 "increasing", M17 `0 < δ`, rv1 F2 `hτ0`, rv7 G1 `hg`, rv6 F7 `hμ`. All are already applied
  in the scaffold. For example, `exists_ae_lintegral_measure_ball_le` takes only `hτ1`,
  `Zeros.lintegral_zeroMeasure` has no `hg`, and `isCarlesonOn_iff_cond3` has no `hμ`.
- For the **31 main statements**, where a superfluous hypothesis would become permanent and comparator-visible,
  every explicit hypothesis was mapped by hand to a named step of the doc's assembly proof. The table below is the
  result. Four M11 main statements are already proved in the scaffold from helper lemmas without any linter warning,
  so their hypotheses are used by Lean itself: `subharmonic_Lp_plane`, `subharmonic_Lp_of_rieszPotential`,
  `exists_subharmonic_Lp_iff` and `exists_subharmonic_Linfty_iff_of_eq_two` (M11 §4, §7).

| Main statement (doc §) | explicit hypotheses → where used |
|---|---|
| `theorem2_1` (M04 §2.2) | `hα₀`, `hαn`, `hp` → the quantitative §2.1 (←); `hαn.le` → §1.1 (→) |
| `lemma3_2` (M04 §4.1) | `hp` → the (CMS) constant and Hölder (`1 < p`) |
| `subharmonic_Lp_plane` (M11 §4, proved) | `hn`, `hp`, `hμ`, `hu`, `h` → `ae_ofReal_neg_eq_lintegral_iSup hp hμ hu h`, `…_of_eq_two hn` |
| `subharmonic_Lp_newtonian` (M11 §5) | `hn`, `hp`, `hμ`, `hu`, `h` → `ae_ofReal_neg_eq_rieszPotential`, `lintegral_rieszPotential_rpow_lt_top_of_subharmonic`, `subharmonic_Lp_exponent`; `hμ` necessary (N11-3) |
| `subharmonic_Lp_of_rieszPotential` (M11 §7, proved) | `hn`, `hp`, `hT` → `memLp_newtonPotential`, `isWeakLaplacian_newtonPotential hn` |
| `exists_subharmonic_Lp_iff` (M11 §7, proved) | `hn`, `hp`, `hμ` → (⇒) `lintegral_rieszPotential_rpow_lt_top_of_subharmonic hn hp hμ` |
| `exists_subharmonic_Linfty_iff` (M11 §7a) | `hn` → `newtonConst_pos hn`, `…_of_three_le hn`; `hμ` → (⇒) `exists_ae_lintegral_iSup_meanValueKernel_le hμ` |
| `exists_subharmonic_Linfty_iff_of_eq_two` (M11 §7a, proved) | `hn`, `hμ` → (⇒) as above with `…_of_eq_two` |
| `theorem3_1` (M09 §10.2) | `hn`, `hΩ`, `hμ`, `hp` → `section33`, `section35`, M06's `lintegral_localPotential_rpow_lt_top_of_localMaximal` |
| `theorem3_1_one` (M09 §10.3) | `hn`, `hΩ` → `section34`; `hμ` → (⇒) `section33`, `section32_one` |
| `theorem3_3` (M08 §2.4) | `hn` → `Nontrivial`, the kernel (`n ≥ 2`); `hΩ` → `exists_isReflection`, 2.3 |
| `theorem3_4` (M08 §3.4) | `hn`, `hΩ` as above; `hq` → the weighted Schur test 3.1 (`1 < q`) |
| `remark3_4` (M09 §10.4) | `h2` → `hn`, the `n = 2` identities; `hΩ`, `hμ`, `hp` → `theorem3_1`; `hlam` → `η`, `λ'`, `λ₁` |
| `theorem3_5_ball` (M10 §6) | `hn` → `Nontrivial`, `exists_lintegral_enorm_ballGreen_le hn`; `hμ` → both directions; `hlam` → (⇒) `exists_cond2_of_bounded`, (⇐) the potential bound |
| `isCarlesonOn_iff_cond3` (M10 §2.6) | `hlam` → `cond3_of_isCarlesonOn`, `isCarlesonOn_of_cond3` (`κ = (1−λ)/(1+λ)`) |
| `exists_cond2_of_bounded` (M10 §5.4) | `hμ`, `hΔ` → M02's `exists_ae_lintegral_measure_ball_le`; `hM` → the bound `2M`; `hlam` → `τ = √λ < 1`, `τ² = λ` (`Real.mul_self_sqrt` needs `0 ≤ λ`) |
| `lemma4_1` (M12 §2.3) | `hp` → the conjugate exponent `q`, the Schur weights |
| `theorem4_2` (M13 §3.4) | `hp`, `hlam`, `hμ` → `lintegral_one_sub_sq_lt_top_of_localMaximal hp.le hlam hμ`, 3.3 |
| `disc_decomposition` (M12 §5.1) | `hv`, `hμ`, `hΔ` → `lintegral_one_sub_normSq_sq_lt_top hv hμ hΔ`, `ae_measure_singleton_eq_zero hμ`, … |
| `lemma4_3` (M13 §4.7) | `hζ` → `memLp_two_discKernel_left hζ`, `isWeakLaplacian_discKernel hζ`, `if_pos hζ`; `hη` → 4.6 (`integral_discKernel_mul_eq_integral_green … hη`) |
| `theorem4_4` (M14 §11) | `hp`, `hν` → `theorem4_4_ab hp hν`, `theorem4_4_ea`, `theorem4_4_ae` |
| `theorem4_4_e_one_counterexample` | no hypotheses |
| `dyadic_iff` (M14 §5.7) | `hlam`, `hp`, `hμ` → 5.6, 5.2, 5.3 |
| `theorem5_1_A` (M15 §5.6) | `hp` → both directions; `ha`, `hfin` → (⇐) `exists_memA_of_dyadicCondition hp ha hfin` |
| `theorem5_1_W` (M15 §6.11) | `hp` → both; `ha`, `hfin` → (⇐) 6.9/6.10 |
| `theorem5_2` (M16 §4) | `hp`, `h7`, `hind`, `hunif` → 3.7; `hr0`, `hr1` → `polarSeq_mem_disc`; `hfin` → `finite_norm_polarSeq_le` |
| `radialCondition_iff_exists_memA/B` (M16 §5.4) | `hp`, `hr0`, `hr1`, `hfin` → (⇒) `theorem5_2`; (⇐) `hr0` for `‖a n‖ = |r n|`, `hp` for `MemB.memW` |
| `theorem5_3` (M17 §8.4) | `hp` → `memB_one_of_memB hp`, `hp.eq_or_lt`, 7.3 |
| `zeroSeq_A_subtype` (M17 §1.5) | `hp` → `theorem5_1_A hp` twice |
| `zeroSeq_A_hyperbolic` (M17 §4.5) | `hp`, `hδ`, `hb`, `hab` → `finite_norm_le_of_pseudoHyp_lt hδ ha hb hab'`, `.of_pseudoHyp_lt hp hδ …`, `theorem5_1_A hp b hb hbfin` |

No main-statement hypothesis is unused or used only vacuously. No new global finding.

## 7. Build

`lake build BrunaOrtegaCerda` (with `weak.linter.mathlibStandardSet = true` from the lakefile) completes all 18 384
jobs. The only warnings are 832 `declaration uses 'sorry'`. No `axiom`, `native_decide` or `set_option … false` for
a linter appears in `BrunaOrtegaCerda/**`. All 50 library files have the copyright header and a module docstring and
are at most 392 lines long. The root file lacks both (F5).

---

## Findings

### F1 (minor; scaffold + M12 doc; **fix before the freeze**). Exact duplicate of a vendored lemma

- **Where.** `BrunaOrtegaCerda/Disc/RegKernel.lean:33–37`:

  ```lean
  theorem laplacian_sFun_normSq_sub {s : ℝ} (hs : 0 < s) (z ζ : ℂ) :
      Δ (fun w ↦ OC.sFun (s ^ 2 / 4) (s ^ 2) (‖w - z‖ ^ 2)) ζ =
        -(4 * Real.pi) * OC.bumpKernel s (ζ - z)
  ```

  Its type is `Expr.eqv`-identical to that of the already proved `OC.laplacian_sFun_normSq_sub {s} (hs) (y w : ℂ)`
  (`OrtegaCerdaMultipliers/Potential/Weyl.lean:85`, same argument order: centre, then point). The vendored file is
  already in scope through `Disc/Flat.lean → OrtegaCerdaMultipliers.Potential.Weyl`.
- **Fix.**
  - Delete the declaration and its docstring from `Disc/RegKernel.lean` and from M12 §6 (l. 1059).
  - In M12 l. 541–545 (proof of `laplacian_regKernel`), cite `OC.laplacian_sFun_normSq_sub hs z ζ` for the first
    piece, which is the same computation the doc describes.
  - Optionally add `OC.laplacian_sFun_normSq_sub` to M12's "Depends on" (`Potential/Weyl.lean`).

  A `grep -rn laplacian_sFun_normSq_sub blueprint BrunaOrtegaCerda` (docstrings included) finds no other use: only
  `Disc/RegKernel.lean:34`, M12 l. 541 and M12 l. 1059. No other module (M13 included) cites the `Disc` name, so
  the deletion breaks no reference. No project file opens `OC`, so the replacement must be written qualified, as
  `OC.laplacian_sFun_normSq_sub`.

  A deletion after the `scaffold-reviewed` tag is refused by `check_statements.py`, hence "before the freeze".

### F2 (minor; scaffold, M10; **fix before the freeze**). Auto-included section instances in `Ball/*`

Each of the three `Ball` files has a single file-wide block:

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
```

(`Ball/Green.lean:40`, `Ball/Necessity.lean:66`, `Ball/Carleson.lean:34`). So every lemma gets all five instances.
In the lemmas below the statement mentions no measure. Each proof in M10 §1.1, §1.9 and §4.2–§4.6 is pure calculus
or norm algebra, so `unusedSectionVars` will fire when the `sorry`s are replaced. The only fix is `omit` or a
section split, which removes instance arguments from the elaborated statements. That must happen before the freeze.

**Certain** (statement and proof are measure-free, so `[MeasurableSpace E] [BorelSpace E]` are unused):
- `Ball/Green.lean`:
  - `ballBracketSq_eq_norm_sq` (:55), `sqrt_ballBracketSq_le` (:124). `[FiniteDimensional ℝ E]` is unused too:
    norm algebra in an inner-product space.
- `Ball/Necessity.lean`:
  - `laplacian_real_comp` (:72), `laplacian_norm_sub_rpow_neg` (:102),
    `inner_gradient_ballPoissonLike_factors` (:108), `laplacian_ballPoissonLike` (:115),
    `isTestFunction_ballCarlesonTest` (:139), `neg_le_laplacian_ballCarlesonTest` (:145). `FiniteDimensional` is
    used by the statement (`Δ`, `gradient`) or by the proof (compact support).
  - `contDiffOn_ballPoissonLike` (:97), `norm_sq_le_of_lt_ballPoissonLike` (:121),
    `bdist_mul_le_ballPoissonLike` (:127). `[FiniteDimensional ℝ E]` is unused as well: `ballPoissonLike` does not
    take it, and the §4.5 proofs use only `contDiff_norm_sq`, `Real.rpow` monotonicity and `bdist_ball_zero_one`
    (which needs `[NormedSpace ℝ E] [Nontrivial E]` only).

**Probable** (`[FiniteDimensional ℝ E]` unused by the written proof; check against M10 §2.2, §2.5, §5.1):
- `Ball/Carleson.lean`:
  - `lintegral_compl_ball_edist_rpow_le` (:40), `lintegral_bdist_lt_top_of_isCarlesonOn` (:57),
    `measure_ball_inter_le_of_cond3` (:78), `withDensity_ball_lt_top_of_cond3` (:93), `isCarlesonOn_of_cond3` (:105).
    These proofs use only `ofReal_rpow_neg_le_tsum_Iio`, `tsum_ofReal_mul_geometric`, `bdist_ball_zero_one`,
    `exists_norm_eq`, `withDensity_apply` and the measurability of balls. None of them carries
    `FiniteDimensional`.
  - `IsCarlesonOn.exists_measure_ball_inter_le` (:50) needs `FiniteDimensional` through
    `exists_mem_frontier_dist_eq_bdist`, but its proof (§2.3: `measure_mono` only) does not use `[BorelSpace E]`.
- `Ball/Necessity.lean`:
  - `lowerSemicontinuous_lintegral_measure_ball` (:191): `FiniteDimensional` is probably unused (Fatou plus M00's
    `lowerSemicontinuous_measure_ball`, which needs only `OpensMeasurableSpace`).

The main theorem `isCarlesonOn_iff_cond3` uses `FiniteDimensional` (through `cond3_of_isCarlesonOn` → §2.3) and
`BorelSpace` (measurable sets for `withDensity`), so its comparator statement keeps both.

**Fix.** Follow M05's pattern:
- one section with `variable {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E]` for the norm-algebra lemmas;
- then `variable [FiniteDimensional ℝ E]` for the calculus lemmas;
- then `variable [MeasurableSpace E] [BorelSpace E]` before the first lemma that integrates.

Alternatively, prefix each lemma above with the matching
`omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in` (resp. `omit [MeasurableSpace E] [BorelSpace E]
in`, `omit [FiniteDimensional ℝ E] in`, `omit [BorelSpace E] in`). M08 and Theorem21/Lemma32/Section2/Section35
already do this. Then update M10 §8 (verbatim block). Callers are unaffected, since the instance arguments are
implicit.

### F3 (minor; scaffold, M14/M15; recommended before the freeze). Add the deferred `Theorem31` import now

The proofs of `Disc.theorem4_4_ab` (M14) and `Zeros.dyadicCondition_of_memA` / `exists_memA_of_dyadicCondition`
(M15) use `BrOC.theorem3_1`. The scaffold defers `import BrunaOrtegaCerda.Theorem31` to the implementation (M14
l. 11, M15 l. 19, M09 Requests).

**Test.** Each of `Disc/Theorem44.lean`, `Zeros/Theorem51.lean`, `Zeros/Random.lean` and `Zeros/Theorem53.lean` was
compiled from a scratch copy with the extra import (the last two get it transitively in the end). All four compile
with 0 errors. The hash of every declaration's type is identical to the original module's. So no name newly in
scope from M06–M09 (`unitCut`, `logKernel`, `approxSol`, …) captures an identifier of these files, and the import
creates no cycle (M09 does not reach M13–M17).

**Fix.** Add `import BrunaOrtegaCerda.Theorem31` to `Disc/Theorem44.lean` and `Zeros/Theorem51.lean` now. Drop the
"the implementation additionally imports" sentences from M14 l. 11–13, M15 l. 19–21 and the two module docstrings.
The frozen import structure is then the final one, and the README graph edges M14 ◄─ M09, M15 ◄─ M09 become true
(F4).

### F4 (minor; README). Dependency graph vs the actual imports

README §3 is labelled "planned". Fix it to the actual direct edges (the table in §4 above). Proposed text, after F3:

```
M00 ◄─ Mathlib
M01 ◄─ M00
M02 ◄─ M01
M03 ◄─ M00
M04 ◄─ M03
M05 ◄─ M00
M06 ◄─ M00 M01 M04 M05
M07 ◄─ M02 M05
M08 ◄─ M02 M05 M12
M09 ◄─ M06 M07 M08
M10 ◄─ M00 M02 M05
M11 ◄─ M00 M02 M04
M12 ◄─ M00 M01 M02 OC
M13 ◄─ M00 M12 OC
M14 ◄─ M00 M09 M13 OC
M15 ◄─ M00 M02 M09 M12 M14 OC
M16 ◄─ M15
M17 ◄─ M12 M14 M15 OC
```

Either keep the label "direct imports" with this list, or keep "planned (transitive)". Mixing the two, as now (M06
lists the transitive M00, M08 lists the transitive M01, M10 omits the direct M00), is what makes the current graph
look wrong. Also drop "planned" from "Main results (planned names, …)": all names exist now.

### F5 (minor; root file)

- `BrunaOrtegaCerda.lean` has no copyright header and no module docstring (README §2.9: "Every Lean file starts
  with the copyright header … and a module docstring"). Add both.
- Import the nine files that are reached only transitively directly:
  `Foundations.{Calculus,Radial,Mollifier,Fundamental}`, `WeakLaplacian` and `Ball.{Green,Carleson,Potential,
  Necessity}`. Then a later change of an intermediate import cannot silently drop a file from
  `lake build BrunaOrtegaCerda`, which builds only the root's import closure.

### F6 (minor; docs M12, M13, M16, M17). "Verbatim" statement blocks omit the `open` preamble

- These four docs omit the `open …` / `open scoped …` / `noncomputable section` lines of each file:
  - M12, M13: `open MeasureTheory Metric Set Filter Complex`,
    `open scoped ENNReal NNReal Topology Laplacian ComplexConjugate`;
  - M16: `… Complex ProbabilityTheory`;
  - M17: `ComplexConjugate`.
- M05 states its preamble in prose; these four docs do not.
- The opens fix the meaning of `exp`, `I`, `conj` and `Δ` in the statements. Add them, as M00–M04 and M06–M11 do, or
  add one sentence like M05's.

### F7 (minor; doc M00 §3). Main-statement table out of sync with README

M00 §3 lacks these README main names:
- `BrOC.theorem4_4_e_one_counterexample`;
- `BrOC.radialCondition_iff_exists_memA`, `BrOC.radialCondition_iff_exists_memB` (M16);
- `BrOC.zeroSeq_A_subtype`, `BrOC.zeroSeq_A_hyperbolic` (M17).

Add the two README rows ("Theorem 4.4 … counterexample", "§5.1 radii claim, §5.3 claims").

### F8 (minor; for `comparator/statements.lean`, which does not exist yet)

`make_challenge.py` appends the statements inside `Defs.lean`'s namespace. The opens there are
`MeasureTheory Metric Set Filter Module Complex` and the scoped `ENNReal NNReal Topology Laplacian`. Therefore:

- `lemma4_1`, `lemma4_3` and `zeroSeq_A_hyperbolic` use `conj`. The statements file needs
  `open scoped ComplexConjugate in` before each of them (or the statements written with `starRingEnd ℂ`).
- The comparator compares elaborated types. Each general-`E` main statement must therefore be copied with exactly
  the instance binders, in the order, that the project declaration has. The `variable` blocks give
  `{E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]`,
  plus the signature's own `[Nontrivial E]` for `isCarlesonOn_iff_cond3` and `exists_cond2_of_bounded`. Do the
  same for the section variables `{Ω}` of `theorem3_3` / `theorem3_4`.

  Generate these binders from `#check @BrOC.name`, not by hand. Settle F2 first, because it must not change any main
  statement: it does not touch `isCarlesonOn_iff_cond3`.

### F9 (minor; optional). M03/M04 files are plain without need

- `Harmonic/{LayerCake,Maximal,Tent}.lean`, `Lemma32.lean` and `Theorem21.lean` import only
  `BrunaOrtegaCerda.Basic` (a module), each other and Mathlib. So nothing forces them to be plain.
- If they became modules (`module`, `public import`, `@[expose] public noncomputable section`), M10 could import
  `Harmonic/LayerCake.lean` and replace `lintegral_Ioo_zero_ofReal_rpow_eq_top` (`Ball/Green.lean:109`) by M03's
  lemma plus `ENNReal.ofReal_rpow_of_pos`.
- This is optional: the twin is documented, and a module conversion is a larger change. If done, it must happen
  before the freeze, since it deletes a declaration.

### F10 (minor; info). `BrOC`/`OC` homonyms

These names exist in both namespaces:
- `discKernel`: **different objects**, `BrOC.discKernel : ℂ → ℂ → ℝ` (kernel (4)) vs
  `OC.discKernel : ℂ → ℂ → ℂ` (a Cauchy-type kernel);
- `logKernel`: a `BrOC` def vs an `OC` theorem;
- `laplacian_sFun_normSq_sub`: see F1;
- `hasCompactSupport_laplacian`, `tsupport_laplacian_subset`, `laplacian_eq_zero_of_notMem_tsupport`,
  `integral_mul_laplacian_of_contDiffOn`, `lintegral_ball_comp_norm_sub`: general `E` vs `ℂ`;
- `tsum_indicator_ball_le`: different statements.

No project file opens `OC` or `BrOC`, and inside `namespace BrOC…` the `BrOC` name wins by namespace priority. So
nothing is ambiguous today. A future file that writes `open OC BrOC` outside the namespace would get ambiguity
errors. No action needed; implementers should write `OC.` qualified, as the docs already do.

---

## Pre-freeze action list

1. **F1**: delete `BrOC.Disc.laplacian_sFun_normSq_sub` (scaffold + M12 §6) and cite `OC.laplacian_sFun_normSq_sub`
   in M12 l. 541.
2. **F2**: restructure the `variable` blocks of `Ball/Green.lean`, `Ball/Necessity.lean` and `Ball/Carleson.lean`
   (or add `omit … in`) for the lemmas listed. Then re-copy M10 §8.
3. **F3** (recommended): add `import BrunaOrtegaCerda.Theorem31` to `Disc/Theorem44.lean` and
   `Zeros/Theorem51.lean`, and update the M14/M15 headers.
4. Docs: F4 (README graph), F5 (root header/imports), F6 (opens in M12/M13/M16/M17), F7 (M00 §3).
5. Re-run `lake build BrunaOrtegaCerda` and the line-level verbatim diff. Then tag.

## How the checks were run (reproducible)

All scripts were run from the worktree root with `lake env lean` on scratch files importing `BrunaOrtegaCerda`:
- env dumps of all project declarations (name, module, binder list with binder info);
- the type-hash duplicate scan (`Expr.eqv` on normalised types);
- the shadowing scan;
- `ResolveName.resolveGlobalName` for doc tokens;
- `#check @n` for all 1 028 cited project names;
- `getUsedConstants` for the 31 main statements;
- the unused-instance-binder scan;
- the `Theorem31`-import test (type hashes before and after).

Python scripts handled the token extraction, the call-arity comparison, the "Depends on" attribution, the
declaration-level and line-level verbatim diffs (the extractor of `check_statements.py`), and the README graph
comparison. None of these files is committed (scratch only).
