# Review rv11: code of Theorem 3.5 for bounded `C²` domains (M18)

Referee: independent agent (did not write the code or the plan). State of the working copy: 25 Dec 2026, 23:22. Nothing was built.
`Domain/Necessity.lean` and `Domain/Potential.lean` changed at 23:19, during the review (two unused `[Nontrivial E]` removed); line numbers
are those of the files after that change.

**Read.** PDF p. 12 (journal p. 581, render) and pp. 10–14; `Defs.lean`; `Theorem35.lean`; all of `Domain/{Carleson,Reflection,ReflectedKernel,Potential,Necessity}.lean`
and `Foundations/UnitCut.lean`; the diff to HEAD of `Ball/*.lean`, `Section35Kernel.lean`, `BrOCChallenge.lean`, `comparator/`,
`scripts/`; the port diffs of the other files of `BrunaOrtegaCerda/`; `Domain/{Balls,Distance}.lean`, parts of `Domain/Boundary.lean`; M18, rv10.
Not read: the port diffs of `OrtegaCerdaMultipliers/`.

## Verdict: ACCEPT WITH MINOR FIXES

No blocker and no major finding. Both statements say what p. 581 says, for a larger class of domains, and nothing is hidden in them. The
proofs use what the docstrings say, up to the wrong or imprecise sentences below. All fixes are to comments, or optional refactoring.

| Question | Answer |
|---|---|
| 1. Statements faithful, no hidden weakening | yes (section 1) |
| 1. Project = challenge file; other 31 statements = HEAD | yes, checked by script (section 2) |
| 2. Docstrings | 11 wrong, stale or imprecise places (F1–F11) |
| 3. Quality | one repeated computation, some repeated proofs, one dead lemma (F12–F17) |
| 4. `sorry`, `axiom`, `native_decide`, `set_option`, `nolint` | none in the new or changed files; the only `sorry`s are the 33 of the challenge file and of `comparator/statements.lean` |

## 1. The statements

**`theorem3_5`.** p. 581: there is a bounded subharmonic `u` in `Ω` with `Δu = μ` iff `δ(y)dμ` is a Carleson measure and (2) holds.

- *Condition (2).* `∫⁻ r in Ioo 0 (λδ(x)), μ(B(x, r)) r^{1−n}` for all `x ∈ Ω`: exactly the paper. It is a lower integral of a nonnegative
  function, so it has no junk value. The balls lie in `Ω` because `λ < 1`.
- *Carleson.* `ν(B(ξ, r) ∩ Ω) ≤ C r^{n−1}` for `ξ ∈ ∂Ω` and **every** `r > 0`: exactly the paper.
- *`λ`.* The equivalence holds for each fixed `λ ∈ (0, 1)` ("Fixed `λ < 1`"). This is the strong form.
- *`u`.* `|u| ≤ C` a.e. on `Ω`, and the weak equation. Since `μ ≥ 0`, `u` agrees a.e. with a subharmonic function, which is then bounded by
  the same `C` everywhere (it is the limit of the means of `u` over small balls). So (⇐) gives the `u` of the paper, and (⇒) assumes no more than the paper.
- *Bochner junk.* `∫ Φ dμ` is the only Bochner integral against `μ`. `hμ` makes `Φ` integrable, so it is never a junk value. `∫ u ΔΦ` is
  harmless because `u ∈ L¹_loc(Ω)`. Without `hμ` the implication (⇒) would be false (`μ = ∞·δ_a`, `u = 0`), so the hypothesis is needed.
- *Negative constants.* `ENNReal.ofReal C = 0` for `C < 0`, which only makes the bound stronger. Harmless under `∃ C`.
- *Mass of `μ` off `Ω`, also infinite or on `∂Ω`.* Invisible in every term: `δ = 0` there, `Φ = 0` there, `∩ Ω`, balls inside `Ω`.
- *Degenerate `Ω`.* `Ω = ∅` is allowed (`ρ ≡ 1`) and both sides are true. `Ω` need not be connected. `Ω = E` is impossible (bounded, `n ≥ 2`).
  A zero of `ρ` is always a boundary point, since `∇ρ ≠ 0` there.
- *Smoothness.* §3.6 says only "a general `Ω` in `ℝⁿ`"; `IsC2Domain` is the class used for Theorems 3.1–3.4 in this project.

**`isCarlesonOn_iff_cond3_of_isC2Domain`.** (3) is the integral over `Ω ∖ B(x, λδ(x))` with an open ball, that is `|x − y| ≥ λδ(x)`, as printed.
`|x − y|^{−n}` is finite there. No finiteness of `μ` is assumed, and none is needed. `[Nontrivial E]` excludes only `n = 0`.

## 2. Identity of the statements (script on the sources)

- `BrOCChallenge.lean`: 33 theorems. The two new ones are `theorem3_5` and `isCarlesonOn_iff_cond3_of_isC2Domain`; none disappeared.
- The other **31** theorems, `theorem3_5_ball` and `isCarlesonOn_iff_cond3` included, have the same docstring and the same statement as in HEAD, character by
  character. The only change is `:= by sorry` → `:=` + newline + `by sorry` in two of them.
- All 33 statements and docstrings are equal, character by character, in the project, in `comparator/statements.lean` and in the challenge file.
- `Defs.lean` is unchanged and is copied verbatim into the challenge file. `comparator/config.json` lists exactly the 33 names.
- `scripts/check_statements.py HEAD`: "OK: no statement changed" (with the 12 approved entries of I-08).
- *Meaning after the port.* `MemLp` is now `inhmgELpNorm f p μ < ∞`. For `p ≠ 0` this is `eLpNorm f p μ < ∞` (`memLp_iff_eLpNorm_of_ne_zero`), so the note in
  NOTEBOOK is right and the old statements keep their meaning.

## 3. Findings

### Wrong, stale or imprecise sentences

**F1 — minor. `Ball/Necessity.lean:41–43`.** "Other new private helpers: …, and the scaled ramp lemmas (`hasDerivAt_scaledRamp`, …)". These lemmas are now public.
- *Fix.* "Other new private helpers: `norm_zeta`, `integral_ball_norm_sub_rpow_le`, `nonneg_of_ae_abs_le_ball`, `carleson_real_bound`. The scaled ramp lemmas
  (`hasDerivAt_scaledRamp`, `deriv_scaledRamp`, `deriv_deriv_scaledRamp_nonneg`, `contDiff_scaledRamp`) are also used in `Domain/Necessity.lean`."
- The docstring at line 423 ("The scaled ramp `s ↦ ε convexRamp(s/ε)`.") does not say what the lemma states, and the other three have none. Now that they are
  public: "`(ε convexRamp(·/ε))′(s) = smoothTransition(s/ε − 1)`", and one line for each of the others.

**F2 — minor. `Domain/ReflectedKernel.lean:50`.** "for a test function `Φ` on `Ω` and `x ∈ Ω`". The hypothesis is `z x ∉ Ω`; `x ∈ Ω` is not assumed.
- *Fix.* "for a test function `Φ` on `Ω` and a point `x` with `z(x) ∉ Ω` (the second term of `k` gives `Φ(z(x)) = 0`)".

**F3 — minor. `Domain/Necessity.lean:239–240`.** "`ρ` becomes positive after a step of length `2|ρ(y)|/m`". The proof gives `ρ ≥ 0`, not `> 0`; that is enough.
- *Fix.* "`ρ ≥ 0` after a step of length `2|ρ(y)|/m` in the direction of `∇ρ(y)` (`m > 0` a lower bound of `‖∇ρ‖` near `∂Ω`)". `m` is not defined in the text now.

**F4 — minor. `Domain/Necessity.lean:22–26` (module docstring).**
- "the convex ramps `ε ψ(w/ε)`": `ψ` is not defined here, and in the imported `Foundations/UnitCut.lean` it is the cut-off. *Fix.* "`ε · convexRamp(w/ε)`".
- "(`w = −χρ`, …)" is only the case `r ≤ 1`. *Fix.* "(`w = −χρ` for `r ≤ 1`, `χ` a cut-off of `B(ξ, 2r)`, for which `∫_Ω |Δw| ≤ C r^{n−1}`; `w = −ρ` for `r ≥ 1`)".

**F5 — minor. `Domain/Carleson.lean:358–362`.** The letter `n` is the unit vector in "`B(ξ − Rn, R)`, `|n| = 1`, `x₁ = ξ − rn`" and the dimension in "`(2T)ⁿ`", in one docstring.
- *Fix.* Call the unit vector `e` in the docstring and in the statement (`ν` is the measure in this file).

**F6 — minor. `Domain/Reflection.lean:22–23` and `:60`.**
- "far from `∂Ω`, `z(x)` is any point far from `Ω`". The construction is one specific point, and it must depend measurably on `x`.
  *Fix.* "far from `∂Ω`, `z(x) = x + 2De` with `D = diam Ω + 1` and `e` a fixed unit vector".
- Line 60 says what the point is but not what is proved. *Fix.* Add: "satisfies `δ(x) ≤ |2p − x − y|` and
  `||2p − x − y|² − |x − y|²| ≤ 4δ(x)(δ(y) + (2/R)(δ(x) + |x − y|)²)` for `y ∈ Ω`, if `δ(x) ≤ R`".

**F7 — minor. `Theorem35.lean:32–33`.** "`theorem3_5_ball` … proved with the Green potential …, as in the paper". True only for (⇐). The necessity on the ball uses the test functions of
`Ball/Necessity.lean`, not the Green decomposition of the paper (N-97).
- *Fix.* "`theorem3_5_ball` is the case of the unit ball (see …): sufficiency with the Green potential `ballGreenPotential μ` of the ball (`Ball/Potential.lean`), as in the
  paper; necessity with test functions (`Ball/Necessity.lean`)."

**F8 — minor. `Ball/Green.lean:216`.** "The same in `ℝ≥0∞`: …". The lemma just above is `neg_ballGreen_eq_integral`, so "the same" points to the wrong statement.
- *Fix.* "`fundProfile_sq_sub_fundProfile_sq` in `ℝ≥0∞`: …". The module docstring should also list the two lemmas that the domain case uses,
  `ofReal_fundProfile_sq_sub_fundProfile_sq` and `setLIntegral_ball_le_of_le_lintegral_Ioo`.

**F9 — minor. `Section35Kernel.lean:11, 14–15` and `Section35.lean:34–36`.** The cut-off is no longer in `Section35Kernel.lean`.
- *Fix.* Title: "§3.5: the approximate solution and its weak Laplacian (M09, first half)"; reflow lines 14–15 and add "the cut-off `unitCut` is in `Foundations/UnitCut.lean`".
  In `Section35.lean`: "the kernels, the localization, … are in `Section35Kernel.lean` (imported here), and the cut-off is in `Foundations/UnitCut.lean`".

**F10 — minor (port). `Section35.lean:45`, `Disc/Projection.lean:27`, `lakefile.toml:15–16`.**
- "In this Mathlib `MemLp` does not contain measurability" is false: `eLpNorm` and `inhmgELpNorm` are `∞` for a function that is not a.e. strongly measurable. The port
  corrected the same sentence in `Zeros/Theorem53.lean` but not this one. *Fix.* "`MemLp` contains a.e. strong measurability, so the `memLp_*` lemmas prove it separately from the bound of the integral."
- `Projection.lean:27`, "`MemLp` here does not carry a measurable representative", needs the same care: it gives one through `MemLp.aestronglyMeasurable`.
- `lakefile.toml` still says that the vendored library is the v4.36.0 version of MR2006561, commit `9090708`. `VENDORED.md` now says MR2714969, commit `d3f1e19`.

**F11 — minor (documents outside Lean).**
- `README.md:129`, "Only the interior and exterior ball conditions are used": wrong. The necessity of the Carleson condition uses the defining function itself (`ρ ∈ C²`, `∇ρ ≠ 0` on `∂Ω`).
  NOTEBOOK N-104 has it right. *Fix.* "Only the interior and exterior ball conditions and a `C²` defining function are used."
- `blueprint/M10_Theorem35.md`: `STATE.md` plans a note for §2. Also stale: the scope (l. 5–7), the file table (l. 15: contents and imports of `Ball/Carleson.lean`), and in §7 the rows
  "(3) holds iff `δ dμ` is Carleson … Not formalized" (l. 731) and "Theorem 3.5 for smooth `Ω` … Open" (l. 732). A note at the top of M10 that points to M18 is enough.
- `scripts/check_statements.py`: `ball_ne_univ`, `ball_subset_cond3_region`, `measure_ball_inter_le_of_cond3` and `withDensity_ball_lt_top_of_cond3` are described as "generalized … `Domain/Carleson.lean`", but
  that file has no lemma with these names. *Fix.* "removed: replaced by `IsC2Domain.ne_univ` / `withDensity_le_of_cond3_of_ball_subset`".
- Already on the list in `STATE.md`, not repeated here: README "Statistics" and "Quality pass", `formalization.yaml` (line counts), the Result section of `comparator/README.md`.

### Quality

**F12 — minor. `Domain/Carleson.lean:61–82` and `:145–169`.** The two `have key` are the private lemmas `tail_identity` and `kernel_identity` of `Domain/Boundary.lean:585, 682`, which this file imports. The
second one is `kernel_identity` with `C = K`, `ρ = D`, up to the order of the factors; the first is `tail_identity` with `β = s − a`. About 45 lines.
- *Fix.* Make the two lemmas public and use them. The new lemmas themselves are not duplicates of `lintegral_compl_ball_le_of_ball` and `lintegral_ball_le_of_ball`: those need
  the bound for all balls and are for `w dx`, these are for a measure and radii `≥ ρ`.

**F13 — minor. `Domain/Balls.lean:381–419` and `Domain/Reflection.lean:61, 140`.** `HasUniformBalls.reflection_bounds` contains the inequality `δ(x) ≤ |2p − x − y|`, which `HasUniformBalls.exists_reflection` proves again with
another argument, and `exists_isFarReflection` repeats its set `S`, its measurability and its `piecewise`.
- *Fix (optional).* Move `reflection_bounds` to `Domain/Balls.lean` and use it in `exists_reflection`. The structure `IsFarReflection` is close to `IsReflection` (`Kernel.lean:116`); one
  sentence in its docstring should say the difference: all of `Ω` instead of `δ ≤ R₁`, and the third inequality.

**F14 — minor. `Ball/Potential.lean:55–60`.** An inline proof that the ball is not `E`. The same file uses `(isC2Domain_ball 0 1).ne_univ` at line 81.
- *Fix.* `bdist_pos isOpen_ball (isC2Domain_ball 0 1).ne_univ hx`.

**F15 — minor. `Foundations/UnitCut.lean:52–111`.** Moved code, but this is a good moment to clean it. The ten lines that prove "`ψ` is locally constant off the annulus" appear twice (l. 54–63, 72–81), and
`exists_unitCut_bound` proves again the two continuity lemmas that come after it (l. 106–111). It also has no docstring.
- *Fix.* One private lemma for the first; move the continuity lemmas before `exists_unitCut_bound` and use them. The statements do not change.

**F16 — minor. Dead code in the ball files.** Following the names from the 33 main theorems (a text search, not the environment), the only unused declaration of `Ball/*.lean` is
`deriv_deriv_convexRamp_nonneg` (`Ball/Necessity.lean:108`). It was already unused in HEAD; `deriv_deriv_scaledRamp_nonneg` does its work. In the new files every lemma is used.
- *Fix.* Remove it (with an `APPROVED` entry), or prove `deriv_deriv_scaledRamp_nonneg` from it.

**F17 — information, a decision. `theorem3_5_ball` is now a special case.** It is `theorem3_5 hn (isC2Domain_ball 0 1) hμ hlam`. 51 declarations are used only for its separate proof: 15 in `Ball/Green.lean`,
27 in `Ball/Necessity.lean` (the function `w_ζ` and its test functions), 8 in `Ball/Potential.lean`, `lintegral_bdist_lt_top_of_isCarlesonOn` in `Ball/Carleson.lean`. They are not dead code while that proof stays.
- *Advice.* Keep it: the README, N-34, N-35 and N-97 describe it, and it follows the paper more closely. But say in the docstring of `Theorem35.lean` that the statement also follows from `theorem3_5`.

## 4. What I looked for and did not find

- **Mathlib duplicates** (grep, a few minutes): none for the dyadic integrals, the mollification lemmas (Mathlib has only the pointwise Hölder bound `eNorm_convolution_le`), the comparison `cδ ≤ −ρ`, or `norm_add_smul_sq`.
- **Unused `have`s or hypotheses.** By a text search and by reading, each named `have` of the new files is used by name, or by `linarith`, `nlinarith`, `positivity` or `gcongr`. The two unused `[Nontrivial E]` were removed at 23:19. In
  `Ball/Green.lean:217` and `Domain/ReflectedKernel.lean:93` the instance is used, but only for `0 < σ_n` where `0 ≤ σ_n` is enough (`abs_fundProfile_sub_le` does it without the instance). Optional.
- **Constants.** I checked the constants of the docstrings against the statements: `2^a/(1 − 2^{a−s})`, `2^{κ+a}/(1 − 2^{κ−a})`, `(1 + κ⁻¹)C(2T)ⁿ/r`, `(2σ_n)⁻¹m^{−n}`, `2M∫_Ω|Δw|`, and the ranges of `λ`, `r`, `κ`. All agree.
- **File and lemma names** in the module docstrings of the new files: all exist.
- **Comments in the proofs** of the new files: few, short and useful.
