# Guide for independent referees of the blueprint and scaffold

You did not write the modules you review. Your job is to find problems **before** the statements are frozen
and cheap implementation agents start proving them. Be adversarial and concrete.

Read: `blueprint/README.md` (design, scope, pinned statements, conventions), `BrunaOrtegaCerda/Defs.lean`,
`fixed/SOURCE_DIFFERENCES.md` (printed vs TeX; §4 errors in both), the module docs `blueprint/Mxx_*.md` you
review, their Lean files, and the docs/files of the modules they depend on (only as far as needed to check
interfaces). The **printed PDF** `literature/ASNSP_1997_4_24_3_571_0.pdf` is authoritative (PDF page N =
journal page 569 + N; render pages with the Read tool, `pages: "N"`); the TeX is `literature/brunadef2.tex`.

## Check, for every declaration of the reviewed modules

1. **Truth.** Is the Lean statement true as written? Watch Lean conventions: `Real.log 0 = 0`, `x / 0 = 0`,
   Bochner integral of a non-integrable function = 0, `ENNReal` arithmetic (`⊤ * 0 = 0`, `rpow` of `0` with
   negative exponent = `⊤`), `toReal ⊤ = 0`, `infDist` to the empty set, `sSup`/`iSup` of unbounded or empty
   sets in `ℝ`, empty `Ω`, `n = finrank` small, `p = 1` edge cases, degenerate radii (`r ≤ 0`), measurability.
   Try to build a counterexample for every suspicious statement.
2. **Faithfulness.** Main statements and the paper's numbered results: do they say what the printed paper
   says (or the corrected form, with a NOTEBOOK entry)? Is anything weaker than the paper without reason?
3. **Minimal hypotheses.** Is each hypothesis used by the written proof? (Unused ones trigger the linter after
   implementation and cannot be removed after the freeze without approval.) Is a needed one missing?
4. **Proof completeness.** Could a competent but literal implementer prove the statement from the doc alone?
   Every step justified, constants explicit, measurability/integrability side conditions handled, Mathlib
   lemma names real (verify with `grep -rn` in `.lake/packages/mathlib/Mathlib`), no hidden appeal to results
   not in Mathlib or in the project. Flag steps that are wrong, vague, or much longer than estimated.
5. **Interfaces.** Every name a doc uses from another module exists there with the form used (same
   hypotheses, same conventions); nothing is duplicated across modules (same name or same content).
6. **Design conformance.** README §2 decisions (local-finiteness `hμ`, `ℝ≥0∞` conventions, no axioms, file
   rules, uniform constants).
7. **NOTEBOOK candidates.** Re-check each against the PDF render; add any you find.

## Output

Write `reviews/rvN_<modules>.md` (N given in your task) with:
- Summary verdict per module: OK / minor fixes / major fixes.
- Numbered findings, each with: declaration (file:line), severity (**blocker**: false or unprovable statement,
  wrong interface; **major**: missing/incorrect proof step, unfaithful statement; **minor**: style, naming,
  doc), the problem, a concrete counterexample or reason, and a proposed fix (exact new statement if needed).
- NOTEBOOK candidates confirmed / rejected / new.

Do not edit Lean files or module docs. Commit only your review file on your branch (worktree given in your
task), with the attribution lines of `GUIDE_blueprint.md`. Final message: the verdicts and the list of
blockers and majors (one line each).
