# Guide for blueprint authors (one agent per group of modules)

You write, for each module assigned to you, (1) a blueprint document `blueprint/Mxx_Name.md` and (2) a Lean
scaffold (all statements, proofs `sorry`) that compiles. Implementation agents (cheaper models) will later
prove every `sorry` from your document alone, so the document must be **complete and detailed**: every step,
every estimate with its constant, every case distinction, every Mathlib lemma you expect to use.

Read first: `blueprint/README.md` (design, binding), `BrunaOrtegaCerda/Defs.lean` (definitions), the paper
pages of your modules — **renders of the printed PDF** `literature/ASNSP_1997_4_24_3_571_0.pdf` (Read tool,
`pages: "N"`, PDF page N = journal page 569 + N; the printed version is authoritative) and the TeX
`literature/brunadef2.tex` — and `fixed/SOURCE_DIFFERENCES.md` if present.

## Where you work

You work in your own git worktree (given in your task); run every command there. Commit your work on your
branch there (`git add <your files>`; `git commit`), with the message ending in the two attribution lines

    Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
    Claude-Session: https://claude.ai/code/session_01EGoLKxVegoiYS5nvYmAAbF

Do not push. Do not edit files owned by other modules, the root file `BrunaOrtegaCerda.lean`, or the vendored
`OrtegaCerdaMultipliers/`. Only the owner of M00 may edit `BrunaOrtegaCerda/Defs.lean`; everyone else writes
proposed changes in their doc (section "Requests").

Build single files with `lake build BrunaOrtegaCerda.Path.To.File` (module name). The vendored library and
Mathlib are prebuilt. `lake env lean <file>` also works for quick checks.

## The document `Mxx_Name.md`

1. Header: paper pages; **Depends on** (module → Lean names used); **Provides** (Lean names used by others).
2. Overview: what is proved, how it differs from the paper (route changes are NOTEBOOK S/D items).
3. Detailed proofs, numbered, one subsection per Lean declaration (or group), each starting with the Lean
   name. Write the mathematics fully: quantifiers, all constants explicit or with their dependencies, the exact
   Mathlib lemmas (verify names with `grep -rn` in `.lake/packages/mathlib/Mathlib`), measurability and
   integrability side conditions, `ℝ≥0∞` vs `ℝ` conversions. Where the paper says "easy", "clearly", "a
   computation shows", do the computation. Split long proofs into named helper lemmas (≤ ~80 lines of Lean
   each, by your estimate) and state each helper in the scaffold.
4. **Lean statements**: a verbatim copy of your scaffold files' statements (with docstrings).
5. **NOTEBOOK candidates**: every mistake, typo, gap, unclear step, or simplification you found in your pages,
   with journal page, TeX line numbers, printed form, correction, and justification (a counterexample or a
   computation for errors). Classify E/G/T/S/D. Verify each against the PDF render.
6. **Requests**: anything you need from another module that is not in the README's plan, or changes to
   `Defs.lean` you propose (owner of M00 decides).

## The scaffold

- Files as in README §3, header and module docstring as in `Defs.lean`; namespace `BrOC`.
- Every declaration of your document: definitions implemented (not `sorry`), theorems and lemmas with
  `sorry` proofs. Statements must be **true**, **faithful to the printed paper** (or to the corrected form,
  with a NOTEBOOK entry), with **minimal hypotheses** (each hypothesis must be needed by the proof you
  wrote; the unused-variables linter will flag the others and statements are frozen after review).
- Constants uniform: `∃ C, ∀ …` with the dependencies of `C` explicit in the quantifier order.
- Use `Defs.lean` notions in the main statements. Internal notions go into your own files.
- `lake build` of your files must succeed with only `declaration uses 'sorry'` warnings (fix every other
  linter warning by changing the code, never with `set_option`).
- Main theorems (those in README "Main results") use exactly the planned names.

## Final report (your last message)

List: files written; main declarations (name + one line); open issues; NOTEBOOK candidates (one line each);
requests to other modules; whether everything compiles (paste the last lines of the build output).
