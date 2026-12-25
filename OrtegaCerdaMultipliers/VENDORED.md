# Vendored files

## Current version: Lean v4.37.0-rc2 (2026-12-25)

The files are now unchanged copies of those of https://github.com/joaquimortega/MR2714969 (commit `d3f1e19`), whose
`VENDORED.md` gives their history: they are the files of https://github.com/joaquimortega/MR2439653 (commit `d15366b`, which took
them from MR1949832, commit `dfa122b`) and, for `Foundations/LocalEstimates`, `Foundations/Weyl` and
`Potential/GlobalKernels`, of https://github.com/joaquimortega/MR1340337 (commit `2d0a020`). There `ModelKernels.lean` is
divided in two, so `ModelKernelsBase.lean` is new here. Some auxiliary statements lost hypotheses that their proofs do not use.

## First version (Lean v4.36.0)

These files are a copy of a subset of the library `OrtegaCerdaMultipliers` (namespace `OC`) as it
stands in the companion project

> N. Marco, X. Massaneda, J. Ortega-Cerdà, *Interpolating and sampling sequences for entire
> functions*, GAFA 13 (2003) — formalization at `github.com/joaquimortega/MR2006561`, commit
> `9090708` (directory `OrtegaCerdaMultipliers/`),

which is itself a linted port to Lean/Mathlib v4.36.0 of the library of

> J. Ortega-Cerdà, *Multipliers and weighted ∂̄-estimates*, Rev. Mat. Iberoamericana 18 (2002),
> 355–377 — formalization at `github.com/joaquimortega/MR1949832` (same author, Apache-2.0).

That copy was verbatim (no change). It is the import closure of the files used here:

| File | Content used here |
|---|---|
| `Potential/*` | `∫ log‖z−ζ‖ Δχ = 2πχ(ζ)`, Weyl's lemma for `Δ` in the plane, local potentials, radial bump kernels |
| `LogModulus*.lean` | a function harmonic off a discrete set with logarithmic singularities is `log‖h‖` (disc version) |
| `ModelKernels.lean` | the Schur test (`OC.schur_test`, `OC.schur_test_le_max`) |
| `Foundations/*` | Wirtinger calculus, polar coordinates, Pompeiu, Weyl's lemma for `∂̄`, disc and hyperbolic geometry |
| `Defs.lean` | statement-level definitions of the companion project (`OC.dbar`, `OC.hypDist`, …) |
