# Vendored files

These files are a copy of a subset of the library `OrtegaCerdaMultipliers` (namespace `OC`) as it
stands in the companion project

> N. Marco, X. Massaneda, J. Ortega-Cerdà, *Interpolating and sampling sequences for entire
> functions*, GAFA 13 (2003) — formalization at `github.com/joaquimortega/MR2006561`, commit
> `9090708` (directory `OrtegaCerdaMultipliers/`),

which is itself a linted port to Lean/Mathlib v4.36.0 of the library of

> J. Ortega-Cerdà, *Multipliers and weighted ∂̄-estimates*, Rev. Mat. Iberoamericana 18 (2002),
> 355–377 — formalization at `github.com/joaquimortega/MR1949832` (same author, Apache-2.0).

The copy is verbatim (no change). It is the import closure of the files used here:

| File | Content used here |
|---|---|
| `Potential/*` | `∫ log‖z−ζ‖ Δχ = 2πχ(ζ)`, Weyl's lemma for `Δ` in the plane, local potentials, radial bump kernels |
| `LogModulus*.lean` | a function harmonic off a discrete set with logarithmic singularities is `log‖h‖` (disc version) |
| `ModelKernels.lean` | the Schur test (`OC.schur_test`, `OC.schur_test_le_max`) |
| `Foundations/*` | Wirtinger calculus, polar coordinates, Pompeiu, Weyl's lemma for `∂̄`, disc and hyperbolic geometry |
| `Defs.lean` | statement-level definitions of the companion project (`OC.dbar`, `OC.hypDist`, …) |
