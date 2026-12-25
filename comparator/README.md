# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) is a trustworthy judge for Lean proofs; Lean ships it as
`lake comparator`. For every theorem listed in `config.json` it checks that:
1. it is stated in `BrOCSolution` exactly as in `BrOCChallenge`, and every declaration used in the statements
   (here: the definitions of `BrunaOrtegaCerda/Defs.lean`) coincides;
2. it uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`;
3. it is accepted by the Lean kernel.

## Files

| File | Role |
|---|---|
| `../BrOCChallenge.lean` | **The self-contained file with the main results.** It imports only `Mathlib`, contains every definition used in the statements (a verbatim copy of `BrunaOrtegaCerda/Defs.lean`), and states the 33 main theorems with `sorry`. Generated, do not edit. |
| `statements.lean` | The main-theorem statements: docstring, name, binders and statement copied verbatim from the project, proof `by sorry`. The `section`/`variable` lines (the ambient space `E` of §§2–3, the domain `Ω` of Theorems 3.3 and 3.4) and `open scoped ComplexConjugate` (`conj` in §§4–5) reproduce the context of the project files, so that the binders elaborate as there. |
| `../scripts/make_challenge.py` | Regenerates `BrOCChallenge.lean` and `config.json` from `Defs.lean` and `statements.lean`. It first checks that every docstring + statement of `statements.lean` occurs verbatim in exactly one file of `BrunaOrtegaCerda/`. |
| `../BrOCSolution.lean` | `import BrunaOrtegaCerda`: the project proves the theorems with the same names (namespace `BrOC`). |
| `config.json` | The comparator configuration (33 theorems). |
| `last_run.log` | The log of the last run. |

Every notion used by a main statement is defined in `Defs.lean` (`IsWeakLaplacian`, `IsTestFunction`, `bdist`,
`IsC2Domain`, `rieszPotential`, `fracMaximal`, `localMaximal`, `localPotential`, `IsCarlesonOn`, `disc`, `discKernel`,
`discSolution`, `harmonicBergmanKernel`, `harmonicProj`, `berezin`, `arg02pi`, `dyadicRegion`, `dyadicAnnulus`,
`MemA`, `MemB`, `MemW`, `IsZeroSeqOf`, `dyadicCount`, `annulusCount`, `DyadicCondition`, `RadialCondition`).
Other notions are written out in the statements rather than named: the Newtonian constant
`c_n = ((n − 2) n |B(0, 1)|)⁻¹` in the §2 claims (the project's `newtonConst`, in `Section2.lean`, is not used by
them), condition (2) in `theorem3_5`, `theorem3_5_ball` and `exists_cond2_of_bounded`, condition (3) in
`isCarlesonOn_iff_cond3_of_isC2Domain` and `isCarlesonOn_iff_cond3`,
the pseudo-hyperbolic distance in `zeroSeq_A_hyperbolic`.

## The 33 theorems

Page numbers are those of the printed paper (Ann. Scuola Norm. Sup. Pisa **24** (1997), 571–591).

| Name | Paper |
|---|---|
| `BrOC.theorem2_1` | Theorem 2.1 (p. 573): `T_α μ ∈ L^p(E)` ⟺ `μ*_α ∈ L^p(E)`, `1 < p < ∞`, `0 < α < n` |
| `BrOC.subharmonic_Lp_plane` | §2, p. 573: no nonzero subharmonic `u ∈ L^p(ℝ²)`, `1 ≤ p < ∞` |
| `BrOC.subharmonic_Lp_newtonian` | §2, p. 573: for `n ≥ 3` a subharmonic `u ∈ L^p` is the Newtonian potential of `Δu`, `T₂μ ∈ L^p`, and `p > n/(n − 2)` unless `μ = 0` |
| `BrOC.subharmonic_Lp_of_rieszPotential` | §2, p. 573: conversely, `T₂μ ∈ L^p` ⇒ `u = −c_n T₂μ ∈ L^p` solves `Δu = μ` |
| `BrOC.exists_subharmonic_Lp_iff` | §2, p. 573: for `n ≥ 3`, a subharmonic `L^p` solution of `Δu = μ` exists iff `T₂μ ∈ L^p` |
| `BrOC.exists_subharmonic_Linfty_iff` | §2, `p = ∞`, `n ≥ 3` (announced on p. 571): a bounded solution exists iff `T₂μ` is bounded a.e. |
| `BrOC.exists_subharmonic_Linfty_iff_of_eq_two` | §2, `p = ∞`, `n = 2`: a bounded solution exists iff `μ = 0` |
| `BrOC.lemma3_2` | Lemma 3.2 (p. 575), any centre `a` |
| `BrOC.theorem3_1` | Theorem 3.1 (p. 574), `1 ≤ p < ∞`, bounded `C²` domains: (a), (b) for some `λ`, (c) for some `λ`, (b) for all `λ`, (c) for all `λ` are equivalent |
| `BrOC.theorem3_1_one` | Theorem 3.1 (p. 574), `p = 1`: (a) ⟺ (d) `∫ δ² dμ < ∞` |
| `BrOC.theorem3_3` | Theorem 3.3 (p. 577): `|Φ(x)| ≤ C δ(x)² ‖ΔΦ‖_∞` |
| `BrOC.theorem3_4` | Theorem 3.4 (p. 580): `∫_Ω |Φ|^q δ^{−2q} ≤ M ∫_Ω |ΔΦ|^q`, `1 < q < ∞` |
| `BrOC.remark3_4` | Remark after Theorem 3.4 (p. 581), `n = 2`: (b) ⟺ `∫_Ω μ(B(x, λδ(x)))^{p−1} δ(x)² dμ(x) < ∞` |
| `BrOC.theorem3_5` | Theorem 3.5 (pp. 580–581) for bounded `C²` domains: a bounded solution exists iff `δ dμ` is Carleson and (2) holds |
| `BrOC.theorem3_5_ball` | Theorem 3.5 (pp. 580–581) for the unit ball of `E`: a bounded solution exists iff `δ dμ` is Carleson and (2) holds |
| `BrOC.isCarlesonOn_iff_cond3_of_isC2Domain` | §3.6: on a bounded `C²` domain, condition (3) ⟺ `δ dμ` is a Carleson measure (any `μ`) |
| `BrOC.isCarlesonOn_iff_cond3` | §3.6: on the unit ball, condition (3) ⟺ `δ dμ` is a Carleson measure (any `μ`) |
| `BrOC.exists_cond2_of_bounded` | §3.6: condition (2) is necessary for a bounded solution on any `Ω` |
| `BrOC.lemma4_1` | Lemma 4.1 (p. 582): the kernel `|1 − z ζ̄|⁻²` is bounded on `L^p(𝔻)`, `1 < p < ∞` |
| `BrOC.disc_decomposition` | §4.1 (p. 582): `v = ℙ[v] + 𝕂[Δv]` for subharmonic `v ∈ L¹(𝔻)` |
| `BrOC.theorem4_2` | Theorem 4.2 (p. 583): `μ*_λ ∈ L^p(𝔻)` ⇒ `𝕂[μ] ∈ L^p(𝔻)` and `Δ𝕂[μ] = μ` |
| `BrOC.lemma4_3` | Lemma 4.3 (p. 584): `∫_𝔻 K(z, ζ) K(z, η) dA(z)` is the biharmonic Green function |
| `BrOC.theorem4_4` | Theorem 4.4 (p. 585), corrected form: (a) for some/all `λ` ⟺ (b); (e) ⇒ (a); (a) ⇒ (e) for `p > 1`; (a) ⇒ (c) |
| `BrOC.theorem4_4_e_one_counterexample` | Theorem 4.4 as printed is false at `p = 1`: a finite `ν` with (a), (b), (c) and `ν̃ ∉ L¹(𝔻)` |
| `BrOC.dyadic_iff` | §4.4 (p. 585): `μ*_λ ∈ L^p(𝔻)` ⟺ `∑_k 2^{−2k} ∑_j μ(T_{kj})^p < ∞` |
| `BrOC.theorem5_1_A` | Theorem 5.1 (p. 586): zero sequences of `𝒜_p(𝔻)` ⟺ (6) |
| `BrOC.theorem5_1_W` | Theorem 5.1 (p. 586): zero sequences of `𝒲_p(𝔻)` ⟺ (7) |
| `BrOC.theorem5_2` | Theorem 5.2 (p. 588): random zeros `r_n e^{iθ_n}` with (7) are a.s. zero sequences of `𝒜_p(𝔻)` |
| `BrOC.theorem5_3` | Theorem 5.3 (p. 589): subsequences of zero sequences of `ℬ_p(𝔻)` |
| `BrOC.radialCondition_iff_exists_memA` | p. 588: (7) is the exact condition on the radii for `𝒜_p` |
| `BrOC.radialCondition_iff_exists_memB` | p. 588: (7) is the exact condition on the radii for `ℬ_p` |
| `BrOC.zeroSeq_A_subtype` | §5.3 (p. 589): subsequences of zero sequences of `𝒜_p(𝔻)` |
| `BrOC.zeroSeq_A_hyperbolic` | §5.3 (p. 589): hyperbolic stability of the zero sequences of `𝒜_p(𝔻)` |

Not included (not formalized, `blueprint/README.md` §4): Theorem 4.4 (c) ⇒ (a) and (d) (cited results; (d) is false as printed), the `p = 1` remark about `ℙ₀`, `𝕂₀` at the end of
§4.1, and the remarks and extensions listed there.

## How to run

From the repository root:

```sh
lake exe cache get                     # prebuilt Mathlib
python3 scripts/make_challenge.py      # (re)generate BrOCChallenge.lean and comparator/config.json
lake build BrOCChallenge BrOCSolution  # optional: warms the cache
COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config.json
```

`lake comparator` builds and exports `BrOCChallenge` and `BrOCSolution` inside a `bwrap` sandbox (bubblewrap must be
installed) and runs the Lean kernel on the export. `.lake/packages` is a symlink to a shared prebuilt Mathlib outside
the project, which would dangle inside the sandbox; `scripts/bwrap-pkgs` is a wrapper for `bwrap` that adds a
read-only bind of the symlink target. Without such a symlink, plain `lake comparator --config comparator/config.json`
suffices.

**Result (2026-12-25, Lean v4.37.0-rc2, Mathlib `a7bad5ae`): all 33 theorems accepted**, in one run. The statement
comparison passes for all of them and for every `Defs.lean` definition they use. The axioms are `propext`, `Quot.sound` and
`Classical.choice`, and the Lean kernel accepts the solution. `last_run.log` is the run on the final files. (The 31 theorems of
November 2026 were accepted in the same way with Lean v4.36.0.) It ends with:

```
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```
