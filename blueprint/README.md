# Blueprint: Bruna – Ortega-Cerdà, *On L^p-solutions of the Laplace equation and zeros of holomorphic functions* (1997)

**Source.** J. Bruna and J. Ortega-Cerdà, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **24** (1997), no. 3,
571–591, MR1612330.
- **Authoritative source** (gitignored): the printed version `literature/ASNSP_1997_4_24_3_571_0.pdf`
  (Numdam scan, 22 PDF pages; PDF page 1 is the Numdam cover, **PDF page N = journal page 569 + N**).
  Page references `[p. 576]` are to the journal pagination.
- The authors' TeX file `literature/brunadef2.tex` (AMS-TeX, `amsppt`) is the base of the corrected
  version in `fixed/`. **Where the TeX and the printed version differ, the printed version wins.**
  The differences are listed in `fixed/SOURCE_DIFFERENCES.md` (local, items `B-xx`).
- The OCR text layer of the PDF loses every formula. **Check every formula against a render of the PDF**
  (Read tool with `pages: "N"`).

**Lean project.** Library `BrunaOrtegaCerda`, namespace `BrOC`, Lean v4.37.0-rc2, Mathlib `a7bad5ae` (until December 2026: v4.36.0).
- `BrunaOrtegaCerda/Defs.lean`: statement-level definitions (imports only Mathlib; copied into the
  comparator challenge). **Read it first.**
- `OrtegaCerdaMultipliers/`: vendored 2D potential theory of the companion projects (namespace `OC`,
  `VENDORED.md`): `∫ log‖z−ζ‖ Δχ = 2πχ(ζ)`, Weyl's lemma for `Δ` in the plane, local potentials and bump
  kernels, `LogModulus` (a function harmonic off a discrete set with logarithmic singularities is `log‖h‖`,
  also on the disc), polar coordinates, disc and hyperbolic geometry, the Schur test (`OC.schur_test`).
- Companion projects (same author and toolchain, at `../`): `../MR2006561` (namespace `MMO`), `../MR1949832`
  (`OC`), `../MR1340337` (`BOC`), `../MR1682065` (`OCS`), `../MR1655834`, `../MR1923965`. Before proving
  something from scratch, `grep -rn` their `*.lean` files. Reuse by importing the vendored `OC` files, or by
  copying a lemma with a provenance line ("copied from `../MR2006561/…`, commit …, namespace `MMO` → `BrOC`").

## 0. Workflow and status

**Status (2026-12-25): complete for the scope of §1.** All modules M00–M18 are proved: 57 Lean files
(30,752 lines) in `BrunaOrtegaCerda/` plus the vendored `OrtegaCerdaMultipliers/` subset (20 files, 9,026 lines).
There is no `sorry`, `axiom` or `native_decide`, and the build is warning-free (no linter suppressed). The
33 main statements (§3, "Main results") depend only on `propext`, `Classical.choice` and `Quot.sound`. `lake
comparator` accepts them against `BrOCChallenge.lean` (`comparator/README.md`, `comparator/last_run.log`). The
statements were frozen at the tag `scaffold-reviewed` after the reviews `reviews/rv1`–`rv9`. The only changes since
are the approved ones listed in `scripts/check_statements.py` (NOTEBOOK I-01–I-08), all to helper lemmas; no main
statement changed. Module M18 (Theorem 3.5 for bounded `C²` domains) was added in December 2026, with its own reviews
`rv10` (plan) and `rv11` (code). The implementation added `Section35Kernel.lean`, split off `Section35.lean` for the 1500-line
limit. The final quality pass (`QUALITY_PASS.md`) moved some shared helpers between files (§3, note after the table).
The code is authoritative where it differs from a module doc.

1. Blueprint: one Markdown file per module (`Mxx_*.md`) with (i) a proof more detailed than the paper's,
   (ii) the Lean statements, copied verbatim from the scaffold, (iii) explicit dependencies (Lean names of
   other modules, Mathlib lemmas).
2. Scaffold: every statement compiles, proofs `sorry` (`BrunaOrtegaCerda/**`).
3. Independent agent review of the blueprint and of every statement (`reviews/`): faithful to the printed
   paper, true, proof complete.
4. Freeze the statements (`scripts/check_statements.py`, git tag `scaffold-reviewed`).
5. Implementation in git worktrees (`scripts/new_worktree.sh`).
6. `comparator` check of the main results against the self-contained `BrOCChallenge.lean`.
7. `formalization.yaml`, `NOTEBOOK.md`, corrected TeX in `fixed/` (only its PDF is committed).

Every mistake, gap, clarification or simplification found in the source goes to `NOTEBOOK.md` (entry types:
E erratum, G gap, T typo, S simplification, D formalization divergence), with the printed form, the TeX lines,
the correction and who checked it.

## 1. Scope (decided with the author, 2026-11-25)

- §§2–3 in **general dimension** `n = finrank ℝ E ≥ 2` (Theorem 2.1 for `0 < α < n`).
- Theorem 3.1, Lemma 3.2, Theorems 3.3, 3.4 for bounded **`C²` domains** (`IsC2Domain`; the paper says "smooth").
- Theorem 3.5 (`p = ∞`) for the unit ball of `E`, all `n ≥ 2` (M10), and, since December 2026, for bounded **`C²` domains**
  (M18), without the Green-function and Poisson-kernel estimates cited from [Swe].
- Theorem 4.4: (a)⟺(b) for `1 ≤ p < ∞`, (e)⇒(a) for `1 ≤ p < ∞`, (a)⇒(e) for `1 < p < ∞`, (a)⇒(c). (c)⇒(a) [Lue1] and (d)
  (Schatten classes, [Lue2], [Zhu]) are cited results, not formalized. **Theorem 4.4 is false as printed**
  (`fixed/SOURCE_DIFFERENCES.md` §4, E-02): (d) fails for `ν = dA` (`T_ν = π·Id` is not compact, while (a), (b),
  (c), (e) hold; the Schatten criterion needs the invariant measure `dA/(1−|z|²)²`), and (e) fails for `p = 1`
  ((a) at `p = 1` says `ν(𝔻) < ∞`, while `‖ν̃‖₁ ≃ ∫ (1 + log(1/(1−|w|))) dν(w)`, NOTEBOOK N-54). The `p = 1`
  counterexample to (a)⇒(e) is formalized (M14, `theorem4_4_e_one_counterexample`).
- Everything else in §§2–5, including the unnumbered claims of the text, is in scope.

## 2. Global design decisions (binding for every module)

1. **Ambient space.** §§2–3: `{E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   [MeasurableSpace E] [BorelSpace E]`, `n = finrank ℝ E`, Lebesgue measure `volume` (the inner-product
   one; for `E = ℂ` it is Mathlib's `volume` on `ℂ`, so the general results apply verbatim to the disc).
   §§4–5: `ℂ`, `disc = ball 0 1`.
2. **Laplacian.** Mathlib's `Δ` (`open scoped Laplacian`), the standard `∑ ∂²ᵢ`; `Δ log‖z‖ = 2πδ₀`.
   The kernel `K` of (4) is defined with `1/4π` (`BrOC.discKernel`): with the standard Laplacian the
   printed `1/2π` is twice the solution operator (checked: `Δ_z G = K_printed / 2` for the biharmonic Green
   function `G` of Lemma 4.3, and `v = |z|²` violates the printed decomposition at `0`). NOTEBOOK entry.
3. **`Δu = μ` is distributional** (`IsWeakLaplacian Ω u μ`: `u ∈ L¹_loc(Ω)` and `∫ u ΔΦ = ∫ Φ dμ` for all
   test functions `Φ ∈ C_c^∞(Ω)`). "There is a subharmonic `u ∈ L^p(Ω)` with `Δu = μ`" is formalized as
   `∃ u, MemLp u p (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ`: since `μ ≥ 0`, such `u` has a subharmonic
   representative and `L^p` does not see null sets (NOTEBOOK D-entry). Pointwise values of `u` are never used.
4. **Measures** are `μ : Measure E`; "a positive measure on `Ω`" is formalized by the local finiteness
   hypothesis `hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞` (needed: `IsWeakLaplacian Ω 0 (∞ • δ_a)` holds by the
   Bochner convention). Mass outside `Ω` is invisible to every statement, so `μ Ωᶜ = 0` is not assumed
   (decision of 2026-11-26; `IsRadonOn` remains available in `Basic.lean` but statements use `hμ`).
5. **`ℝ≥0∞`** for maximal functions, potentials, counts and sums. For `f : E → ℝ≥0∞`, "`f ∈ L^p(Ω)`" is
   `∫⁻ x in Ω, f x ^ p < ∞` with `p : ℝ`, `1 ≤ p`. Real functions use `MemLp _ (ENNReal.ofReal p)`
   (statements at a fixed `p = 2` may use the literal `2`).
   Constants are `C : ℝ` (with `0 < C` or `0 ≤ C` when needed) and are uniform: `∃ C, ∀ …`.
   `edist x y ^ (2 - n)` (ENNReal power) is `∞` at `y = x` when `n > 2` and `1` when `n = 2`.
6. **Domains.** `IsC2Domain Ω`: bounded, `Ω = {ρ < 0}` for a `C²` function `ρ` with `∇ρ ≠ 0` on `{ρ = 0}`.
   Internally (M05) this gives uniform interior and exterior ball conditions, the reflected point
   `z = 2p(x) − x` with `dist(z, Ω) ≥ δ(x)`, and the boundary estimate `∫_{B(x,r)∩Ω} δ^{−s} ≲ r^{n−s}`.
   `δ = bdist Ω = infDist · Ωᶜ`.
7. **Proof routes that avoid machinery not in Mathlib** (each is a NOTEBOOK S- or D-entry):
   - (a)⇒(b) of Theorem 3.1 (§3.3) and the necessity parts of Theorem 3.5 use **radial test functions**
     `ψ_{r,R}(x − y)` with `Δψ_{r,R} = η_R − η_r` (radial mollifiers), built by solving the radial ODE; this
     gives the mollified Green identity `u * η_R − u * η_r = ∫ ψ_{r,R}(· − y) dμ(y)` and, letting `r → 0`
     (Lebesgue differentiation, Mathlib's `ContDiffBump` convolution lemmas), the paper's mean-value
     inequality almost everywhere. No pointwise Green decomposition of subharmonic functions.
   - The fundamental solution `Γ` (`Γ(x) = −c|x|^{2−n}`, `n ≥ 3`; `c log|x|`, `n = 2`) and
     `Φ(x) = ∫ Γ(x − y) ΔΦ(y) dy` (Φ ∈ `C²_c`) are obtained from radial regularizations `Γ_ε` with
     `ΔΓ_ε = η_ε`, by integration by parts (`integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable`)
     and `ε → 0`.
   - Theorems 3.3 and 3.4 use one explicit kernel `k(x, y) = Γ(x − y) − h_x(y)`, `h_x` the second-order Taylor
     polynomial of `Γ(· − y)` at the reflected point `z(x)` evaluated at `x` (the paper's §3.4), with
     (the correction is used only where `δ(x) ≤ R₁`: `k(x,y) = Γ(x−y) − 1_{δ(x) ≤ R₁} h_x(y)`)
     `|k(x,y)| ≲ δ(x)³|x−y|^{−n−1}` for `|x − y| ≥ 3δ(x)` and `≲ |x−y|^{2−n}` (resp. `1 + log(3δ(x)/|x−y|)`)
     otherwise. Theorem 3.4 follows from a **Schur test with weights `δ^{−a}`** (no Calderón–Zygmund theory,
     no Hardy inequality in tubular coordinates).
   - The **duality arguments** of §3.4–3.5 (Hahn–Banach, Riesz representation, "σ must be absolutely
     continuous") are replaced by the **explicit solution operators** `S f(y) = ∫ k(x, y) f(x) dx` and
     `S μ(y) = ∫ k(x, y) dμ(x)`, which solve `ΔSf = f`, `ΔSμ = μ` weakly by Fubini and the representation
     formula, with the norm bounds dual to Theorems 3.3, 3.4.
   - The approximate solution of §3.5 uses a cutoff at scale `τδ(y)` (depending on the integration variable
     `y`) instead of `τδ(x)`, so that no derivative of `δ` is needed (δ is only Lipschitz), and for `n = 2` the
     kernel `log(|x − y|/(τδ(y)))`, which differs from `log|x − y|` by a function constant in `x` (this replaces
     the paper's correction `H(x, y)`).
   - Theorem 2.1 and Lemma 3.2: the cited result of [CMS, §6] is **proved** here in the form needed: the
     Hardy–Littlewood maximal theorem on `E` (Vitali covering, Mathlib), the tent estimate
     `ν(T̂(O)) ≤ 5ⁿ ∫_O C(ν)` (Vitali), the embedding `∫ F dν ≲ ∫ C(ν) · N F`, and duality.
   - Theorem 3.5 for the unit ball: explicit Green function (Kelvin reflection).
   - Theorem 3.5 for `C²` domains (M18): the kernel `Γ(x − y) − Γ(z(x) − y)` (`z(x)` the reflected point) instead of the Green
     function, and test functions made from the defining function.
8. **Statement style.** Hypotheses minimal (the linter flags unused ones and they cannot be removed after the
   freeze without approval); no `axiom`, no `native_decide`, no `set_option … false` for linters; external
   results not in Mathlib must be proved (or listed in §4), never assumed. Prefer `ℝ≥0∞` and `lintegral` in
   statements; avoid `ENNReal` subtraction.
9. **Files.** Every Lean file starts with the copyright header of `Defs.lean` and a module docstring; at most
   1500 lines per file. `Defs.lean` must be a `module`. Other files may be modules (`module`, `public import`,
   `@[expose] public noncomputable section`) or plain files, but **a module can only import modules**: a file that
   imports a plain file (e.g. most of the vendored `OrtegaCerdaMultipliers/`) must be plain. The root
   `BrunaOrtegaCerda.lean` is a plain file importing everything.

## 3. Modules

| # | Doc | Lean files (under `BrunaOrtegaCerda/`) | Content | Paper |
|---|---|---|---|---|
| M00 | `M00_Defs.md` | `Defs.lean`, `Basic.lean` | definitions; sanity lemmas (`bdist` of the disc and ball, `IsC2Domain` of balls, measurability); main statements list; shared helpers (monotonicity in `λ`, `sigmaFinite_restrict`, and, after the quality pass, the power-mean inequality, `lintegral_Ioo_rpow`, `lintegral_Ioi_rpow`, `exists_subset_closedBall_of_subset_disc`) | — |
| M01 | `M01_Fundamental.md` | `Foundations/Calculus.lean`, `Foundations/Radial.lean`, `Foundations/Mollifier.lean`, `Foundations/Fundamental.lean` | radial functions on `E` (Laplacian, polar integrals `∫ f(‖x‖)`), radial mollifiers, fundamental solution `Γ`, derivative bounds of `Γ` up to order 3, Green's symmetric identity for `C²_c`, representation `Φ = Γ * ΔΦ` | — |
| M02 | `M02_WeakLaplacian.md` | `WeakLaplacian.lean`, `MeanValue.lean` | API of `IsWeakLaplacian` (restriction, linearity, mollification `Δ(u * η) = μ * η`), radial test functions `ψ_{r,R}`, the a.e. mean-value inequality; Weyl's lemma on `E` (weakly harmonic `L¹_loc` ⇒ smooth harmonic a.e.) | §§2, 3.3 |
| M03 | `M03_Maximal.md` | `Harmonic/LayerCake.lean`, `Harmonic/Maximal.lean`, `Harmonic/Tent.lean` | layer cake and `L^p` duality in `ℝ≥0∞`; Hardy–Littlewood maximal theorem in `L^q(E)`, `q > 1`; tents, `C(ν)`, nontangential maximal function, Carleson embedding; `L^p` duality for `ℝ≥0∞` functions | [CMS §6] |
| M04 | `M04_Theorem21.md` | `Theorem21.lean`, `Lemma32.lean` | Theorem 2.1, Lemma 3.2 | pp. 573–575 |
| M05 | `M05_Domains.md` | `Domain/Distance.lean`, `Domain/Balls.lean`, `Domain/Boundary.lean`, `Domain/Covering.lean` | `C²` domain ⇒ uniform interior/exterior balls; `δ` (1-Lipschitz, comparability on `B(x, τδ(x))`), reflected point; `∫_{B(x,r)∩Ω} δ^{−s} ≲ r^{n−s}`; Besicovitch families of balls `B(x, τδ(x))` and bounded overlap of `B(x, 3τδ(x))` | pp. 575–576 |
| M06 | `M06_Section32.md` | `Section32.lean` | §3.2: (b)⇒(c); (b)⟺(c)⟺(d) for `p = 1`; (c)⇒(b) via Lemma 3.2 and Besicovitch | pp. 575–576 |
| M07 | `M07_Section33.md` | `Section33.lean` | §3.3: (a)⇒(b) for every `λ ∈ (0, 1)` | pp. 576–577 |
| M08 | `M08_Kernel.md` | `Kernel.lean`, `Theorem33.lean`, `Theorem34.lean` | the kernel `k(x, y)`, Theorem 3.3, Theorem 3.4 (weighted Schur), solution operators `S f`, `S μ` | pp. 577–580 |
| M09 | `M09_Section35.md` | `Section35Kernel.lean`, `Section35.lean`, `Theorem31.lean` | §3.4 (d)⇒(a) for `p = 1`; §3.5 approximate solution, `R(μ)`, `Ψ`, (b)⇒(a) for `1 ≤ p < ∞` (the paper: `p > 1`); Theorem 3.1 assembled (TFAE incl. independence of `λ`); the remark after Theorem 3.4 (`n = 2`) | pp. 577–580 |
| M10 | `M10_Theorem35.md` | `Ball/Green.lean`, `Ball/Carleson.lean`, `Ball/Potential.lean`, `Ball/Necessity.lean`, `Theorem35.lean` | Theorem 3.5 for the unit ball of `E` | pp. 580–581 |
| M11 | `M11_Section2.md` | `Section2.lean`, `Section2Maximal.lean` | the claims of §2 before Theorem 2.1: no nonzero subharmonic `L^p` functions on `ℝ²`; on `ℝⁿ` (`n ≥ 3`) they are Newtonian potentials of `μ`, and `p > n/(n − 2)` unless `μ = 0` | pp. 572–573 |
| M12 | `M12_DiscKernels.md` | `Disc/Calculus.lean`, `Disc/Kernel.lean`, `Disc/Projection.lean`, `Disc/Flat.lean`, `Disc/RegKernel.lean`, `Disc/Decomposition.lean` | §4.1: estimate (5), Forelli–Rudin integrals, Lemma 4.1, `ℙ` bounded on `L^p`, `v = ℙ[v] + 𝕂[Δv]` for `v ∈ L¹(𝔻)` with `Δv ≥ 0`, `𝕂[μ]` solves `Δ = μ`, minimal `L²` norm, "solution in `L^p` iff `𝕂[μ] ∈ L^p`" | pp. 581–583 |
| M13 | `M13_Section42.md` | `Disc/Theorem42.lean`, `Disc/Biharmonic.lean`, `Disc/Energy.lean` | Theorem 4.2; Lemma 4.3 (biharmonic Green function), `H ≃ …`, the `L²` energy criterion | pp. 582–584 |
| M14 | `M14_Theorem44.md` | `Disc/Theorem44.lean`, `Disc/Dyadic.lean` | Theorem 4.4 in corrected form ((a)⟺(b), (e)⇒(a), (a)⇒(e) for `p > 1`, (a)⇒(c)) and the counterexample to (a)⇒(e) at `p = 1`; §4.4 dyadic form of `μ*_λ ∈ L^p` | pp. 584–585 |
| M15 | `M15_Theorem51.md` | `Zeros/Jensen.lean`, `Zeros/Classes.lean`, `Zeros/LogModulus.lean`, `Zeros/Hardy.lean`, `Zeros/Theorem51.lean` | §5: classes, inclusions `𝒜_p ⊂ ℬ_p ⊂ 𝒲_p`, `𝒜_1 = 𝒲_1`; `Δ log|f| = 2πΣδ` and its converse on `𝔻`; Theorem 5.1; (6) ⇒ (7) (Jensen) | pp. 585–588 |
| M16 | `M16_Theorem52.md` | `Zeros/Random.lean` | Theorem 5.2 (random zeros); "(7) is the exact condition on the radii" | pp. 588–589 |
| M17 | `M17_Theorem53.md` | `Zeros/Stability.lean`, `Zeros/Theorem53.lean` | §5.3: hyperbolic stability and subsequences for `𝒜_p`; Theorem 5.3 (`ℬ_p`) | pp. 589–590 |
| M18 | `M18_Theorem35Domains.md` | `Domain/Carleson.lean`, `Domain/Reflection.lean`, `Domain/ReflectedKernel.lean`, `Domain/Potential.lean`, `Domain/Necessity.lean`, `Theorem35.lean` | Theorem 3.5 for bounded `C²` domains; (3) ⟺ Carleson | pp. 580–581 |

The table describes the final files (57 under `BrunaOrtegaCerda/`, all imported by the root `BrunaOrtegaCerda.lean`).
Two kinds of change happened after the freeze, and the module docs still give the original locations:
- The implementation split `Section35Kernel.lean` (M09) off `Section35.lean`, for the 1500-line limit. It holds the
  first half of §3.5: the cut-off `unitCut` (since M18 in `Foundations/UnitCut.lean`), the kernels `approxKernel`, `remKernel`, `logKernel`, the localization,
  and the weak identity `ΔK(μ) = μ + R(μ)`.
- The quality pass (`QUALITY_PASS.md`, Q2) moved shared helpers:
  - to `Basic.lean`: `Harmonic.lintegral_Ioo_rpow` and `Harmonic.lintegral_Ioi_rpow` (M03), the power-mean inequality
    `lintegral_rpow_le_measure_mul` (M07) and `exists_subset_closedBall_of_subset_disc`;
  - to `Foundations/Calculus.lean`: `integrable_mul_of_locallyIntegrableOn` (M02);
  - to `Section32.lean`: the general `lintegral_ball_edist_rpow_two_sub`;
  - to `Disc/RegKernel.lean`: `Disc.integrableOn_mul_harmonicBergmanKernel`.

The module-level graph below is unchanged by these moves. M18 moved the general Carleson lemmas of M10 to
`Domain/Carleson.lean`, so M10 imports M18 for them and the last step of M18 (`Theorem35.lean`) imports M10.

### Dependency graph (direct imports)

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
M10 ◄─ M00 M02 M05 M18
M11 ◄─ M00 M02 M04
M12 ◄─ M00 M01 M02 OC
M13 ◄─ M00 M12 OC
M14 ◄─ M00 M09 M13 OC
M15 ◄─ M00 M02 M09 M12 M14 OC
M16 ◄─ M15
M17 ◄─ M12 M14 M15 OC
M18 ◄─ M00 M01 M02 M05 M08 M10
```

### Main results (`comparator/statements.lean`)

| Paper | Lean |
|---|---|
| Theorem 2.1 | `BrOC.theorem2_1` |
| §2 claims | `BrOC.subharmonic_Lp_plane`, `BrOC.subharmonic_Lp_newtonian`, `BrOC.subharmonic_Lp_of_rieszPotential`, `BrOC.exists_subharmonic_Lp_iff`, `BrOC.exists_subharmonic_Linfty_iff`, `BrOC.exists_subharmonic_Linfty_iff_of_eq_two` (M11) |
| Lemma 3.2 | `BrOC.lemma3_2` |
| Theorem 3.1 (`1 ≤ p < ∞`; (a), (b)∃λ, (c)∃λ, (b)∀λ, (c)∀λ) | `BrOC.theorem3_1` |
| Theorem 3.1 (d), `p = 1` | `BrOC.theorem3_1_one` |
| Theorem 3.3, Theorem 3.4 | `BrOC.theorem3_3`, `BrOC.theorem3_4` |
| Remark after Theorem 3.4 (`n = 2`) | `BrOC.remark3_4` |
| Theorem 3.5 (bounded `C²` domains; unit ball) | `BrOC.theorem3_5`, `BrOC.theorem3_5_ball` |
| §3.6 claims ((3) ⟺ Carleson on bounded `C²` domains and on the ball, any μ; (2) necessary on any Ω) | `BrOC.isCarlesonOn_iff_cond3_of_isC2Domain`, `BrOC.isCarlesonOn_iff_cond3`, `BrOC.exists_cond2_of_bounded` |
| Lemma 4.1, Theorem 4.2 | `BrOC.lemma4_1`, `BrOC.theorem4_2` |
| §4.1 decomposition | `BrOC.disc_decomposition` |
| Lemma 4.3 | `BrOC.lemma4_3` |
| Theorem 4.4 (corrected form, §1) | `BrOC.theorem4_4`; counterexample to (a)⇒(e) at `p = 1`: `BrOC.theorem4_4_e_one_counterexample` |
| §4.4 | `BrOC.dyadic_iff` |
| Theorems 5.1, 5.2, 5.3 | `BrOC.theorem5_1_A`, `BrOC.theorem5_1_W`, `BrOC.theorem5_2`, `BrOC.theorem5_3` |
| §5.1 radii claim, §5.3 claims | `BrOC.radialCondition_iff_exists_memA`, `BrOC.radialCondition_iff_exists_memB`, `BrOC.zeroSeq_A_subtype`, `BrOC.zeroSeq_A_hyperbolic` |

## 4. Not formalized / open

The same list, with details, is in NOTEBOOK "Not formalized".
- Theorem 4.4 (c)⇒(a) ([Lue1]) and (d) ([Lue2], [Zhu]) are cited results. (d) is false as printed (NOTEBOOK N-54).
- The `p = 1` remark at the end of §4.1 about `ℙ₀`, `𝕂₀`: the kernels are only described through cited
  estimates ([And], [Pas]); the conclusion is a case of Theorem 3.1 (`p = 1`).
- The remarks citing H. Shapiro ([Sha]), the extensions to measures, distributions and strongly elliptic
  operators mentioned in §1, and the `i∂∂̄u = θ` generalization of [Ort].
- The open problem of describing the zero sequences of `ℬ_p` (p. 588). It is a question, not a claim.

## 5. Pinned main statements (all modules target these exact forms)

```lean
theorem theorem3_1 (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) :
    List.TFAE
      [∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ,
       ∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞,
       ∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞,
       ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞,
       ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞]

theorem theorem3_1_one (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u 1 (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ) ↔
      ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞
```
(Hypotheses may only be dropped, never added, during review.)

```lean
theorem theorem5_1_A {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) :
    (∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a) ↔ DyadicCondition p a

theorem theorem5_1_W {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) :
    (∃ f : ℂ → ℂ, MemW p f ∧ IsZeroSeqOf f a) ↔ RadialCondition p a

theorem theorem5_2 {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω')
    {p : ℝ} (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hfin : ∀ s < 1, {n | r n ≤ s}.Finite) (h7 : RadialCondition p (fun n ↦ (r n : ℂ)))
    (θ : ℕ → Ω' → ℝ) (hind : ProbabilityTheory.iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) :
    ∀ᵐ w ∂P, ∃ f : ℂ → ℂ, MemA p f ∧
      IsZeroSeqOf f (fun n ↦ (r n : ℂ) * Complex.exp (θ n w * Complex.I))

theorem theorem5_3 {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (s : Set ι) :
    (∃ f : ℂ → ℂ, MemB p f ∧ IsZeroSeqOf f a) →
      ∃ g : ℂ → ℂ, MemB p g ∧ IsZeroSeqOf g (fun i : s ↦ a i)
```
(Only `hfin`-type hypotheses that the proof really needs may stay; the reviewers check each one.)

`section33` (M07) has no hypothesis `IsOpen Ω` (unused). `theorem3_5_ball` is pinned as in `Theorem35.lean`.
