# M00 — Statement-level definitions and sanity lemmas

**Paper pages.** All of them, for the notation. This document records:
- every definition of `BrunaOrtegaCerda/Defs.lean` against the printed paper (§1);
- the review of `Defs.lean` and the changes made (§2);
- the list of main statements (§3);
- the proofs of `BrunaOrtegaCerda/Basic.lean` (§4).

**Files.**
- `BrunaOrtegaCerda/Defs.lean`: a `module` importing only Mathlib, copied into `BrOCChallenge.lean`.
- `BrunaOrtegaCerda/Basic.lean`: a `module` importing `Defs`.

**Depends on.** Mathlib only. The general facts on `bdist` and on `IsC2Domain` are **not** in `Basic.lean`; they
are in M05 (`Domain/Distance.lean`, `Domain/Balls.lean`):
- `lipschitzWith_bdist`, `continuous_bdist`, `measurable_bdist`, `bdist_nonneg`;
- `bdist_le_bdist_add_dist`, `bdist_eq_zero_of_notMem`, `bdist_le_dist_of_notMem`;
- `ball_subset_of_le_one`, `bdist_pos_iff`, `bdist_pos`, `bdist_comparable`, `isCompact_setOf_le_bdist`;
- `IsC2Domain.isOpen`, `IsC2Domain.isBounded`, `IsC2Domain.ne_univ`.

Users import both files.

**Provides** (`Basic.lean`).

| Lean name | content | used by |
|---|---|---|
| `closedBall_subset_of_lt_bdist` | `r < δ(x) → B̄(x, r) ⊆ Ω` (any `Ω`) | M02 users: M07, M09, M10 |
| `bdist_ball`, `bdist_ball_zero_one`, `bdist_disc` | `δ(x) = r − \|x − c\|` in `B(c, r)`; `1 − ‖x‖`; `1 − \|z\|` | M10, M12–M17 |
| `isC2Domain_ball`, `isC2Domain_disc` | balls (any radius; empty for `r ≤ 0`) and `𝔻` are `C²` domains | M10, M12–M17 (to apply §3 results on `𝔻`) |
| `ennreal_rpow_le_rpow_of_nonpos` | `x ≤ y → z ≤ 0 → y ^ z ≤ x ^ z` in `ℝ≥0∞` (proved in the scaffold) | M03, M04, M06, M07, M10, M11 (rv4 F1, rv6 F4: one shared copy in a `module`) |
| `sigmaFinite_restrict` | `μ` finite on the compact subsets of an open `Ω` ⇒ `μ\|_Ω` is `σ`-finite | M06, M09, M10 (rv6 F4: replaces M06's and M10's copies) |
| `IsRadonOn` (structure), `IsRadonOn.ae_mem`, `isRadonOn_zero`, `IsRadonOn.add`, `.smul`, `.restrict`, `.measure_closedBall_lt_top`, `.sigmaFinite` | Radon measures on `Ω` | no scaffold statement (the statements use the inline hypothesis `hμ`, README §2.4); kept as API: a caller with `h : IsRadonOn Ω μ` passes `h.lt_top_of_isCompact` |
| `localMaximal_mono`, `localPotential_mono`, `lintegral_localMaximal_rpow_mono`, `lintegral_localPotential_rpow_mono` | monotonicity in `λ` (moved from M06 `Section32.lean`, same names and statements) | M06, M09, M13 |
| `lowerSemicontinuous_lintegral` | Fatou: `x ↦ ∫⁻ f x y dμ(y)` lsc if each `f · y` is lsc | M04, M06, M10 |
| `lowerSemicontinuous_measure_ball` | `x ↦ μ(B(x,r))` lsc, any `μ` | M03, M04, M06 |
| `lowerSemicontinuous_/measurable_rieszPotential`, `…fracMaximal`, `…localMaximal`, `…localPotential` | measurability for an arbitrary measure, with no `SFinite` hypothesis | M04, M06, M07, M09 |

---

## 1. The definitions of `Defs.lean`

Notation: `n = finrank ℝ E`; "p." is the journal page.

| Lean | paper | page | notes |
|---|---|---|---|
| `IsTestFunction Ω Φ` | "test function in `Ω`" | 577, 580 | `C^∞` (`ContDiff ℝ (⊤ : ℕ∞)`, not analytic), compact support, `tsupport Φ ⊆ Ω` |
| `IsWeakLaplacian Ω u μ` | `Δu = μ` | 574 (printed "`Δμ = μ`", E-05) | `u ∈ L¹_loc(Ω)` and `∫ u ΔΦ = ∫ Φ dμ` for test functions. See §2.1 for the pairing caveat. |
| `bdist Ω x` | `δ(x)`, "the distance from `x` to the boundary of `Ω`" | 574 | `infDist x Ωᶜ`. For `x ∈ Ω`, `Ω` open, this equals `dist(x, ∂Ω)`: a closest point of `Ωᶜ` lies on `∂Ω`. Junk: `δ = 0` off `Ω`, and `bdist univ = 0`. |
| `IsC2Domain Ω` | "smooth bounded domain" | 574 | Bounded, `Ω = {ρ < 0}` for a global `C²` function `ρ` with `Dρ ≠ 0` on `{ρ = 0}`. Then `∂Ω = {ρ = 0}`: `∂Ω ⊆ {ρ = 0}` by continuity, and the converse holds because `Dρ ≠ 0` forces `ρ < 0` nearby. `∂Ω` is compact. Connectedness is not required: no proof in §3 uses it. `∅` qualifies (`ρ ≡ 1`). README §1, §2.6. |
| `rieszPotential α μ x` | `T_αμ(x) = ∫ \|x−y\|^{α−n} dμ(y)` | 573 | `ℝ≥0∞`. The integrand is `edist x y ^ (α − n)`, which is `∞` at `y = x` when `α < n`. |
| `fracMaximal α μ x` | `μ*_α(x) = sup_t μ(B(x,t))/\|B(x,t)\|^{1−α/n} = c_n sup_t t^{α−n} μ(B(x,t))` | 573 | The constant `c_n` is dropped. Open balls; the supremum is the same for closed balls (approximate `t` from above). |
| `localMaximal Ω λ μ x` | `μ*_λ(x) = sup_{r ≤ λδ(x)} μ(B(x,r))/r^{n−2}` | 571, 574 | Supremum over `r ∈ (0, λδ(x)]`, open balls. **Comparable** with the closed-ball version after changing `λ` (not equal: the closed-ball term at `r = λδ(x)` is not reached by open balls of radius `≤ λδ(x)`): closed with `λ` ≤ open with any `λ' > λ` ≤ closed with `λ'`. Harmless, since Theorem 3.1 quantifies over `λ` (∃/∀). For `x ∉ Ω` the supremum is empty, so `0`. For `n = 2` it is `μ(B(x, λδ(x)))`. |
| `localPotential Ω λ μ x` | `T_λμ(x) = ∫_{B(x,λδ(x))} \|x−y\|^{2−n} dμ(y)` | 574 | `ℝ≥0∞`. For `n = 2`, `μ(B(x, λδ(x)))`. |
| `IsCarlesonOn Ω ν` | `ν(B(x,r) ∩ Ω) ≤ C r^{n−1}`, `x ∈ ∂Ω`, `r > 0` | 581 | `∃ C : ℝ`; a negative `C` only makes the condition stronger. |
| `disc` | `𝔻` | 572 | `abbrev` for `ball (0 : ℂ) 1`. |
| `discKernel z ζ` | `K(z, ζ)`, (4) | 582 | Coefficient `1/(4π)`, not the printed `1/(2π)` (E-01; README §2.2). The three terms are checked against the render of p. 582. |
| `discSolution μ z` | `𝕂[μ](z) = ∫_𝔻 K(z,ζ) dμ(ζ)` | 582 | Bochner integral over `disc`. |
| `harmonicBergmanKernel z ζ` | `(1 − ζ̄z)^{−2} + (1 − ζz̄)^{−2} − 1` | 582 | `2 Re((1 − ζ̄z)^{−2}) − 1`. Both are equal because `1 − ζz̄` is the conjugate of `1 − ζ̄z`. |
| `harmonicProj v z` | `ℙv(z) = (1/π) ∫_𝔻 v(ζ){…} dA(ζ)` | 582 | ✓ |
| `berezin ν z` | `ν̃(z) = ∫_𝔻 (1−\|z\|²)²/\|1 − zw̄\|⁴ dν(w)` | 585 | The printed `ζ` is read as `z` (E-03). |
| `arg02pi`, `dyadicRegion k j` | `T_kj = {re^{iθ} : 1−2^{−k} < r ≤ 1−2^{−k−1}, (j−1)2^{1−k}π < θ ≤ j2^{1−k}π}` | 585 | `θ ∈ (0, 2π]`. The origin lies in no `T_kj`, which is harmless (finitely many points). |
| `dyadicAnnulus k` | `1 − 2^{−k} < \|z\| ≤ 1 − 2^{−k−1}` | 586 | ✓ |
| `MemA p f`, `MemB p f`, `MemW p f` | `𝒜_p`, `ℬ_p`, `𝒲_p` | 586 | Holomorphic on `𝔻` and not identically `0`. Otherwise `log\|0\| = 0` (junk) would put `f ≡ 0` in every class. ✓ against p. 586. |
| `IsZeroSeqOf f a` | "`Z` is the zero sequence of `f`", with multiplicities | 586 | `analyticOrderAt f z = #{i : a i = z}` (`ℕ∞`) for `z ∈ 𝔻`. |
| `dyadicCount`, `annulusCount` | `n_kj`, `N_k` (§5.1, E-07: `n_jk` ↦ `n_kj`) | 586 | Counts of points (`ℝ≥0∞`). §4.4 uses `n_kj = μ(T_kj)` for a measure; M14 writes `μ (dyadicRegion k j)` directly. |
| `DyadicCondition p a`, `RadialCondition p a` | (6), (7) | 586 | ✓ (`2^{−2k} ∑_j n_kj^p`, `2^{−(p+1)k} N_k^p`) |

## 2. Review of `Defs.lean` (owner: this module)

### 2.1 The changes: docstring of `IsWeakLaplacian`; `IsRadonOn` moved to `Basic.lean`

The docstring now records the pairing convention, and `IsRadonOn` (no longer used by any statement) moved from
`Defs.lean` to `Basic.lean` (rv1 F1), so that `Defs.lean` contains exactly the definitions of the main statements.
**No definition changed.**

`∫ Φ ∂μ` is a Bochner integral, which is `0` when `Φ` is not `μ`-integrable. Consequently, for
`μ = ∞ • dirac a` with `a ∈ Ω`, `IsWeakLaplacian Ω 0 μ` holds:
- if `Φ(a) ≠ 0`, `Φ` is not integrable, so the right side is `0`;
- if `Φ(a) = 0`, the right side is `0` as well.

So the predicate is meaningful only for measures finite on the compact subsets of `Ω`.

**Why we did not put local finiteness into the definition.**
1. Every statement that concludes something about `μ` carries the hypothesis below; under it both definitions
   agree.
2. Wave-1 modules (M03–M05, M12–M13) were written in parallel against the current `Defs.lean`.
3. A third conjunct would change `h.1` / `h.2` access patterns.

**Convention (README §2.4, decision of 2026-11-26).** Every lemma and every main statement that needs a genuine
integral carries the inline hypothesis `hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞` (local finiteness on `Ω`),
and **not** `IsRadonOn Ω μ`: mass of `μ` outside `Ω` is invisible to every statement, so `μ Ωᶜ = 0` is not
assumed. `IsRadonOn` stays available in `Basic.lean`; a caller with `h : IsRadonOn Ω μ` passes
`h.lt_top_of_isCompact`. The `σ`-finiteness of `μ|_Ω` needed by Tonelli arguments is `sigmaFinite_restrict`
(`Basic.lean`, §4.4).

For **M11**, the hypothesis `hμ` (with `Ω = univ`) is *necessary*. Without it, "`u ∈ L^p(ℝ²)`, `Δu = μ` ⇒
`μ = 0`" is false, with `u = 0` and `μ = ∞ • δ₀`.

### 2.2 Checked and kept

All other definitions were checked against the renders of pp. 571–589 (PDF pp. 2–20); see §1.

Points worth recording (D-entries, see §6):
- open balls in the maximal functions;
- the maximal functions without normalising constants;
- `ℝ≥0∞` potentials;
- `bdist = infDist · Ωᶜ`;
- `IsC2Domain` without connectedness.

None of these changes a statement: the suprema and integrals agree with the paper's up to constants or null sets.

### 2.3 Not added

`Γ` and `σ_n` are **not** added to `Defs.lean`:
- they are needed only in proofs (M01);
- M11's Newtonian representation can be stated with `rieszPotential 2 μ` and the explicit constant
  `((finrank ℝ E − 2) * finrank ℝ E * volume.real (ball 0 1))⁻¹`. This is `−Γ(x − y) = c_n |x−y|^{2−n}` with
  `c_n = 1/((n−2)σ_n)`.

## 3. Main statements (README §3; names fixed, statements in `comparator/statements.lean`)

| Paper | Lean | module |
|---|---|---|
| Theorem 2.1 | `BrOC.theorem2_1` | M04 |
| §2 claims | `BrOC.subharmonic_Lp_plane`, `BrOC.subharmonic_Lp_newtonian`, `BrOC.subharmonic_Lp_of_rieszPotential`, `BrOC.exists_subharmonic_Lp_iff`; optional `p = ∞` forms `BrOC.exists_subharmonic_Linfty_iff`, `BrOC.exists_subharmonic_Linfty_iff_of_eq_two` (rv4 F5) | M11 |
| Lemma 3.2 | `BrOC.lemma3_2` | M04 |
| Theorem 3.1 (`1 ≤ p < ∞`; (a), (b)∃λ, (c)∃λ, (b)∀λ, (c)∀λ) | `BrOC.theorem3_1` | M09 |
| Theorem 3.1 (d), `p = 1` | `BrOC.theorem3_1_one` | M09 |
| Theorem 3.3, Theorem 3.4 | `BrOC.theorem3_3`, `BrOC.theorem3_4` | M08 |
| Remark after Theorem 3.4 (`n = 2`) | `BrOC.remark3_4` | M09 |
| Theorem 3.5 (unit ball) | `BrOC.theorem3_5_ball` | M10 |
| §3.6 claims ((3) ⟺ Carleson on the ball, any `μ`; (2) necessary on any `Ω`) | `BrOC.isCarlesonOn_iff_cond3`, `BrOC.exists_cond2_of_bounded` | M10 |
| Lemma 4.1, Theorem 4.2 | `BrOC.lemma4_1`, `BrOC.theorem4_2` | M12, M13 |
| §4.1 decomposition | `BrOC.disc_decomposition` | M12 |
| Lemma 4.3 | `BrOC.lemma4_3` | M13 |
| Theorem 4.4 (corrected scope, README §1) | `BrOC.theorem4_4` | M14 |
| §4.4 | `BrOC.dyadic_iff` | M14 |
| Theorems 5.1, 5.2, 5.3 | `BrOC.theorem5_1_A`, `BrOC.theorem5_1_W`, `BrOC.theorem5_2`, `BrOC.theorem5_3` | M15–M17 |

Conventions for these statements:
- every `IsWeakLaplacian Ω u μ` from which something about `μ` is concluded comes with the local finiteness
  hypothesis `hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞` (README §2.4), not with `IsRadonOn Ω μ`;
- "`u ∈ L^p(Ω)`" for real `u` is `MemLp u (ENNReal.ofReal p) (volume.restrict Ω)`;
- for `ℝ≥0∞`-valued `f` it is `∫⁻ x in Ω, f x ^ p < ∞`;
- the dimension hypothesis is `2 ≤ finrank ℝ E` where the paper has `n ≥ 2` (`n > 2` for Theorem 2.1);
- M11's claims 1–4 assume `p < ∞` (`p : ℝ` and `ENNReal.ofReal p`); they fail at `p = ∞` (constants,
  M11 N11-1, M02 N2-3). Claim 5 has separate `L^∞` forms (`MemLp u ∞`).

---

## 4. Proofs of `Basic.lean`

### 4.1 `closedBall_subset_of_lt_bdist`

Let `y ∈ closedBall x r` and suppose `y ∉ Ω`.
- `bdist Ω x ≤ dist x y`: `Metric.infDist_le_dist_of_mem` with `y ∈ Ωᶜ`, or M05's `bdist_le_dist_of_notMem`.
- `dist x y = dist y x ≤ r < bdist Ω x`, a contradiction.

No hypothesis on `Ω` is needed. If `Ωᶜ = ∅` there is nothing to prove.

### 4.2 `bdist_ball` (`E` a nontrivial real normed space, `x ∈ ball c r`)

Let `d := dist x c < r`. Then `0 < r`, and `(ball c r)ᶜ` is nonempty: `NormedSpace.exists_lt_norm ℝ E r` gives `v`
with `‖v‖ > r`, and `c + v ∉ ball c r`.

- **`≥`** (`Metric.le_infDist` with that nonemptiness). For `y ∉ ball c r`: `dist y c ≥ r`, so
  `dist x y ≥ dist y c − dist x c ≥ r − d` (`dist_triangle`).
- **`≤`.** Pick a unit vector `e`:
  - `e := ‖x − c‖⁻¹ • (x − c)` if `x ≠ c`;
  - otherwise any `e` with `‖e‖ = 1` (`NormedSpace.sphere_nonempty.2 zero_le_one`, centre `0`).

  Put `y := c + r • e`. Then `dist y c = r`, so `y ∉ ball c r`. Also `x − c = d • e`, so
  `dist x y = ‖(d − r) • e‖ = r − d`. Conclude with `Metric.infDist_le_dist_of_mem`.

**`bdist_ball_zero_one`.** `c = 0`, `dist x 0 = ‖x‖` (`dist_zero_right`).

**`bdist_disc`.** `bdist_ball_zero_one` for `E = ℂ`, which is a nontrivial real normed space.

### 4.3 `isC2Domain_ball` (any `r`)

*Case `r ≤ 0`* (rv1 F9: no hypothesis on `r`). Then `ball c r = ∅` (`Metric.ball_eq_empty`), and `∅` is a `C²`
domain with `ρ ≡ 1`: bounded (`Bornology.isBounded_empty`), `contDiff_const`, `∅ = {x | (1 : ℝ) < 0}`
(`by simp`), and `1 = 0` is false, so the gradient condition is vacuous.

*Case `0 < r`.* Take `ρ x := ‖x − c‖² − r²`.
- **Bounded:** `isBounded_ball`.
- **`C²`:** `((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const`.
- **`ball c r = {ρ < 0}`:** `‖x − c‖² < r² ↔ ‖x − c‖ < r`, since both sides are nonnegative (`sq_lt_sq'`, or
  `pow_lt_pow_iff_left₀`); then `mem_ball`, `dist_eq_norm`.
- **Gradient:** `HasFDerivAt ρ (2 • innerSL ℝ (x − c)) x` (`HasFDerivAt.norm_sq` applied to `hasFDerivAt_id.sub_const`,
  then `.sub_const`). If `ρ x = 0` and `fderiv ℝ ρ x = 0`, evaluate at `x − c`: `2‖x − c‖² = 0`, so `x = c`, and
  then `ρ x = −r² ≠ 0`. Contradiction.

**`isC2Domain_disc`.** `isC2Domain_ball 0 1` for `E = ℂ`.

### 4.4 `IsRadonOn`, `sigmaFinite_restrict`, `ennreal_rpow_le_rpow_of_nonpos`

`IsRadonOn Ω μ` (a structure, moved from `Defs.lean` to `Basic.lean`): `μ Ωᶜ = 0` and `μ K < ∞` for compact
`K ⊆ Ω` — the paper's "positive (Borel) measure on `Ω`" (pp. 571, 574); Riesz measures of subharmonic functions
are Radon. No scaffold statement uses it (README §2.4).

| lemma | proof |
|---|---|
| `ae_mem` | `ae_iff`: `μ {x \| x ∉ Ω} = μ Ωᶜ = 0` |
| `isRadonOn_zero` | both fields are trivial (`Measure.coe_zero`) |
| `add` | `Measure.add_apply`, `add_zero`; `ENNReal.add_lt_top` |
| `smul` | `Measure.smul_apply`, `smul_eq_mul`, `mul_zero`; `ENNReal.mul_lt_top ENNReal.coe_lt_top` |
| `restrict` | `Measure.restrict_apply hΩ'.compl`: `μ(Ω'ᶜ ∩ Ω') = μ ∅ = 0`. For `K ⊆ Ω'` compact: `μ.restrict Ω' K ≤ μ K` (`Measure.restrict_apply_le`), and `μ K < ∞` since `K ⊆ Ω` |
| `measure_closedBall_lt_top` | `h.lt_top_of_isCompact _ (isCompact_closedBall x r) hx` (`ProperSpace`) |

**`sigmaFinite`** (`ProperSpace`, `Ω` open). Use `Measure.sigmaFinite_of_countable` with a countable family `S` of
finite-measure sets covering `univ`.
- *Case `Ωᶜ = ∅`.* `S = {closedBall 0 k : k ∈ ℕ}`. Each has finite measure because it is compact in `univ = Ω`,
  and they cover `E`.
- *Otherwise.* `S = {Ωᶜ} ∪ {K_k}`, with `K_k := closedBall 0 k ∩ {x | (k+1)⁻¹ ≤ infDist x Ωᶜ}`.
  - `μ Ωᶜ = 0`.
  - `K_k` is closed (`continuous_infDist_pt`) and bounded, hence compact.
  - `K_k ⊆ Ω`: if `infDist x Ωᶜ > 0` then `x ∉ Ωᶜ`, by `infDist_zero_of_mem`.
  - So `μ K_k < ∞`.
  - The `K_k` cover `Ω`: for `x ∈ Ω`, `infDist x Ωᶜ > 0` by M05's `bdist_pos`, or directly
    `infDist_pos_iff_notMem_closure` with `hΩ.isClosed_compl.closure_eq`. Then take `k` large (`exists_nat_gt`).

**`sigmaFinite_restrict`** (`ProperSpace`, `OpensMeasurableSpace`, `Ω` open, `hμ`). The same family, for the
measure `μ|_Ω`: `S = {Ωᶜ} ∪ {K_k}` (or `{closedBall 0 k}` when `Ωᶜ = ∅`).
- `(μ.restrict Ω) Ωᶜ = μ (Ωᶜ ∩ Ω) = 0` (`Measure.restrict_apply hΩo.measurableSet.compl`; or
  `Measure.restrict_apply_self`-style `ae_restrict_mem`).
- `(μ.restrict Ω) K_k ≤ μ K_k < ∞` (`Measure.restrict_apply_le`, `hμ` on the compact `K_k ⊆ Ω`).
- `S` is countable and covers `univ`; conclude with `Measure.sigmaFinite_of_countable`.

Equivalently: `IsRadonOn Ω (μ.restrict Ω)` holds (`μ.restrict Ω Ωᶜ = 0`; on a compact `K ⊆ Ω`,
`μ.restrict Ω K ≤ μ K < ∞`), and `IsRadonOn.sigmaFinite` applies. This lemma replaces M06's
`BrOC.sigmaFinite_restrict` (same name, `Section32.lean`) and M10's `sigmaFinite_restrict_of_isOpen`
(`Ball/Carleson.lean`), which were deleted (rv6 F4).

**`ennreal_rpow_le_rpow_of_nonpos`** (proved in the scaffold; rv4 F1 snippet): rewrite `z = −(−z)` and
`x ^ (−w) = (x ^ w)⁻¹` (`ENNReal.rpow_neg y (-z)`, `ENNReal.rpow_neg x (-z)`; the explicit arguments matter, a
bare `rw [ENNReal.rpow_neg]` twice rewrites the same term), then `ENNReal.inv_le_inv.2` and
`ENNReal.rpow_le_rpow hxy (neg_nonneg.2 hz)`. Mathlib has no `ENNReal.rpow_le_rpow_of_nonpos` (only the `ℝ`,
`ℝ≥0` versions). It moved here from M03 (`BrOC.Harmonic.ennreal_rpow_le_rpow_of_nonpos`, deleted) so that the
module files of M07, M10, M11 can use it too.

### 4.5 Monotonicity in `λ` (moved from M06 §2.2–2.3)

**`localMaximal_mono`** (`λ ≤ λ'`). `δ(x) = infDist x Ωᶜ ≥ 0` (`Metric.infDist_nonneg`; M05's `bdist_nonneg` is
not available here), so `λδ(x) ≤ λ'δ(x)` (`mul_le_mul_of_nonneg_right h`). Unfold `localMaximal` and use
`biSup_mono fun r hr ↦ ⟨hr.1, hr.2.trans this⟩` (`Ioc 0 (λδ(x)) ⊆ Ioc 0 (λ'δ(x))`). (M06's proof went through
M04's `localMaximal_eq_truncMaximal`, which `Basic.lean` cannot import.)

**`localPotential_mono`.** With the same inequality, `lintegral_mono_set (Metric.ball_subset_ball this)`. No
measurability is needed.

**`lintegral_localMaximal_rpow_mono`, `lintegral_localPotential_rpow_mono`** (`0 ≤ p`).
`lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (… _mono Ω μ x h) hp`.

### 4.6 Lower semicontinuity and measurability

**`lowerSemicontinuous_lintegral`.** Use `lowerSemicontinuous_iff_le_liminf.2`. Fix `x`. For every `y`,
`f x y ≤ liminf_{x' → x} f x' y` (`lowerSemicontinuous_iff_le_liminf.1 (hf y) x`). Hence:

`∫⁻ f x ≤ ∫⁻ liminf_{𝓝 x} f · y ≤ liminf_{𝓝 x} ∫⁻ f x'`

- the first step is `lintegral_mono`;
- the second is Fatou, `lintegral_liminf_le'`, with `u := 𝓝 x`. This filter is countably generated
  (`FirstCountableTopology`), and `(hm x').aemeasurable` supplies measurability.

**`lowerSemicontinuous_measure_ball`.**
- `μ (ball x r) = ∫⁻ y, (ball x r).indicator 1 y ∂μ` (`lintegral_indicator_one measurableSet_ball`).
- For fixed `y`, `x ↦ (ball x r).indicator 1 y` is the indicator of the open set `{x | dist x y < r}`
  (`mem_ball`, `dist_comm`). It is lsc by `IsOpen.lowerSemicontinuous_indicator` (`0 ≤ 1`).
- Measurability in `y`: `measurable_one.indicator measurableSet_ball`.
- Apply `lowerSemicontinuous_lintegral`.

**`lowerSemicontinuous_rieszPotential`.** Apply `lowerSemicontinuous_lintegral` to `f x y := edist x y ^ (α − n)`.
- `x ↦ edist x y` is continuous and `ENNReal.continuous_rpow_const` holds for every real exponent, so `f · y` is
  continuous, hence lsc.
- Measurability in `y`: `(continuous_const.edist continuous_id).measurable.pow_const _`.

**`lowerSemicontinuous_fracMaximal`.**
- `fracMaximal α μ = ⨆ t, ⨆ (_ : 0 < t), g_t`, with `g_t x := μ (ball x t) * c_t` and `c_t := ofReal t ^ (α − n)`.
- For `t > 0`, `c_t ∈ (0, ∞)`. Multiplication by the constant `c_t` is continuous and monotone on `ℝ≥0∞`
  (`ENNReal.continuous_mul_const` with `c_t ≠ ⊤`).
- So `g_t` is lsc: `Continuous.comp_lowerSemicontinuous` with `lowerSemicontinuous_measure_ball`.
- `lowerSemicontinuous_iSup` / `lowerSemicontinuous_biSup` finish.

**`lowerSemicontinuous_localMaximal`.** Let `ρ(x) := lam * bdist Ω x`, continuous (M05's `continuous_bdist`, or
`continuous_infDist_pt`). Use the definition `LowerSemicontinuous f ↔ ∀ x a, a < f x → ∀ᶠ x' in 𝓝 x, a < f x'`.

Let `a < f x₀`. Then there is `r₀ ∈ (0, ρ(x₀)]` with `a < g(x₀, r₀) := μ(B(x₀, r₀)) c_{r₀}` (`lt_biSup_iff`,
twice, or `lt_iSup_iff`), where `c_r = ofReal r ^ (2 − n)`.

1. *Make the radius strictly smaller.* `r ↦ μ(B(x₀, r))` is left-continuous: with `s_k := r₀(1 − (k + 2)⁻¹)`,
   `ball x₀ r₀ = ⋃_k ball x₀ s_k` (an increasing union, `Metric.ball_subset_ball`), and `Monotone.measure_iUnion`
   (index `ℕ`) gives `μ(B(x₀, r₀)) = ⨆_k μ(B(x₀, s_k))` (or `tendsto_measure_iUnion_atTop`). Also `r ↦ c_r` is
   continuous at `r₀ > 0`. So there is `r₁ = s_k ∈ (0, r₀)` with `a < g(x₀, r₁)` (`ENNReal.Tendsto.mul`, or
   `lt_iSup_iff` on the union).
2. *Stability in `x`.* `r₁ < r₀ ≤ ρ(x₀)`, so `r₁ < ρ(x)` for `x` near `x₀`. Also `a < g(x, r₁)` for `x` near
   `x₀`, since `x ↦ g(x, r₁)` is lsc (as in `fracMaximal`).
3. For those `x`, `f x ≥ g(x, r₁) > a`.

**`lowerSemicontinuous_localPotential`.** Write
`localPotential Ω lam μ x = ∫⁻ y, (ball x (ρ x)).indicator (fun y ↦ edist x y ^ (2 − n)) y ∂μ`
(`lintegral_indicator measurableSet_ball`). Apply `lowerSemicontinuous_lintegral`:
- *lsc in `x` for fixed `y`.* The set `U_y := {x | dist x y < ρ x}` is open (`isOpen_lt`), and on it the function
  is `edist x y ^ (2 − n)`, which is continuous in `x`. An indicator of an open set times a continuous nonnegative
  function is lsc:
  - at `x ∈ U_y`, the function agrees near `x` with a continuous one;
  - at `x ∉ U_y` its value is `0`.

  Formally: `LowerSemicontinuous` via `lowerSemicontinuous_iff_le_liminf`, or `ContinuousOn.lowerSemicontinuousOn`
  together with `IsOpen.lowerSemicontinuous_indicator`.
- *Measurability in `y`.* `(measurable_edist_right.pow_const _).indicator measurableSet_ball`.

**`measurable_*`.** `LowerSemicontinuous.measurable` (`OpensMeasurableSpace`).

---

## 5. Lean statements (verbatim)

<!-- LEAN-STATEMENTS:BEGIN (generated from the scaffold; do not edit by hand) -->

### `BrunaOrtegaCerda/Defs.lean`

```lean
module

public import Mathlib

/-!
# Statement-level definitions

J. Bruna and J. Ortega-Cerdà, *On `L^p`-solutions of the Laplace equation and zeros of holomorphic
functions*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **24** (1997), 571–591.

This file imports only `Mathlib` and contains every definition that appears in the statements of
the main theorems.  It is copied verbatim into `BrOCChallenge.lean` (the self-contained file checked
by `comparator`), so it must stay free of project imports.

Conventions (see `blueprint/README.md` §2 and `blueprint/M00_Defs.md`):

* §§2–3 of the paper live in `ℝⁿ`; here `E` is any finite-dimensional real inner product space,
  `n = finrank ℝ E`, with its Lebesgue measure `volume`.  §§4–5 live in `ℂ` (`finrank ℝ ℂ = 2`).
* `Δ` is the *standard* Laplacian `∑ ∂²/∂xᵢ²` of Mathlib (`Δ log ‖z‖ = 2π δ₀` in the plane).
* `Δu = μ` is meant in the sense of distributions (`IsWeakLaplacian`).  Since `μ ≥ 0`, such a `u`
  agrees a.e. with a subharmonic function; `L^p` only sees `u` up to null sets.
* Nonnegative quantities (maximal functions, potentials, counts) are `ℝ≥0∞`-valued; for such an
  `f`, "`f ∈ L^p(Ω)`" is written `∫⁻ x in Ω, f x ^ p < ∞`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Complex
open scoped ENNReal NNReal Topology Laplacian

namespace BrOC

/-! ## §§2–3: general dimension -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A test function on `Ω`: smooth, compactly supported, with support inside `Ω`. -/
def IsTestFunction (Ω : Set E) (Φ : E → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ Ω

/-- `Δu = μ` on `Ω` in the sense of distributions: `u` is locally integrable on `Ω` and
`∫ u ΔΦ = ∫ Φ dμ` for every test function `Φ` on `Ω`.

The pairing `∫ Φ dμ` is a Bochner integral (`0` when `Φ` is not `μ`-integrable), so the notion is
meaningful only for `μ` finite on the compact subsets of `Ω`: statements pair it with the
hypothesis `∀ K, IsCompact K → K ⊆ Ω → μ K < ∞` (see `blueprint/README.md` §2.4). -/
def IsWeakLaplacian (Ω : Set E) (u : E → ℝ) (μ : Measure E) : Prop :=
  LocallyIntegrableOn u Ω ∧
    ∀ Φ : E → ℝ, IsTestFunction Ω Φ → ∫ x, u x * Δ Φ x = ∫ x, Φ x ∂μ

/-- The distance `δ(x)` from `x` to the boundary of `Ω` (for `x ∈ Ω`): `dist(x, Ωᶜ)`. -/
def bdist (Ω : Set E) (x : E) : ℝ :=
  infDist x Ωᶜ

/-- A bounded domain with `C²` boundary, given by a `C²` defining function `ρ`:
`Ω = {ρ < 0}` and `∇ρ ≠ 0` on `{ρ = 0}`.  Every bounded `C^∞` domain is of this form. -/
def IsC2Domain (Ω : Set E) : Prop :=
  Bornology.IsBounded Ω ∧
    ∃ ρ : E → ℝ, ContDiff ℝ 2 ρ ∧ Ω = {x | ρ x < 0} ∧ ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

/-- The Riesz potential of order `α` of `μ` (§2): `T_α μ(x) = ∫ |x − y|^{α−n} dμ(y)`. -/
def rieszPotential (α : ℝ) (μ : Measure E) (x : E) : ℝ≥0∞ :=
  ∫⁻ y, edist x y ^ (α - finrank ℝ E) ∂μ

/-- The fractional maximal function of order `α` of `μ` (§2), without the dimensional constant:
`μ*_α(x) = sup_{t > 0} t^{α−n} μ(B(x, t))`. -/
def fracMaximal (α : ℝ) (μ : Measure E) (x : E) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t), μ (ball x t) * ENNReal.ofReal t ^ (α - finrank ℝ E)

/-- The local fractional maximal function of §3.1:
`μ*_λ(x) = sup_{0 < r ≤ λ δ(x)} μ(B(x, r)) / r^{n−2}`. -/
def localMaximal (Ω : Set E) (lam : ℝ) (μ : Measure E) (x : E) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : r ∈ Ioc 0 (lam * bdist Ω x)),
    μ (ball x r) * ENNReal.ofReal r ^ (2 - (finrank ℝ E : ℝ))

/-- The local Newtonian potential of §3.1:
`T_λ μ(x) = ∫_{B(x, λδ(x))} |x − y|^{2−n} dμ(y)` (for `n = 2` this is `μ(B(x, λδ(x)))`). -/
def localPotential (Ω : Set E) (lam : ℝ) (μ : Measure E) (x : E) : ℝ≥0∞ :=
  ∫⁻ y in ball x (lam * bdist Ω x), edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ

/-- `ν` is a Carleson measure on `Ω` (§3.6): `ν(B(ξ, r) ∩ Ω) ≤ C r^{n−1}` for `ξ ∈ ∂Ω`, `r > 0`. -/
def IsCarlesonOn (Ω : Set E) (ν : Measure E) : Prop :=
  ∃ C : ℝ, ∀ ξ ∈ frontier Ω, ∀ r : ℝ, 0 < r →
    ν (ball ξ r ∩ Ω) ≤ ENNReal.ofReal (C * r ^ ((finrank ℝ E : ℝ) - 1))

end General

/-! ## §§4–5: the unit disc -/

/-- The unit disc `𝔻 = {|z| < 1}` of `ℂ`. -/
abbrev disc : Set ℂ := ball (0 : ℂ) 1

/-- The kernel `K(z, ζ)` of (4), with the normalisation that matches the standard Laplacian:
`K(z, ζ) = (1/4π) {log |(ζ − z)/(1 − ζ̄z)|² + (1 − |ζ|²)(1 − |z|²)/|1 − ζ̄z|²
  + |z|² ((1 − |ζ|²)/|1 − ζ̄z|)²}`.
(The paper prints `1/2π`; with the standard Laplacian that is twice the solution operator, see
`NOTEBOOK.md`.)  It is `Δ_z` of the biharmonic Green function of Lemma 4.3. -/
def discKernel (z ζ : ℂ) : ℝ :=
  (4 * Real.pi)⁻¹ *
    (Real.log (‖ζ - z‖ ^ 2 / ‖1 - (starRingEnd ℂ) ζ * z‖ ^ 2) +
      (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (starRingEnd ℂ) ζ * z‖ ^ 2 +
      ‖z‖ ^ 2 * ((1 - ‖ζ‖ ^ 2) / ‖1 - (starRingEnd ℂ) ζ * z‖) ^ 2)

/-- The solution operator `𝕂[μ](z) = ∫_𝔻 K(z, ζ) dμ(ζ)` of §4.1. -/
def discSolution (μ : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ ζ in disc, discKernel z ζ ∂μ

/-- The kernel of the harmonic Bergman projection `ℙ` of §4.1:
`1/(1 − ζ̄z)² + 1/(1 − ζz̄)² − 1 = 2 Re (1 − ζ̄z)⁻² − 1`. -/
def harmonicBergmanKernel (z ζ : ℂ) : ℝ :=
  2 * ((1 - (starRingEnd ℂ) ζ * z)⁻¹ ^ 2).re - 1

/-- The harmonic Bergman projection `ℙ v(z) = (1/π) ∫_𝔻 v(ζ) (…) dA(ζ)` of §4.1. -/
def harmonicProj (v : ℂ → ℝ) (z : ℂ) : ℝ :=
  Real.pi⁻¹ * ∫ ζ in disc, v ζ * harmonicBergmanKernel z ζ

/-- The Berezin symbol of the Toeplitz operator `T_ν` (§4.3), with the typo `ζ` of the paper read
as `z`: `ν̃(z) = ∫_𝔻 (1 − |z|²)² / |1 − z w̄|⁴ dν(w)`. -/
def berezin (ν : Measure ℂ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ w in disc, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2 / ‖1 - z * (starRingEnd ℂ) w‖ ^ 4) ∂ν

/-- The argument of `z` taken in `(0, 2π]`. -/
def arg02pi (z : ℂ) : ℝ :=
  toIocMod Real.two_pi_pos 0 (arg z)

/-- The dyadic region `T_{kj}` of §4.4 (`k ≥ 0`, `1 ≤ j ≤ 2^k`):
`{re^{iθ} : 1 − 2^{−k} < r ≤ 1 − 2^{−k−1}, (j − 1) 2^{1−k} π < θ ≤ j 2^{1−k} π}`. -/
def dyadicRegion (k j : ℕ) : Set ℂ :=
  {z | 1 - (2 : ℝ)⁻¹ ^ k < ‖z‖ ∧ ‖z‖ ≤ 1 - (2 : ℝ)⁻¹ ^ (k + 1) ∧
    ((j : ℝ) - 1) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi < arg02pi z ∧
    arg02pi z ≤ (j : ℝ) * (2 * (2 : ℝ)⁻¹ ^ k) * Real.pi}

/-- The dyadic annulus `{1 − 2^{−k} < |z| ≤ 1 − 2^{−k−1}}` of §5.1. -/
def dyadicAnnulus (k : ℕ) : Set ℂ :=
  {z | 1 - (2 : ℝ)⁻¹ ^ k < ‖z‖ ∧ ‖z‖ ≤ 1 - (2 : ℝ)⁻¹ ^ (k + 1)}

/-- `𝒜_p(𝔻)`: holomorphic `f` on `𝔻`, not identically zero, with `log |f| ∈ L^p(𝔻)`. -/
def MemA (p : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f disc ∧ (∃ z ∈ disc, f z ≠ 0) ∧
    MemLp (fun z ↦ Real.log ‖f z‖) (ENNReal.ofReal p) (volume.restrict disc)

/-- The Beller class `ℬ_p(𝔻)`: holomorphic `f` on `𝔻`, not identically zero, with
`log⁺ |f| ∈ L^p(𝔻)`. -/
def MemB (p : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f disc ∧ (∃ z ∈ disc, f z ≠ 0) ∧
    MemLp (fun z ↦ Real.posLog ‖f z‖) (ENNReal.ofReal p) (volume.restrict disc)

/-- The class `𝒲_p(𝔻)`: holomorphic `f` on `𝔻`, not identically zero, with
`∫₀¹ (∫₀^{2π} log⁺ |f(re^{it})| dt)^p dr < ∞`. -/
def MemW (p : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f disc ∧ (∃ z ∈ disc, f z ≠ 0) ∧
    ∫⁻ r in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (r * exp (t * I))‖) ^ p < ∞

/-- `a = (a_i)_{i ∈ ι}` is the zero sequence of `f` in `𝔻`, counting multiplicities: `f` is
holomorphic on `𝔻` and not identically zero, every `a_i ∈ 𝔻`, and the order of vanishing of `f`
at each `z ∈ 𝔻` is the number of indices `i` with `a_i = z`. -/
def IsZeroSeqOf {ι : Type*} (f : ℂ → ℂ) (a : ι → ℂ) : Prop :=
  DifferentiableOn ℂ f disc ∧ (∃ z ∈ disc, f z ≠ 0) ∧ (∀ i, a i ∈ disc) ∧
    ∀ z ∈ disc, analyticOrderAt f z = {i | a i = z}.encard

/-- `n_{kj}`: the number of points of the sequence `a` in the dyadic region `T_{kj}`. -/
def dyadicCount {ι : Type*} (a : ι → ℂ) (k j : ℕ) : ℝ≥0∞ :=
  ({i | a i ∈ dyadicRegion k j}.encard : ℝ≥0∞)

/-- `N_k`: the number of points of the sequence `a` in the dyadic annulus of index `k`. -/
def annulusCount {ι : Type*} (a : ι → ℂ) (k : ℕ) : ℝ≥0∞ :=
  ({i | a i ∈ dyadicAnnulus k}.encard : ℝ≥0∞)

/-- Condition (6): `∑_k 2^{−2k} ∑_{j=1}^{2^k} n_{kj}^p < ∞`. -/
def DyadicCondition {ι : Type*} (p : ℝ) (a : ι → ℂ) : Prop :=
  ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
    ∑ j ∈ Finset.Icc 1 (2 ^ k), dyadicCount a k j ^ p < ∞

/-- Condition (7): `∑_k 2^{−(p+1)k} N_k^p < ∞`. -/
def RadialCondition {ι : Type*} (p : ℝ) (a : ι → ℂ) : Prop :=
  ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ k) ^ (p + 1) * annulusCount a k ^ p < ∞

end BrOC
```

### `BrunaOrtegaCerda/Basic.lean`

```lean
module

public import BrunaOrtegaCerda.Defs

/-!
# Sanity lemmas for the statement-level definitions (M00)

See `blueprint/M00_Defs.md`.

* `bdist`: `closedBall x r ⊆ Ω` for `r < bdist Ω x`; explicit values on balls and on the disc.
  (Lipschitz continuity, positivity, comparability of `δ`: M05, `Domain/Distance.lean`.)
* `IsC2Domain`: balls (hence the disc) are `C²` domains.  (`IsC2Domain.isOpen`, `.isBounded`,
  `.ne_univ`: M05, `Domain/Balls.lean`.)
* `IsRadonOn`: `μ`-a.e. point lies in `Ω`, `σ`-finiteness on open sets, closed balls inside `Ω`
  have finite measure, restriction, sums.  `sigmaFinite_restrict`: a measure finite on the compact
  subsets of an open `Ω` (the hypothesis of the main statements, README §2.4) has `μ|_Ω`
  `σ`-finite.
* `ennreal_rpow_le_rpow_of_nonpos`: `x ↦ x ^ z` is antitone on `ℝ≥0∞` for `z ≤ 0`.
* Monotonicity in `λ` of `localMaximal` and `localPotential`, pointwise and integrated (shared by
  M06, M09, M13; moved from `Section32.lean`).
* Lower semicontinuity (hence measurability, for an arbitrary measure `μ`) of `rieszPotential`,
  `fracMaximal`, `localMaximal`, `localPotential`, via a Fatou-type lemma
  `lowerSemicontinuous_lintegral`.
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BrOC

/-! ## Powers in `ℝ≥0∞` -/

/-- `x ↦ x ^ z` is antitone on `ℝ≥0∞` for `z ≤ 0` (Mathlib has it only on `ℝ` and `ℝ≥0`).
Shared by M03, M06, M07, M10, M11 (this file is a `module`, so both plain and module files can
import it). -/
theorem ennreal_rpow_le_rpow_of_nonpos {x y : ℝ≥0∞} {z : ℝ} (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z := by
  rw [← neg_neg z, ENNReal.rpow_neg y (-z), ENNReal.rpow_neg x (-z)]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hxy (neg_nonneg.2 hz))

section RadonOn

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A positive Borel measure on `Ω`: it does not charge the complement of `Ω` and it is finite on
the compact subsets of `Ω`.  (Not used in the main statements, which only assume local finiteness;
see `blueprint/README.md` §2.4.) -/
structure IsRadonOn (Ω : Set E) (μ : Measure E) : Prop where
  measure_compl : μ Ωᶜ = 0
  lt_top_of_isCompact : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞

end RadonOn

/-! ## The boundary distance `bdist` -/

section bdist

variable {E : Type*} [NormedAddCommGroup E] {Ω : Set E} {x : E} {r : ℝ}

/-- A closed ball of radius `r < δ(x)` around `x` lies in `Ω` (no hypothesis on `Ω`).
(The general facts on `bdist` — Lipschitz, positivity, comparability — are in M05,
`Domain/Distance.lean`.) -/
theorem closedBall_subset_of_lt_bdist (h : r < bdist Ω x) : closedBall x r ⊆ Ω :=
  sorry

end bdist

section bdistBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- The boundary distance in a ball: `δ(x) = r − |x − c|`. -/
theorem bdist_ball (c : E) {r : ℝ} {x : E} (hx : x ∈ ball c r) :
    bdist (ball c r) x = r - dist x c :=
  sorry

/-- The boundary distance in the unit ball: `δ(x) = 1 − ‖x‖`. -/
theorem bdist_ball_zero_one {x : E} (hx : x ∈ ball (0 : E) 1) :
    bdist (ball (0 : E) 1) x = 1 - ‖x‖ :=
  sorry

end bdistBall

/-- The boundary distance in the unit disc: `δ(z) = 1 − |z|`. -/
theorem bdist_disc {z : ℂ} (hz : z ∈ disc) : bdist disc z = 1 - ‖z‖ :=
  sorry

/-! ## `C²` domains -/

section C2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A ball is a `C²` domain, with defining function `ρ(x) = ‖x − c‖² − r²` (for `r ≤ 0` the ball
is empty, a `C²` domain with `ρ ≡ 1`). -/
theorem isC2Domain_ball (c : E) (r : ℝ) : IsC2Domain (ball c r) :=
  sorry

end C2

/-- The unit disc is a `C²` domain. -/
theorem isC2Domain_disc : IsC2Domain disc :=
  sorry

/-! ## Radon measures on `Ω` -/

section Radon

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {Ω Ω' : Set E} {μ ν : Measure E}

theorem IsRadonOn.ae_mem (h : IsRadonOn Ω μ) : ∀ᵐ x ∂μ, x ∈ Ω :=
  sorry

theorem isRadonOn_zero (Ω : Set E) : IsRadonOn Ω (0 : Measure E) :=
  sorry

theorem IsRadonOn.add (hμ : IsRadonOn Ω μ) (hν : IsRadonOn Ω ν) : IsRadonOn Ω (μ + ν) :=
  sorry

theorem IsRadonOn.smul (hμ : IsRadonOn Ω μ) (c : ℝ≥0) : IsRadonOn Ω ((c : ℝ≥0∞) • μ) :=
  sorry

/-- Restriction of a Radon measure on `Ω` to a measurable subset `Ω' ⊆ Ω`. -/
theorem IsRadonOn.restrict (h : IsRadonOn Ω μ) (hΩ' : MeasurableSet Ω') (hsub : Ω' ⊆ Ω) :
    IsRadonOn Ω' (μ.restrict Ω') :=
  sorry

theorem IsRadonOn.measure_closedBall_lt_top [ProperSpace E] (h : IsRadonOn Ω μ) {x : E} {r : ℝ}
    (hx : closedBall x r ⊆ Ω) : μ (closedBall x r) < ∞ :=
  sorry

/-- A Radon measure on an open subset of a proper space is `σ`-finite. -/
theorem IsRadonOn.sigmaFinite [ProperSpace E] [OpensMeasurableSpace E] (h : IsRadonOn Ω μ)
    (hΩ : IsOpen Ω) : SigmaFinite μ :=
  sorry

/-- If `μ` is finite on the compact subsets of the open set `Ω` (of a proper space), then `μ|_Ω`
is `σ`-finite.  This is the form used with the local-finiteness hypothesis of the main statements
(README §2.4); shared by M06, M09, M10. -/
theorem sigmaFinite_restrict [ProperSpace E] [OpensMeasurableSpace E] (hΩo : IsOpen Ω)
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) : SigmaFinite (μ.restrict Ω) :=
  sorry

end Radon

/-! ## Monotonicity of `μ*_λ` and `T_λ μ` in `λ` -/

section Mono

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- `μ*_λ(x)` is monotone in `λ` (since `δ(x) ≥ 0`). -/
theorem localMaximal_mono (Ω : Set E) (μ : Measure E) (x : E) {lam lam' : ℝ} (h : lam ≤ lam') :
    localMaximal Ω lam μ x ≤ localMaximal Ω lam' μ x :=
  sorry

/-- `T_λ μ(x)` is monotone in `λ` (since `δ(x) ≥ 0`). -/
theorem localPotential_mono (Ω : Set E) (μ : Measure E) (x : E) {lam lam' : ℝ} (h : lam ≤ lam') :
    localPotential Ω lam μ x ≤ localPotential Ω lam' μ x :=
  sorry

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- Integrated monotonicity of `μ*_λ` in `λ`: `∫_Ω (μ*_λ)^p ≤ ∫_Ω (μ*_{λ'})^p` for `λ ≤ λ'`. -/
theorem lintegral_localMaximal_rpow_mono (Ω : Set E) (μ : Measure E) {p : ℝ} (hp : 0 ≤ p)
    {lam lam' : ℝ} (h : lam ≤ lam') :
    ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p ≤ ∫⁻ x in Ω, localMaximal Ω lam' μ x ^ p :=
  sorry

/-- Integrated monotonicity of `T_λ μ` in `λ`: `∫_Ω (T_λ μ)^p ≤ ∫_Ω (T_{λ'} μ)^p` for `λ ≤ λ'`. -/
theorem lintegral_localPotential_rpow_mono (Ω : Set E) (μ : Measure E) {p : ℝ} (hp : 0 ≤ p)
    {lam lam' : ℝ} (h : lam ≤ lam') :
    ∫⁻ x in Ω, localPotential Ω lam μ x ^ p ≤ ∫⁻ x in Ω, localPotential Ω lam' μ x ^ p :=
  sorry

end Mono

/-! ## Lower semicontinuity and measurability of the maximal functions and potentials -/

/-- **Fatou-type lemma.** If `x ↦ f x y` is lower semicontinuous for every `y` and every `f x` is
measurable, then `x ↦ ∫⁻ f x y dμ(y)` is lower semicontinuous. -/
theorem lowerSemicontinuous_lintegral {X α : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace α] (μ : Measure α) {f : X → α → ℝ≥0∞}
    (hf : ∀ y, LowerSemicontinuous fun x ↦ f x y) (hm : ∀ x, Measurable (f x)) :
    LowerSemicontinuous fun x ↦ ∫⁻ y, f x y ∂μ :=
  sorry

section Semicontinuity

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- `x ↦ μ(B(x, r))` is lower semicontinuous, for any measure `μ`. -/
theorem lowerSemicontinuous_measure_ball (μ : Measure E) (r : ℝ) :
    LowerSemicontinuous fun x ↦ μ (ball x r) :=
  sorry

end Semicontinuity

section Potentials

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

theorem lowerSemicontinuous_rieszPotential (α : ℝ) (μ : Measure E) :
    LowerSemicontinuous (rieszPotential α μ) :=
  sorry

theorem measurable_rieszPotential (α : ℝ) (μ : Measure E) : Measurable (rieszPotential α μ) :=
  sorry

theorem lowerSemicontinuous_fracMaximal (α : ℝ) (μ : Measure E) :
    LowerSemicontinuous (fracMaximal α μ) :=
  sorry

theorem measurable_fracMaximal (α : ℝ) (μ : Measure E) : Measurable (fracMaximal α μ) :=
  sorry

theorem lowerSemicontinuous_localMaximal (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    LowerSemicontinuous (localMaximal Ω lam μ) :=
  sorry

theorem measurable_localMaximal (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    Measurable (localMaximal Ω lam μ) :=
  sorry

theorem lowerSemicontinuous_localPotential (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    LowerSemicontinuous (localPotential Ω lam μ) :=
  sorry

theorem measurable_localPotential (Ω : Set E) (lam : ℝ) (μ : Measure E) :
    Measurable (localPotential Ω lam μ) :=
  sorry

end Potentials

end BrOC
```

<!-- LEAN-STATEMENTS:END -->

---

## 6. NOTEBOOK candidates

**N0-1 (D; definition of `IsWeakLaplacian`).** `Δu = μ` is distributional (README §2.3), with the pairing
`∫ Φ dμ` taken as a Bochner integral.
- The notion is meaningful only for `μ` finite on compact subsets of `Ω`: `IsWeakLaplacian Ω 0 (∞ • δ_a)` holds.
- All statements that conclude something about `μ` assume the local finiteness hypothesis
  `hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞` (README §2.4). This is the paper's "positive Borel measure on `Ω`"
  (the Riesz measure of a subharmonic function is Radon), without `μ Ωᶜ = 0`, which no statement sees.
- M02's N2-4 is the same entry (merged here, rv1 §5).

**N0-2 (D; p. 574).** "Smooth bounded domain" is formalized as `IsC2Domain`:
- bounded;
- `Ω = {ρ < 0}` with `ρ ∈ C²(E)` and `Dρ ≠ 0` on `{ρ = 0}`;
- no connectedness.

The results of §3 use only the uniform interior/exterior ball conditions and the tubular neighbourhood (M05).

**N0-3 (D; pp. 571, 573, 574).**
- `μ*_α` and `μ*_λ` use open balls and drop the constant `c_n` of p. 573.
- `T_α`, `T_λ`, `μ*_α`, `μ*_λ` are `ℝ≥0∞`-valued, and "`f ∈ L^p`" is `∫⁻ f^p < ∞`.
- The suprema over `r ≤ λδ(x)` are over `r ∈ (0, λδ(x)]`. With open balls, `μ*_λ` is not equal to the
  closed-ball version but comparable with it after changing `λ` (closed with `λ` ≤ open with `λ' > λ` ≤ closed
  with `λ'`), which is harmless since Theorem 3.1 quantifies over `λ` (rv1 F8).

**N0-4 (D; p. 574).** `δ(x) = dist(x, Ωᶜ)` (`infDist`) instead of `dist(x, ∂Ω)`. They coincide on `Ω` for open `Ω`.
The value is `0` off `Ω`, and also everywhere when `Ω = univ`.

**N0-5 (D; p. 586; rv1 §5).** `MemA`, `MemB`, `MemW` require `f` holomorphic on `𝔻` and `f ≢ 0`.
- For `ℬ_p` and `𝒲_p`, the printed conditions are satisfied by `f ≡ 0` (`log⁺ 0 = 0`), so the exclusion is a
  formalization choice. It is harmless, since "zero sequence of `f`" presupposes `f ≢ 0`.
- For `𝒜_p` the exclusion is automatic in the paper (`log|0| = −∞ ∉ L^p`), but needed in Lean because
  `log 0 = 0`.

**N0-6 (D; p. 582; rv1 §5, for M12 to file).** `discKernel z z` is the finite junk value `(1+|z|²)/4π`
(`log 0 = 0`).
- `discSolution μ z` is therefore junk at the atoms of `μ`, and wherever `ζ ↦ K(z,ζ)` is not `μ`-integrable
  (Bochner `0`).
- Only Lebesgue-a.e. statements about `𝕂[μ]` are meaningful. M12's statements are a.e., so this is consistent.

## 7. Requests

- **README / root file.** Add `BrunaOrtegaCerda.Basic`, `BrunaOrtegaCerda.Foundations.{Calculus,Radial,Mollifier,Fundamental}`,
  `BrunaOrtegaCerda.WeakLaplacian` and `BrunaOrtegaCerda.MeanValue` to the root `BrunaOrtegaCerda.lean`, and the
  M01 file list to README §3.
  All seven files are `module`s importing only Mathlib, `Defs` and each other.
- **M12–M17 (done).** `BrOC.bdist_disc` (called as `bdist_disc hz`), the hypothesis-free
  `BrOC.measurable_localMaximal` (`measurable_localMaximal disc λ μ`), `isC2Domain_disc` and, since the
  coordinator's request after fixB, `BrOC.localMaximal_mono` (`localMaximal_mono disc μ z h`, moved here from
  M06's `Section32.lean` with the same name and statement, together with `localPotential_mono` and the integrated
  forms, so that `Disc/Theorem42.lean` need not import `Section32.lean`) are provided here. M13's former local
  copies (`BrOC.Disc.bdist_disc_eq`, `BrOC.Disc.localMaximal_disc_eq`, `BrOC.Disc.localMaximal_mono`,
  `BrOC.Disc.aemeasurable_localMaximal_disc`) were deleted by the M12–M17 fixer. These signatures are kept.
- **M05.** None. The general `bdist` / `IsC2Domain` lemmas are M05's. `Basic.lean` keeps only what M05 does not
  state.
