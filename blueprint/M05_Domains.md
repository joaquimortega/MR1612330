# M05 — Geometry of bounded `C²` domains and of the distance to the boundary

**Paper pages.** §3, journal pp. 575–580 (PDF pp. 6–11): the facts about `δ(x) = dist(x, ∂Ω)` used
in §3.2 (p. 575: "`δ(x) ≃ δ(y)` whenever `|x − y| ≤ λδ(x)`"; p. 576: the Besicovitch covering
argument), §3.3 (p. 577: "if `y ∈ B_x` then `δ(x) ≃ δ(y)`"), §3.4 (p. 578: tubular neighbourhood,
closest point `p(x)`, reflected point `z = 2p(x) − x`), §3.5 (p. 580: `B(x, τδ(x)) ⊂ B(y, εδ(y))`,
`ε = 2τ/(1 − τ)`), and the proof of Theorem 3.4 (p. 580: tubular coordinates; replaced in M08 by a
Schur test with weights `δ^{−a}`, which needs the boundary integrability of §4 below).

**Lean files.** `BrunaOrtegaCerda/Domain/Distance.lean`, `BrunaOrtegaCerda/Domain/Balls.lean`,
`BrunaOrtegaCerda/Domain/Boundary.lean` (new: split off from the planned three files, it holds the
packing/tube/integrability part), `BrunaOrtegaCerda/Domain/Covering.lean`.
Import graph: `Defs ← Distance ← Balls ← Boundary`, `Distance ← Covering`.

**Depends on.**
- M00 (`Defs.lean` only): `BrOC.bdist`, `BrOC.IsC2Domain`. Nothing from `Basic.lean`.
- Mathlib (main tools): `Metric.infDist` API (`Metric.lipschitz_infDist_pt`,
  `Metric.infDist_le_infDist_add_dist`, `Metric.ball_infDist_compl_subset`,
  `Metric.infDist_le_dist_of_mem`, `Metric.le_infDist`, `Metric.infDist_pos_iff_notMem_closure`),
  `exists_mem_frontier_infDist_compl_eq_dist`, `disjoint_ball_ball_iff`, `ball_disjoint_ball`,
  `ball_subset_ball'`, `Convex.norm_image_sub_le_of_norm_fderiv_le`,
  `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`, `ContDiff.fderiv_right`,
  `ContDiff.continuous_fderiv`, `IsCompact.cthickening`, `IsCompact.exists_bound_of_continuousOn`,
  `IsCompact.exists_isMinOn`, `frontier_lt_subset_eq`, `InnerProductSpace.toDual`
  (`InnerProductSpace.toDual_symm_apply`), `norm_add_sq_real`, `norm_sub_sq_real`,
  `abs_real_inner_le_norm`, `ContinuousOn.measurable_piecewise`,
  `LipschitzOnWith.of_dist_le_mul`, `finite_cover_balls_of_compact`, `Finset.exists_max_image`,
  `MeasureTheory.Measure.addHaar_ball_of_pos`, `measure_biUnion_finset`,
  `measure_biUnion_finset_le`, `lintegral_tsum`, `lintegral_finsetSum'`, `lintegral_iUnion_le`,
  `lintegral_mono_set`, `ENNReal.tsum_geometric`, `tsum_eq_iSup_sum` (`ENNReal.tsum_eq_iSup_sum` is
  deprecated), `le_lintegral_add`, `lintegral_const_mul'`,
  `ENNReal.ofReal_rpow_of_pos`, `exists_nat_pow_near`, `exists_nat_pow_near_of_lt_one`,
  `Besicovitch.exist_disjoint_covering_families`, `HasBesicovitchCovering.no_satelliteConfig`,
  `Set.PairwiseDisjoint.countable_of_isOpen`, `Set.InjOn.pairwiseDisjoint_image`.

**Provides** (used by M06, M07, M08, M09, M10):
- `Distance.lean`: `lipschitzWith_bdist`, `continuous_bdist`, `measurable_bdist`, `bdist_nonneg`,
  `bdist_le_bdist_add_dist`, `bdist_eq_zero_of_notMem`, `bdist_le_dist_of_notMem`,
  `ball_subset_of_le_one`, `bdist_pos_iff`, `bdist_pos`, `bdist_comparable`,
  `ball_subset_ball_of_dist_lt`, `setOf_dist_lt_subset_ball`, `setOf_le_bdist_subset`,
  `bdist_le_diam`, `isCompact_setOf_le_bdist`, `exists_mem_frontier_dist_eq_bdist`, `nearestPt`,
  `nearestPt_mem_frontier`, `dist_nearestPt`, `card_mul_pow_le_of_pairwiseDisjoint` (packing by
  volume).
- `Balls.lean`: `HasUniformBalls`, `HasUniformBalls.mono`, `IsC2Domain.isOpen`,
  `IsC2Domain.isBounded`, `IsC2Domain.ne_univ`, `IsC2Domain.isCompact_closure`,
  `IsC2Domain.exists_hasUniformBalls`, `sub_eq_bdist_smul_of_disjoint`,
  `HasUniformBalls.dist_le_two_mul`, `bdist_sub_smul`, `HasUniformBalls.lipschitzOnWith_nearestPt`,
  `HasUniformBalls.exists_reflection`, `IsC2Domain.exists_reflection` (helpers:
  `exists_pos_le_of_isCompact`, `exists_taylor_bound`, `balls_of_inner_taylor`,
  `uniformBalls_of_taylor`).
- `Boundary.lean`: `IsC2Domain.lintegral_bdist_rpow_neg_le`, `IsC2Domain.lintegral_compl_ball_le`,
  `IsC2Domain.lintegral_ball_edist_le`, the generic dyadic lemmas
  `lintegral_compl_ball_le_of_ball`, `lintegral_ball_le_of_ball`, and
  `HasUniformBalls.volume_tube_le`, `HasUniformBalls.lintegral_bdist_rpow_neg_le`
  (helpers: `ofReal_rpow_neg_le_tsum_Iic`, `ofReal_rpow_neg_le_tsum_Iio`,
  `tsum_ofReal_mul_geometric`, `exists_finset_separated_cover`,
  `HasUniformBalls.dist_lt_of_mem_ball_sub_smul`, `HasUniformBalls.card_le_of_separated`,
  `HasUniformBalls.lintegral_bdist_rpow_neg_le_of_le`).
- `Covering.lean`: `BesicovitchFamilies` (structure), `exists_besicovitchFamilies`,
  `BesicovitchFamilies.pairwiseDisjoint_ball`, `BesicovitchFamilies.lintegral_le`,
  `BesicovitchFamilies.lintegral_le_of_forall_ball`, `tsum_indicator_ball_le`,
  `tsum_lintegral_ball_le`.

Notation: `n = finrank ℝ E`, `δ = bdist Ω` (`δ(x) = infDist x Ωᶜ`), `B(x, r) = ball x r` (open),
`|B₁| = volume (ball (0 : E) 1) ∈ (0, ∞)`, `⟪·,·⟫` the real inner product.

---

## 0. Overview

The paper assumes a *smooth* bounded domain and uses its tubular neighbourhood: the closest-point
projection `p : U → ∂Ω` is `C^∞`, `p(x)` is unique, `z = 2p(x) − x` is the reflected point
(p. 578), and Theorem 3.4 is proved in tubular coordinates with Hardy's inequality (p. 580).
The formalization (README §1, §2.6–2.7) works with **bounded `C²` domains**
(`IsC2Domain Ω`: `Ω = {ρ < 0}`, `ρ ∈ C²`, `∇ρ ≠ 0` on `{ρ = 0}`) and never uses tubular
coordinates. Everything is derived from one elementary geometric property:

> **Uniform two-sided ball condition** `HasUniformBalls Ω R`: for every `ξ ∈ ∂Ω` there is a unit
> vector `ν` with `B(ξ − Rν, R) ⊆ Ω` and `B(ξ + Rν, R) ∩ Ω = ∅`.

1. (`Balls.lean`, §2) `IsC2Domain Ω ⇒ ∃ R > 0, HasUniformBalls Ω R`, by a first-order Taylor
   estimate with a uniform bound `M` on `D²ρ` near `∂Ω` and a uniform lower bound `m` on `|∇ρ|` on
   `∂Ω`, with `R = min(1/2, m/(4(M+1)))`.
2. (`Distance.lean`, §1) Elementary properties of `δ` valid for every set: `1`-Lipschitz,
   comparability `(1 − τ)δ(x) ≤ δ(y) ≤ (1 + τ)δ(x)` for `|x − y| ≤ τδ(x)`, the ball inclusions
   used on pp. 576, 577, 580, compactness of `{δ ≥ ε}`, closest boundary points.
3. (`Balls.lean`, §3) Geometry under the ball condition: *tangency* (`p − x = δ(x)ν` for a closest
   point `p` of `x` and the normal `ν` at `p`), *Federer's Lipschitz estimate*
   `|p − p'| ≤ 2|x − x'|` for closest points when `δ(x), δ(x') ≤ R/2`, *normal segments*
   `δ(ξ − hν) = h` for `0 ≤ h ≤ R`, and the **reflected point**: a measurable `z : E → E` with
   `|x − z(x)| = 2δ(x)` and `|z(x) − y| ≥ δ(x)` for all `y ∈ Ω`, whenever `δ(x) ≤ R/2`.
   (Instead of the paper's unique `C^∞` projection we only need *a* closest point and the
   Lipschitz estimate, which also gives the measurability of `z` needed for Fubini in M08.)
4. (`Boundary.lean`, §4) **Boundary integrability** (not in the paper; needed by the Schur-test
   proof of Theorem 3.4 in M08): for `0 ≤ s < 1`,
   `∫_{B(x, r) ∩ Ω} δ^{−s} ≤ C r^{n−s}` for **all** `x ∈ E`, `r > 0`.
   Route: packing (a `t`-separated subset of `∂Ω ∩ B̄(x₀, r)` has `≤ 24ⁿ(r/t)^{n−1}` points: the
   `≈ 4r/t` disjoint balls `B(ξ − (kt/4)ν, t/8)` on each inner normal segment lie in `B(x₀, 3r)`,
   and balls on segments of different `ξ`'s are disjoint by the Lipschitz estimate), the tube
   estimate `|{y ∈ B(x₀, r) ∩ Ω : δ(y) ≤ t}| ≤ C t r^{n−1}`, and a dyadic decomposition in the
   values of `δ`. Two generic dyadic lemmas then give the tail integral
   `∫_{Ω∖B(x,ρ)} |x−y|^{−n−β} δ^{−s} ≲ ρ^{−β−s}` and the kernel integral
   `∫_{B(x,ρ)∩Ω} |x−y|^{γ−n} δ^{−s} ≲ ρ^{γ−s}` (`s < γ ≤ n`) used in the Schur test.
5. (`Covering.lean`, §5) The covering of p. 576: Besicovitch families of disjoint balls
   `B(x, τδ(x))` covering `Ω` (`BesicovitchFamilies`), bounded overlap of the enlarged balls
   `B(x, κτδ(x))` inside one family (`((κ+1)(1+κτ)/(1−κτ))ⁿ`; the paper has `κ = 3`), and the
   resulting local-to-global inequality `BesicovitchFamilies.lintegral_le_of_forall_ball`.

**Design choices (deviations from the task list, with reasons).**
- The ball condition is stated with an *existential* unit vector `ν` rather than
  `ν = ∇ρ(ξ)/|∇ρ(ξ)|`: no user needs the gradient form (the reflected point, the packing argument
  and the covering only use `‖ν‖ = 1` and the two balls), the defining function `ρ` is
  existentially bound inside `IsC2Domain` (so a statement mentioning `∇ρ` would have to re-quantify
  over `ρ`), and the existential form is preserved under shrinking the radius
  (`HasUniformBalls.mono`) and is directly checkable for model domains (e.g. the unit ball with
  `R = 1`). Tangency (3.1) shows that the normal at a closest point is in any case forced:
  `ν = (p − x)/δ(x)`.
- `frontier Ω ⊆ {ρ = 0}` is used only inside the proof of `IsC2Domain.exists_hasUniformBalls`
  (one line, `frontier_lt_subset_eq`), for the same reason (`ρ` is not available outside).
- The reflected point is provided as a **measurable function** `z : E → E` (not only pointwise
  existence) because M08 integrates the kernel `k(x, y)` built from `z(x)` in `x` (Fubini).
- The boundary estimate is proved for **every** `s ∈ [0, 1)` and every centre `x ∈ E`, `r > 0`,
  with the tube exponent `θ = 1`.
- The covering is packaged as a structure `BesicovitchFamilies` plus a ready-made
  local-to-global inequality, which is the form in which M06 uses it.
- All four files are `module`s (`@[expose] public noncomputable section`), so that both `module`
  and plain files can import them: a `module` cannot import a plain file (checked: "cannot import
  non-`module` … from `module`"), and M06 and other consumers may be modules. (The root
  `BrunaOrtegaCerda.lean` is a **plain** file, README §2.9; rv2 F6.)

**Hypothesis conventions.** Lemmas about `δ` are stated for arbitrary sets (or open sets
`Ω ≠ univ`) to keep hypotheses minimal; users with `hΩ : IsC2Domain Ω` and `[Nontrivial E]` pass
`hΩ.isOpen`, `hΩ.isBounded`, `hΩ.ne_univ`. `[Nontrivial E]` (equivalently `n ≥ 1`) is needed
whenever `Ω ≠ univ` is derived from boundedness; users with `hn : 2 ≤ finrank ℝ E` get it from
`Module.nontrivial_of_finrank_pos (by omega)`. Metric-only lemmas have only
`[NormedAddCommGroup E]`; instances `[FiniteDimensional ℝ E]`, `[MeasurableSpace E]`,
`[BorelSpace E]` appear only where needed (so that no `unusedSectionVars` warning appears once
the proofs are written). The only lemma whose *proof* needs Lebesgue measure but whose *statement*
does not is `card_mul_pow_le_of_pairwiseDisjoint` (§1.6); it uses the local instances
`letI : MeasurableSpace E := borel E; haveI : BorelSpace E := ⟨rfl⟩` inside its proof.
`HasUniformBalls.card_le_of_separated` and `tsum_indicator_ball_le` reach the measure only through §1.6, so they
need no local instances (rv2 F7).

---

## 1. `Domain/Distance.lean`: elementary properties of `δ`

All of §1.1–1.3 holds for every set `Ω` in a normed group, with `δ(x) = infDist x Ωᶜ`; recall
`infDist x ∅ = 0`.

### 1.1 `lipschitzWith_bdist`, `continuous_bdist`, `measurable_bdist`, `bdist_nonneg`, `bdist_le_bdist_add_dist`

- `lipschitzWith_bdist Ω : LipschitzWith 1 (bdist Ω)`: `Metric.lipschitz_infDist_pt (Ωᶜ)`
  (unfold `bdist`).
- `continuous_bdist`: `(lipschitzWith_bdist Ω).continuous` (or `Metric.continuous_infDist_pt`).
- `measurable_bdist`: `(continuous_bdist Ω).measurable` (needs `[OpensMeasurableSpace E]`).
- `bdist_nonneg`: `Metric.infDist_nonneg`.
- `bdist_le_bdist_add_dist Ω x y : δ(y) ≤ δ(x) + dist x y`: `Metric.infDist_le_infDist_add_dist`
  gives `infDist y s ≤ infDist x s + dist y x`; rewrite `dist_comm`.

### 1.2 `bdist_eq_zero_of_notMem`, `bdist_le_dist_of_notMem`, `ball_subset_of_le_one`, `bdist_pos_iff`, `bdist_pos`

- `bdist_eq_zero_of_notMem (hx : x ∉ Ω) : δ(x) = 0`: `Metric.infDist_zero_of_mem (hx : x ∈ Ωᶜ)`.
- `bdist_le_dist_of_notMem (hy : y ∉ Ω) x : δ(x) ≤ dist x y`: `Metric.infDist_le_dist_of_mem`.
- `ball_subset_of_le_one (hc : c ≤ 1) x : B(x, cδ(x)) ⊆ Ω`. Since `δ(x) ≥ 0` and `c ≤ 1`,
  `cδ(x) ≤ δ(x)` (`mul_le_of_le_one_left`, or `mul_le_mul_of_nonneg_right hc` and `one_mul`;
  this also covers `c < 0`), so `B(x, cδ(x)) ⊆ B(x, δ(x))` (`ball_subset_ball`) `⊆ Ω`
  (`Metric.ball_infDist_compl_subset`, which states `ball x (infDist x sᶜ) ⊆ s`).
- `bdist_pos_iff (hΩo : IsOpen Ω) (hne : Ω ≠ univ) : 0 < δ(x) ↔ x ∈ Ω`. `Ωᶜ` is nonempty
  (`nonempty_compl.2 hne`), so `Metric.infDist_pos_iff_notMem_closure` gives
  `0 < δ(x) ↔ x ∉ closure Ωᶜ`; `closure Ωᶜ = Ωᶜ` (`hΩo.isClosed_compl.closure_eq`), so this is
  `x ∉ Ωᶜ ↔ x ∈ Ω`.
- `bdist_pos`: from `bdist_pos_iff` (already proved in the scaffold).

### 1.3 `bdist_comparable`, `ball_subset_ball_of_dist_lt`, `setOf_dist_lt_subset_ball`, `setOf_le_bdist_subset`

- `bdist_comparable (h : dist x y ≤ τ δ(x)) : (1 − τ)δ(x) ≤ δ(y) ∧ δ(y) ≤ (1 + τ)δ(x)`.
  From 1.1: `δ(x) ≤ δ(y) + dist y x = δ(y) + dist x y ≤ δ(y) + τδ(x)` gives the first; and
  `δ(y) ≤ δ(x) + dist x y ≤ δ(x) + τδ(x)` the second. `linarith`. (No sign condition on `τ`.)
  This is the paper's "`δ(x) ≃ δ(y)` whenever `|x − y| ≤ λδ(x)`" (p. 575) and "if `y ∈ B_x` then
  `δ(x) ≃ δ(y)`" (p. 577), with explicit constants `1 ± λ`.
- `ball_subset_ball_of_dist_lt (ha : a < 1) (h : dist x y < a δ(x)) :
  B(x, bδ(x)) ⊆ B(y, (a + b)/(1 − a) · δ(y))`.
  Let `w ∈ B(x, bδ(x))`, i.e. `dist w x < bδ(x)`. Since `0 ≤ dist x y < aδ(x)` and
  `0 ≤ dist w x < bδ(x)`, we have `aδ(x) > 0`, `bδ(x) > 0`; with `δ(x) ≥ 0` this forces
  `δ(x) > 0`, `a > 0`, `b > 0` (`nlinarith` from `0 ≤ dist`, `0 ≤ δ(x)`). By `bdist_comparable` with
  `τ = a` (using `h.le`): `(1 − a)δ(x) ≤ δ(y)`, so `δ(x) ≤ δ(y)/(1 − a)` (`1 − a > 0`). Then
  `dist w y ≤ dist w x + dist x y < (a + b)δ(x) ≤ (a + b)/(1 − a) · δ(y)` (multiply
  `δ(x) ≤ δ(y)/(1−a)` by `a + b > 0`). Use `div_mul_eq_mul_div`, `le_div_iff₀`.
  With `a = b = τ` this is `B(x, τδ(x)) ⊂ B(y, εδ(y))`, `ε = 2τ/(1 − τ)` (p. 580, for `x ∈ E`,
  i.e. `y ∈ B(x, τδ(x))`, which is `dist y x < τδ(x)`); with `a = b = ε`,
  `B(y, εδ(y)) ⊂ B(x, λδ(x))` for `x ∈ B(y, εδ(y))`, `λ = 2ε/(1 − ε)` (p. 580, the set `F`).
- `setOf_dist_lt_subset_ball (hτ : τ < 1) y : {x | dist x y < τδ(x)} ⊆ B(y, τ/(1 − τ) · δ(y))`.
  For such `x`: `τδ(x) > 0`, so `τ > 0`, `δ(x) > 0`; `bdist_comparable` (with `dist x y ≤ τδ(x)`)
  gives `(1 − τ)δ(x) ≤ δ(y)`, hence `dist y x = dist x y < τδ(x) ≤ τδ(y)/(1 − τ)`.
  (M07 uses this for Fubini: `{x : y ∈ B(x, τδ(x))} ⊆ B(y, τδ(y)/(1−τ))`, and `δ(x) ≥ δ(y)/(1+τ)`
  on that set by `bdist_comparable`.)
- `setOf_le_bdist_subset (hε : 0 < ε) : {x | ε ≤ δ(x)} ⊆ Ω`: if `x ∉ Ω` then `δ(x) = 0 < ε`
  (`bdist_eq_zero_of_notMem`), contradiction.

### 1.4 `nearestPt` (definition, in the metric section)

`nearestPt Ω x := if h : ∃ p ∈ frontier Ω, dist x p = δ(x) then h.choose else x`
(implemented in the scaffold with `open Classical in`).

### 1.5 Finite-dimensional section (`[NormedSpace ℝ E] [FiniteDimensional ℝ E]`)

- `exists_mem_frontier_dist_eq_bdist (hne : Ω ≠ univ) (hx : x ∈ Ω) :
  ∃ p ∈ frontier Ω, dist x p = δ(x)`: Mathlib `exists_mem_frontier_infDist_compl_eq_dist hx hne`
  gives `∃ y ∈ frontier Ω, infDist x Ωᶜ = dist x y`; flip the equality.
- `nearestPt_mem_frontier`, `dist_nearestPt`: unfold `nearestPt`, `rw [dif_pos h]` with
  `h := exists_mem_frontier_dist_eq_bdist hne hx`, then `h.choose_spec.1`, `h.choose_spec.2`.
- `bdist_le_diam (hΩb : IsBounded Ω) x : δ(x) ≤ diam Ω`. Cases:
  (i) `x ∉ Ω`: `δ(x) = 0 ≤ diam Ω` (`Metric.diam_nonneg`).
  (ii) `x ∈ Ω`, `Ω = univ`: `Ωᶜ = ∅`, `δ(x) = infDist x ∅ = 0` (`Metric.infDist_empty`).
  (iii) `x ∈ Ω ≠ univ`: take `p` from `exists_mem_frontier_dist_eq_bdist`; `p ∈ frontier Ω ⊆
  closure Ω` (`frontier_subset_closure`), `x ∈ closure Ω`, so
  `δ(x) = dist x p ≤ diam (closure Ω)` (`Metric.dist_le_diam_of_mem hΩb.closure`) `= diam Ω`
  (`Metric.diam_closure`).
- `isCompact_setOf_le_bdist (hΩb) (hε : 0 < ε) : IsCompact {x | ε ≤ δ(x)}`: the set is closed
  (`isClosed_le continuous_const (continuous_bdist Ω)`) and bounded (contained in `Ω` by
  `setOf_le_bdist_subset`, `hΩb.subset`); `Metric.isCompact_of_isClosed_isBounded` (`E` is proper:
  `FiniteDimensional.proper_real`).

### 1.6 `card_mul_pow_le_of_pairwiseDisjoint` (packing by volume; section `[InnerProductSpace ℝ E] [FiniteDimensional ℝ E]`)

Statement: `I : Finset ι`, balls `B(c i, r i)`, `ρ ≤ r i` (`ρ > 0`), pairwise disjoint on `I`, all
contained in `B(y, P)` (`P ≥ 0`) ⇒ `(#I : ℝ) · ρⁿ ≤ Pⁿ`.

Proof. Inside the proof `letI : MeasurableSpace E := borel E; haveI : BorelSpace E := ⟨rfl⟩`
(then `volume` is the Lebesgue measure of the inner product space, an add-Haar measure).
1. If `I = ∅`: `0 ≤ Pⁿ` (`pow_nonneg hP`).
2. Otherwise pick `i ∈ I`; `c i ∈ B(c i, r i) ⊆ B(y, P)` (radius `r i ≥ ρ > 0`), so `P > 0`.
3. `V := volume (ball (0:E) 1)`, `0 < V < ∞` (`measure_ball_pos`, `measure_ball_lt_top`).
   For `t > 0`, `volume (ball x t) = ofReal (tⁿ) * V` (`Measure.addHaar_ball_of_pos`).
4. `∑_{i∈I} volume (B(c i, r i)) = volume (⋃_{i∈I} B(c i, r i))` (`measure_biUnion_finset hdisj`,
   `measurableSet_ball`) `≤ volume (B(y, P))` (`measure_mono`, `Set.iUnion₂_subset hsub`).
   Each term is `≥ volume (B(c i, ρ)) = ofReal(ρⁿ) V` (`measure_mono`, `ball_subset_ball`).
   Hence `#I · ofReal(ρⁿ) · V ≤ ofReal(Pⁿ) · V` (`Finset.sum_le_sum`, `Finset.sum_const`,
   `nsmul_eq_mul`).
5. Cancel `V` (`ENNReal.mul_le_mul_iff_right` / `ENNReal.mul_le_mul_iff_left`, which cancel a factor
   `≠ 0, ≠ ⊤`; check which side the factor is on), write
   `#I · ofReal(ρⁿ) = ofReal(#I · ρⁿ)` (`ENNReal.ofReal_mul`, `ENNReal.ofReal_natCast`), and
   conclude with `ENNReal.ofReal_le_ofReal_iff (pow_nonneg hP _)`.

Used in 4.2 (equal radii `t/8`, `P = 3r`) and 5.3 (radii `τδ(x) ≥ τδ(y)/(1+κτ)`,
`P = (κ+1)τδ(y)/(1−κτ)`).

---

## 2. `Domain/Balls.lean`, part A: from the defining function to the ball condition

Section variables: `[NormedAddCommGroup E] [InnerProductSpace ℝ E]`; the lemmas 2.4–2.7 are in
`section FiniteDimensional` (`variable [FiniteDimensional ℝ E]`).

### 2.1 `HasUniformBalls` (definition), `HasUniformBalls.mono`

`HasUniformBalls Ω R := ∀ ξ ∈ frontier Ω, ∃ ν, ‖ν‖ = 1 ∧ B(ξ − Rν, R) ⊆ Ω ∧
Disjoint (B(ξ + Rν, R)) Ω`.

`mono (hR' : R' ≤ R)`: for `ξ` take the same `ν`. `dist (ξ − R'ν) (ξ − Rν) = ‖(R − R')ν‖ =
R − R'` (`norm_smul`, `‖ν‖ = 1`, `R − R' ≥ 0`), so `R' + dist(...) = R ≤ R` and
`ball_subset_ball'` gives `B(ξ − R'ν, R') ⊆ B(ξ − Rν, R) ⊆ Ω`. Likewise
`B(ξ + R'ν, R') ⊆ B(ξ + Rν, R)`, and `Disjoint.mono_left`.

### 2.2 `IsC2Domain.isOpen`, `IsC2Domain.isBounded`, `IsC2Domain.ne_univ`, `IsC2Domain.isCompact_closure`

- `isOpen`: `obtain ⟨-, ρ, hρ, rfl, -⟩ := hΩ`; `isOpen_lt hρ.continuous continuous_const`
  (`ContDiff.continuous`).
- `isBounded`: `hΩ.1` (done).
- `ne_univ [Nontrivial E]`: if `Ω = univ` then `univ` is bounded, contradicting
  `NormedSpace.unbounded_univ ℝ E`.
- `isCompact_closure [FiniteDimensional ℝ E]`: `hΩ.1.isCompact_closure` (bounded sets of a proper
  space have compact closure: `Bornology.IsBounded.isCompact_closure`).

### 2.3 `exists_pos_le_of_isCompact` (generic helper)

`K` compact, `g` continuous on `K`, `g > 0` on `K` ⇒ `∃ m > 0, ∀ x ∈ K, m ≤ g x`.
If `K = ∅` take `m = 1`. Otherwise `IsCompact.exists_isMinOn hK hne hg` gives `x₀ ∈ K` with
`g x₀ ≤ g x` for `x ∈ K` (`IsMinOn`); take `m = g x₀ > 0`.

### 2.4 `exists_taylor_bound` (helper)

Statement: `ρ ∈ C²`, `K` compact ⇒ `∃ M ≥ 0, ∀ ξ ∈ K, ∀ y, dist y ξ ≤ 1 →
|ρ(y) − ρ(ξ) − Dρ(ξ)(y − ξ)| ≤ M‖y − ξ‖²`.

Proof.
1. `hρ1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (m := 1) (by norm_num)` (the side condition
   is `1 + 1 ≤ 2` in `WithTop ℕ∞`). Hence `fderiv ℝ ρ` is differentiable
   (`hρ1.differentiable one_ne_zero`) and `D2 := fderiv ℝ (fderiv ℝ ρ)` is continuous
   (`hρ1.continuous_fderiv one_ne_zero`). Also `ρ` is differentiable
   (`hρ.differentiable two_ne_zero`, or `(by norm_num)`).
2. `K₁ := cthickening 1 K` is compact (`hK.cthickening`, needs `ProperSpace E`, from
   `FiniteDimensional`). `IsCompact.exists_bound_of_continuousOn hK₁ hD2.continuousOn` gives `C`
   with `‖D2 x‖ ≤ C` on `K₁`. Put `M := max C 0`.
3. Fix `ξ ∈ K`. `B := closedBall ξ 1 ⊆ K₁` (`Metric.closedBall_subset_cthickening hξ 1`), convex
   (`convex_closedBall`). For `w ∈ B`:
   `‖fderiv ρ w − fderiv ρ ξ‖ ≤ M ‖w − ξ‖` by `Convex.norm_image_sub_le_of_norm_fderiv_le`
   applied to `f = fderiv ℝ ρ` on `B` (derivative bound `‖D2 x‖ ≤ C ≤ M` for `x ∈ B ⊆ K₁`).
4. Fix `y` with `dist y ξ ≤ 1`; `r := ‖y − ξ‖ ≤ 1`, `B' := closedBall ξ r ⊆ B`, convex,
   `ξ, y ∈ B'`. Let `φ w := ρ w − fderiv ℝ ρ ξ (w − ξ)`. It has derivative
   `φ' w := fderiv ℝ ρ w − fderiv ℝ ρ ξ` at every `w`
   (`(hρdiff w).hasFDerivAt.sub ((fderiv ℝ ρ ξ).hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const ξ))`,
   then `simp`), and for `w ∈ B'`: `‖φ' w‖ ≤ M‖w − ξ‖ ≤ M r` (step 3, `w ∈ B' ⊆ B`).
   `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le` gives `‖φ y − φ ξ‖ ≤ M r · ‖y − ξ‖ =
   M‖y − ξ‖²`. Since `φ ξ = ρ ξ` and `φ y − φ ξ = ρ y − ρ ξ − Dρ(ξ)(y − ξ)`, done (`Real.norm_eq_abs`,
   `sq`).

(The constant is `M` rather than `M/2`; this only changes `R`.)

### 2.5 `balls_of_inner_taylor` (helper, no finite dimension) and `uniformBalls_of_taylor` (helper)

**`balls_of_inner_taylor`.** Hypotheses: `0 ≤ M`, `R ≤ 1/2`, `2MR < G`, `‖ν‖ = 1`, `ρ(ξ) = 0`,
`Dρ(ξ) h = G ⟪ν, h⟫` for all `h` (`hD`), Taylor bound
`|ρ(y) − ρ(ξ) − Dρ(ξ)(y − ξ)| ≤ M‖y − ξ‖²` for `dist y ξ ≤ 1`.
Conclusion: `B(ξ − Rν, R) ⊆ {ρ < 0} ∧ Disjoint (B(ξ + Rν, R)) {ρ < 0}`.
(If `R ≤ 0` both balls are empty; the computation below uses only a point of the ball.)
1. *Interior ball.* Let `y ∈ B(ξ − Rν, R)`; `w := y − (ξ − Rν)`, `‖w‖ < R`; `h := y − ξ = w − Rν`.
   - `‖h‖ ≤ ‖w‖ + R < 2R ≤ 1`, so the Taylor bound applies (`dist y ξ = ‖h‖`).
   - `a := R − ⟪ν, w⟫ > 0` since `|⟪ν, w⟫| ≤ ‖ν‖‖w‖ = ‖w‖ < R` (`abs_real_inner_le_norm`).
   - `Dρ(ξ)h = G(⟪ν, w⟫ − R) = −G a` (`hD`, `inner_sub_right`, `inner_smul_right`,
     `real_inner_self_eq_norm_sq`, `‖ν‖ = 1`).
   - `‖h‖² = ‖w‖² − 2R⟪w, ν⟫ + R² < 2R a` (`norm_sub_sq_real`, `inner_smul_right`,
     `real_inner_comm`, `‖w‖² < R²`).
   - `ρ(y) = ρ(y) − ρ(ξ) ≤ Dρ(ξ)h + M‖h‖² ≤ −G a + 2MR a = −a (G − 2MR) < 0`
     (`abs_le`; `M ≥ 0` gives `M‖h‖² ≤ M·2Ra`; `G > 2MR`, `a > 0`). `nlinarith` with these facts.
2. *Exterior ball.* Let `y ∈ B(ξ + Rν, R)`; `w := y − (ξ + Rν)`, `h := y − ξ = w + Rν`,
   `a := R + ⟪ν, w⟫ > 0`, `Dρ(ξ)h = G a`, `‖h‖² = ‖w‖² + 2R⟪w,ν⟫ + R² < 2Ra` (`norm_add_sq_real`).
   `ρ(y) ≥ Dρ(ξ)h − M‖h‖² ≥ G a − 2MR a > 0`, so `y ∉ {ρ < 0}`. Conclude with
   `Set.disjoint_left`.

**`uniformBalls_of_taylor`** (`[FiniteDimensional ℝ E]`). Hypotheses: `0 ≤ M`, `0 ≤ R ≤ 1/2`,
`2MR < m`, `ρ(ξ) = 0`, `m ≤ ‖Dρ(ξ)‖`, Taylor bound. Conclusion:
`∃ ν, ‖ν‖ = 1 ∧ B(ξ − Rν, R) ⊆ {ρ < 0} ∧ Disjoint (B(ξ + Rν, R)) {ρ < 0}`.
1. `0 ≤ 2MR < m ≤ ‖Dρ(ξ)‖` (uses `0 ≤ R`, `0 ≤ M`), so `Dρ(ξ) ≠ 0`. Let
   `g := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ρ ξ)` (needs `CompleteSpace E`:
   `haveI := FiniteDimensional.completeSpace ℝ E`). Then `⟪g, h⟫ = Dρ(ξ) h` for all `h`
   (`InnerProductSpace.toDual_symm_apply`) and `G := ‖g‖ = ‖Dρ(ξ)‖ ≥ m`
   (`LinearIsometryEquiv.norm_map`), `G > 0`.
2. `ν := G⁻¹ • g`: `‖ν‖ = 1` (`norm_smul`, `inv_mul_cancel₀`) and
   `Dρ(ξ) h = ⟪g, h⟫ = G ⟪ν, h⟫` (`inner_smul_left`, `G • ν = g`).
3. Apply `balls_of_inner_taylor` (`2MR < m ≤ G`).

### 2.6 `IsC2Domain.exists_hasUniformBalls` (main result of part A)

Proof. `obtain ⟨hb, ρ, hρ, hΩρ, hgrad⟩ := hΩ` (keep `hΩ` for `hΩ.isCompact_closure`).
1. `frontier Ω ⊆ {ρ = 0}`: `hΩρ ▸ frontier_lt_subset_eq hρ.continuous continuous_const`.
2. `K := frontier Ω` is compact: `hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier
   frontier_subset_closure`.
3. `m`: apply `exists_pos_le_of_isCompact` to `K` and `g x := ‖fderiv ℝ ρ x‖`, continuous by
   `(hρ.continuous_fderiv (by norm_num)).norm`; positive on `K` by 1 and `hgrad`
   (`norm_pos_iff`). Get `m > 0` with `m ≤ ‖Dρ(ξ)‖` on `∂Ω`.
4. `M ≥ 0` from `exists_taylor_bound hρ hK`.
5. `R := min (1/2) (m / (4 * (M + 1)))`. Then `R > 0`, `R ≤ 1/2`, and
   `2MR ≤ 2M · m/(4(M+1)) = (m/2)·M/(M+1) < m` (since `M/(M+1) < 1`, `m > 0`; `field_simp`,
   `nlinarith`).
6. For `ξ ∈ frontier Ω`: `uniformBalls_of_taylor` (with `ρ ξ = 0` from 1, `0 ≤ R`) gives `ν`;
   rewrite `{x | ρ x < 0} = Ω` (`hΩρ`).

---

## 3. `Domain/Balls.lean`, part B: closest points and the reflected point

### 3.1 `sub_eq_bdist_smul_of_disjoint` (tangency)

Statement: `0 < R`, `‖ν‖ = 1`, `dist x p = δ(x)`, `Disjoint (B(p + Rν, R)) Ω` ⇒ `p − x = δ(x)•ν`.

Proof. Write `δ = δ(x) ≥ 0`.
- If `δ = 0`: `dist x p = 0`, so `p = x` (`dist_eq_zero`), both sides are `0` (`zero_smul`,
  `sub_self`).
- If `δ > 0`: `B(x, δ) ⊆ Ω` (`Metric.ball_infDist_compl_subset`), so
  `Disjoint (B(p + Rν, R)) (B(x, δ))` (`Disjoint.mono_right`), and `disjoint_ball_ball_iff hR hδ`
  gives `R + δ ≤ dist (p + Rν) x = ‖(p − x) + Rν‖`. Square (both sides `≥ 0`, `pow_le_pow_left₀`)
  and expand with `norm_add_sq_real`, `‖p − x‖ = δ` (`dist_eq_norm`, `dist_comm`),
  `⟪p − x, Rν⟫ = R⟪p − x, ν⟫`, `‖Rν‖ = R`:
  `(R + δ)² ≤ δ² + 2R⟪p − x, ν⟫ + R²`, i.e. `δ ≤ ⟪p − x, ν⟫` (divide by `2R > 0`).
  Then `‖p − x − δν‖² = ‖p − x‖² − 2δ⟪p − x, ν⟫ + δ² = 2δ² − 2δ⟪p − x, ν⟫ ≤ 0`
  (`norm_sub_sq_real`), so `‖p − x − δν‖ = 0` and `p − x = δν` (`sub_eq_zero`, `norm_eq_zero`,
  `sq_nonneg`, `nlinarith`).

Geometric meaning: the exterior ball at a closest point `p` of `x` is centred on the ray from `x`
through `p`; this is the "the line between `x` and `p(x)` is orthogonal to `∂Ω` at `p(x)`" of
p. 578.

### 3.2 `HasUniformBalls.dist_le_two_mul` (Federer)

Statement: `Ω` open, `0 < R`, `HasUniformBalls Ω R`, `p, p' ∈ ∂Ω`, `dist x p = δ(x)`,
`dist x' p' = δ(x')`, `δ(x), δ(x') ≤ R/2` ⇒ `dist p p' ≤ 2 dist x x'`.

Proof. Write `δ = δ(x)`, `δ' = δ(x')`, `D = ‖p − p'‖`.
1. Ball condition at `p`: `ν`, `‖ν‖ = 1`, `B(p − Rν, R) ⊆ Ω`, `Disjoint (B(p + Rν, R)) Ω`.
   Tangency (3.1): `p − x = δν`. Likewise `ν'` at `p'` and `p' − x' = δ'ν'`.
2. `p' ∉ Ω` (`hΩo.inter_frontier_eq`: `Ω ∩ frontier Ω = ∅`), so `p' ∉ B(p − Rν, R)`:
   `R ≤ ‖p' − p + Rν‖`. Squaring and expanding (`norm_add_sq_real`):
   `0 ≤ D² + 2R⟪p' − p, ν⟫`. Multiply by `δ ≥ 0` and use `δν = p − x`:
   `(A) 0 ≤ δD² + 2R⟪p' − p, p − x⟫`.
   Symmetrically `(B) 0 ≤ δ'D² + 2R⟪p − p', p' − x'⟫`.
3. `⟪p' − p, p − x⟫ + ⟪p − p', p' − x'⟫ = ⟪p' − p, (p − x) − (p' − x')⟫
   = ⟪p' − p, (p − p') + (x' − x)⟫ = −D² + ⟪p' − p, x' − x⟫`.
   Adding (A) and (B): `(2R − δ − δ')D² ≤ 2R⟪p' − p, x' − x⟫ ≤ 2R · D · ‖x' − x‖`
   (`real_inner_le_norm`).
4. `δ + δ' ≤ R`, so `R D² ≤ (2R − δ − δ')D² ≤ 2R D ‖x − x'‖`; divide by `R > 0`:
   `D² ≤ 2D‖x − x'‖`. If `D = 0` done; otherwise divide by `D > 0`. (`nlinarith` with
   `D ≥ 0` handles both: `D * (D − 2‖x−x'‖) ≤ 0`.)

### 3.3 `bdist_sub_smul` (normal segments)

Statement: `Ω` open, `ξ ∈ ∂Ω`, `‖ν‖ = 1`, `B(ξ − Rν, R) ⊆ Ω`, `0 ≤ h ≤ R` ⇒ `δ(ξ − hν) = h`.

Proof. `ξ ∉ Ω` (`hΩo.inter_frontier_eq`), so `Ωᶜ` is nonempty and
`δ(ξ − hν) ≤ dist (ξ − hν) ξ = ‖hν‖ = h` (`bdist_le_dist_of_notMem`, `norm_smul`, `abs_of_nonneg`).
Conversely `B(ξ − hν, h) ⊆ B(ξ − Rν, R) ⊆ Ω` (`ball_subset_ball'`: `h + dist (ξ − hν) (ξ − Rν) =
h + (R − h) = R`), so every `y ∈ Ωᶜ` has `dist (ξ − hν) y ≥ h` (else `y ∈ B(ξ − hν, h) ⊆ Ω`); hence
`h ≤ infDist (ξ − hν) Ωᶜ` (`Metric.le_infDist (nonempty)`). `le_antisymm`.
Note: then `ξ` is a closest boundary point of `ξ − hν` (`dist (ξ − hν) ξ = h = δ(ξ − hν)`), and for
`h > 0`, `ξ − hν ∈ Ω` (`bdist_pos_iff`, or directly `ball_infDist_compl_subset`).

### 3.4 `HasUniformBalls.lipschitzOnWith_nearestPt` (`[FiniteDimensional ℝ E]`)

`S := {x | x ∈ Ω ∧ δ(x) ≤ R/2}`. For `x, x' ∈ S`: `nearestPt Ω x ∈ ∂Ω` with
`dist x (nearestPt Ω x) = δ(x)` (`nearestPt_mem_frontier hne`, `dist_nearestPt hne`), same for
`x'`; by 3.2, `dist (nearestPt Ω x) (nearestPt Ω x') ≤ 2 dist x x'`. Conclude with
`LipschitzOnWith.of_dist_le_mul` (the constant is `(2 : ℝ≥0)`, coerced to `2 : ℝ`; `NNReal.coe_ofNat`).

### 3.5 `HasUniformBalls.exists_reflection`, `IsC2Domain.exists_reflection`

Statement (general): `Ω` open, `Ω ≠ univ`, `0 < R`, `HasUniformBalls Ω R` ⇒
`∃ z : E → E, Measurable z ∧ ∀ x ∈ Ω, δ(x) ≤ R/2 → dist x (z x) = 2δ(x) ∧ ∀ y ∈ Ω,
δ(x) ≤ dist (z x) y`.

Proof.
1. `S := {x | x ∈ Ω ∧ δ(x) ≤ R/2}` is measurable: `hΩo.measurableSet.inter
   (measurableSet_le (measurable_bdist Ω) measurable_const)`.
2. `z := S.piecewise (fun x ↦ (2 : ℝ) • nearestPt Ω x - x) id` (classical decidability).
   Measurable by `ContinuousOn.measurable_piecewise`: on `S` the map is continuous because
   `nearestPt Ω` is Lipschitz on `S` (3.4: `.continuousOn`, then `.const_smul`, `.sub
   continuousOn_id`); `id` is continuous on `Sᶜ`.
3. Fix `x ∈ Ω` with `δ := δ(x) ≤ R/2`, so `x ∈ S`, `z x = 2p − x` with `p := nearestPt Ω x ∈ ∂Ω`,
   `dist x p = δ` (`Set.piecewise_eq_of_mem`).
   - `dist x (2p − x) = ‖x − (2p − x)‖ = ‖2•(x − p)‖ = 2δ` (`dist_eq_norm`, `norm_smul`; write
     `x − (2•p − x) = (2:ℝ)•(x − p)` by `module`/`abel` after `two_smul`).
   - Ball condition at `p`: `ν` with `Disjoint (B(p + Rν, R)) Ω`; tangency (3.1): `p − x = δν`,
     hence `2p − x = p + δν`. For `y ∈ Ω`: suppose `dist (z x) y < δ`. Then
     `dist y (p + Rν) ≤ dist y (p + δν) + dist (p + δν) (p + Rν) < δ + (R − δ) = R`
     (`dist (p + δν) (p + Rν) = ‖(δ − R)ν‖ = R − δ` as `δ ≤ R`), so `y ∈ B(p + Rν, R)`, which is
     disjoint from `Ω` — contradiction. So `δ ≤ dist (z x) y`.

`IsC2Domain.exists_reflection [Nontrivial E]`: `obtain ⟨R, hR, hb⟩ := hΩ.exists_hasUniformBalls`;
`R₁ := R/2`; apply the general version with `hΩ.isOpen`, `hΩ.ne_univ`.

**Use in M08.** The kernel of Theorems 3.3/3.4 can be defined for all `x` as
`k(x, y) = Γ(x − y) − 1_{δ(x) ≤ R₁} · h_x(y)`, `h_x` = second-order Taylor polynomial of `Γ(· − y)`
at `z(x)` evaluated at `x`; it is jointly measurable since `z` is measurable. For `δ(x) ≤ R₁`:
`|x − z(x)| = 2δ(x)`, so every point `w` of the segment `[z(x), x]` has `|w − y| ≥ |x − y| − 2δ(x)
≥ |x − y|/3` when `|x − y| ≥ 3δ(x)`, and `|z(x) − y| ≥ δ(x)` for `y ∈ Ω` (so `h_x` is harmonic in
`y` on a neighbourhood of `Ω̄`'s test-function supports, and `|∇^j Γ(z(x) − y)| ≲ δ(x)^{2−n−j}`).
For `δ(x) > R₁` the uncorrected `Γ` suffices since `δ(x) ≥ R₁` there (paper: "it is enough to prove
the inequality for points `x` close to `∂Ω`").

---

## 4. `Domain/Boundary.lean`: integrability of `δ^{−s}` near the boundary

The real-variable helpers of 4.0 and the metric helper 4.1 come first (no `E`); then section
variables `[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]`, and from 4.3
on also `[MeasurableSpace E] [BorelSpace E]`. `|B₁| := volume (ball (0:E) 1)`; for `r > 0`,
`volume (ball x r) = ENNReal.ofReal (r ^ n) * |B₁|` (`Measure.addHaar_ball_of_pos`), and
`0 < |B₁| < ∞` (`measure_ball_pos`, `measure_ball_lt_top`).

### 4.0 Dyadic pointwise bounds and the geometric series

- `ofReal_rpow_neg_le_tsum_Iic (hκ : 0 ≤ κ) (hd : 0 < d) (hdr : d ≤ r)`:
  `ofReal d ^ (−κ) ≤ ∑' k, ofReal((2⁻¹^(k+1) r)^(−κ)) · (Iic (2⁻¹^k r)).indicator 1 d`.
  Proof: `exists_nat_pow_near_of_lt_one` (its conclusion is `y ^ (n + 1) < x ∧ x ≤ y ^ n`) with
  `x = d/r ∈ (0, 1]` (`div_pos`, `div_le_one`) and `y = 2⁻¹` gives `k` with
  `2⁻¹^(k+1) r < d ≤ 2⁻¹^k r` (`lt_div_iff₀`, `div_le_iff₀`). Then the `k`-th indicator is `1`
  (`Set.indicator_of_mem`, `Set.mem_Iic`) and, since `−κ ≤ 0` and `0 < 2⁻¹^(k+1) r ≤ d`,
  `d^(−κ) ≤ (2⁻¹^(k+1) r)^(−κ)` (`Real.rpow_le_rpow_of_nonpos`). So
  `ofReal d ^ (−κ) = ofReal (d^(−κ))` (`ENNReal.ofReal_rpow_of_pos hd`) `≤` the `k`-th term
  (`mul_one`, `ENNReal.ofReal_le_ofReal`) `≤` the sum (`ENNReal.le_tsum k`).
- `ofReal_rpow_neg_le_tsum_Iio (hγ : 0 ≤ γ) (hρ : 0 < ρ) (hρd : ρ ≤ d)`:
  `ofReal d ^ (−γ) ≤ ∑' k, ofReal((2^k ρ)^(−γ)) · (Iio (2^(k+1) ρ)).indicator 1 d`.
  Proof: `exists_nat_pow_near` (conclusion `y ^ n ≤ x ∧ x < y ^ (n + 1)`) with `x = d/ρ ≥ 1`,
  `y = 2` gives `k` with `2^k ρ ≤ d < 2^(k+1) ρ`; then as above.
- `tsum_ofReal_mul_geometric (hA : 0 ≤ A) (hq0 : 0 ≤ q) (hq1 : q < 1)`:
  `∑' k, ofReal (A qᵏ) = ofReal (A/(1 − q))`.
  Proof: `(ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hA (pow_nonneg hq0 k))
  ((summable_geometric_of_lt_one hq0 hq1).mul_left A)).symm`, then `tsum_mul_left`,
  `tsum_geometric_of_lt_one hq0 hq1`, `div_eq_mul_inv`.

### 4.1 `exists_finset_separated_cover` (generic helper, any metric space)

Statement: `S` compact, `t > 0` ⇒ `∃ F : Finset X, ↑F ⊆ S ∧ (F : Set X).Pairwise (t ≤ dist · ·) ∧
S ⊆ ⋃ ξ ∈ F, B(ξ, 2t)`.

Proof (greedy).
1. `finite_cover_balls_of_compact hS ht` gives `T ⊆ S` finite with `S ⊆ ⋃ η ∈ T, B(η, t)`; let
   `T' := hT.toFinset`.
2. `𝒢 := T'.powerset.filter (fun G ↦ (G : Set X).Pairwise (t ≤ dist · ·))` is nonempty (`∅ ∈ 𝒢`).
   `Finset.exists_max_image 𝒢 Finset.card` gives `F ∈ 𝒢` of maximal cardinality. `F ⊆ T' ⊆ S`
   and `F` is `t`-separated.
3. Maximality: every `η ∈ T` has `ξ ∈ F` with `dist η ξ < t`. Otherwise
   `insert η F ∈ 𝒢` (`η ∉ F` since `dist η η = 0 < t`; separation: for `ξ ∈ F`,
   `t ≤ dist η ξ` and `t ≤ dist ξ η` by `dist_comm`; `Set.pairwise_insert`) and
   `(insert η F).card = F.card + 1` (`Finset.card_insert_of_notMem`), contradiction.
4. For `y ∈ S`: `η ∈ T` with `dist y η < t`, then `ξ ∈ F` with `dist η ξ < t`, so
   `dist y ξ < 2t`.

(Alternative: Mathlib's `Metric.maximalSeparatedSet`/`packingNumber` in
`Topology/MetricSpace/CoveringNumbers.lean`; the greedy proof is shorter here.)

### 4.2a `HasUniformBalls.dist_lt_of_mem_ball_sub_smul` (balls on different normal segments)

Statement: `Ω` open, `HasUniformBalls Ω R`, `ξ, ξ' ∈ ∂Ω`, unit `ν, ν'` with
`B(ξ − Rν, R) ⊆ Ω`, `B(ξ' − Rν', R) ⊆ Ω`, `ε ≤ h ≤ R/4`, `ε ≤ h' ≤ R/4`,
`y ∈ B(ξ − hν, ε) ∩ B(ξ' − h'ν', ε)` ⇒ `dist ξ ξ' < 4ε`.

Proof. `ε > 0` (`y` is in a ball of radius `ε`), so `0 < ε ≤ h` and `R ≥ 4h > 0`. Let
`w := ξ − hν`.
1. `δ(w) = h` (`bdist_sub_smul hΩo hξ hν hin h.nonneg (h ≤ R)`), and
   `dist w ξ = ‖hν‖ = h` (`dist_eq_norm`, `norm_smul`, `abs_of_pos`), so `dist w ξ = δ(w)`;
   `δ(w) = h ≤ R/4 ≤ R/2`.
2. `dist y w < ε ≤ h = δ(w)`, so `y ∈ Ω` (`Metric.ball_infDist_compl_subset`), and
   `δ(y) ≤ δ(w) + dist w y < 2h ≤ R/2` (`bdist_le_bdist_add_dist`).
3. `Ω ≠ univ` (since `ξ ∈ ∂Ω` and `Ω` open, `ξ ∉ Ω`), so `y` has a closest boundary point `a`
   (`exists_mem_frontier_dist_eq_bdist`). `HasUniformBalls.dist_le_two_mul` (with `x = y`, `p = a`,
   `x' = w`, `p' = ξ`) gives `dist a ξ ≤ 2 dist y w < 2ε`.
4. The same with `w' := ξ' − h'ν'`: `dist a ξ' < 2ε`. Triangle inequality: `dist ξ ξ' < 4ε`.

### 4.2 `HasUniformBalls.card_le_of_separated` (packing; `[Nontrivial E]`)

Statement: `Ω` open, `HasUniformBalls Ω R`, `0 < t ≤ r ≤ R/4`, `F` finite,
`↑F ⊆ ∂Ω ∩ B̄(x₀, r)`, `F` `t`-separated (`t ≤ dist a b` for `a ≠ b`) ⇒
`card F ≤ 24ⁿ (r/t)^{n−1}`.

Proof. `R ≥ 4r ≥ 4t > 0`; `n ≥ 1` (`Module.finrank_pos`).
1. *Normals.* `choose! ν hν using hb` gives `ν : E → E` with, for `ξ ∈ ∂Ω`: `‖ν ξ‖ = 1`,
   `B(ξ − R ν ξ, R) ⊆ Ω` (the exterior part is not needed here).
2. *Heights.* `K := ⌊4r/t⌋₊`. For `k ∈ range K` put `h_k := (k + 1) t/4`; then
   `t/8 < t/4 ≤ h_k ≤ K t/4 ≤ r ≤ R/4` (`Nat.floor_le`, `k + 1 ≤ K`). And `K ≥ 3r/t`:
   `4r/t < K + 1` (`Nat.lt_floor_add_one`) and `r/t ≥ 1`.
3. *Balls.* Index finset `I := F ×ˢ range K`; centres `c (ξ, k) := ξ − h_k • ν ξ`; all radii `t/8`.
   (a) `B(c(ξ,k), t/8) ⊆ B(x₀, 3r)`: `dist c x₀ ≤ dist c ξ + dist ξ x₀ ≤ h_k + r ≤ 2r`, and
       `t/8 + 2r ≤ 3r` (`ball_subset_ball'`).
   (b) Pairwise disjoint on `I`. Let `(ξ, k) ≠ (ξ', k')` in `I`.
       - If `ξ = ξ'`, then `k ≠ k'` and `dist c(ξ,k) c(ξ,k') = |h_k − h_{k'}| = |k − k'| t/4 ≥ t/4`
         (`norm_smul`, `‖ν ξ‖ = 1`, `Nat.cast`, `1 ≤ |k − k'|`), so `ball_disjoint_ball`
         (`t/8 + t/8 ≤ dist`).
       - If `ξ ≠ ξ'`: if some `y` lay in both balls, 4.2a (with `ε = t/8 ≤ h_k, h_{k'} ≤ R/4`) would
         give `dist ξ ξ' < t/2 < t`, contradicting the separation. (`Set.disjoint_left`.)
4. *Volume count.* `card_mul_pow_le_of_pairwiseDisjoint` (1.6) with `ρ = t/8`, `P = 3r`:
   `card I · (t/8)ⁿ ≤ (3r)ⁿ`, and `card I = card F · K` (`Finset.card_product`, `Finset.card_range`).
5. With `K ≥ 3r/t > 0`: `card F ≤ (3r)ⁿ 8ⁿ /(K tⁿ) ≤ (3r)ⁿ 8ⁿ t/(3r tⁿ) = 3^{n−1} 8ⁿ (r/t)^{n−1}
   ≤ 24ⁿ (r/t)^{n−1}` (write `n = (n − 1) + 1`, `pow_succ`, `div_pow`; `3^{n−1} ≤ 3ⁿ`;
   `le_div_iff₀`).

### 4.3 `HasUniformBalls.volume_tube_le` (tube estimate; `[Nontrivial E]`)

Statement: `Ω` open, `Ω ≠ univ`, `HasUniformBalls Ω R` ⇒ `∃ C, ∀ x₀ r t, 0 < t → t ≤ r → r ≤ R/8 →
volume (B(x₀, r) ∩ {y | y ∈ Ω ∧ δ(y) ≤ t}) ≤ ofReal (C t r^{n−1})`.

Proof. `C := 144ⁿ · |B₁|.toReal` (any `C ≥ 24ⁿ 2^{n−1} 3ⁿ |B₁|` works).
1. `S := ∂Ω ∩ B̄(x₀, 2r)` is compact (`(isCompact_closedBall x₀ (2r)).inter_left isClosed_frontier`).
   4.1 with `t` gives `F ⊆ S`, `t`-separated, `S ⊆ ⋃_{ξ∈F} B(ξ, 2t)`.
2. *Inclusion* `B(x₀, r) ∩ {y ∈ Ω, δ(y) ≤ t} ⊆ ⋃_{ξ ∈ F} B(ξ, 3t)`: given `y`, take a closest
   boundary point `a` (`exists_mem_frontier_dist_eq_bdist hne`), `dist y a = δ(y) ≤ t`;
   `dist a x₀ ≤ dist a y + dist y x₀ < t + r ≤ 2r`, so `a ∈ S`; pick `ξ ∈ F` with
   `dist a ξ < 2t`; `dist y ξ < 3t`.
3. *Count.* 4.2 applies to `F` with radius `2r`: `0 < t ≤ 2r`, `2r ≤ R/4`; so
   `card F ≤ 24ⁿ (2r/t)^{n−1}`.
4. `volume ≤ Σ_{ξ∈F} volume (B(ξ, 3t)) = card F · ofReal((3t)ⁿ)|B₁|`
   (`measure_mono`, `measure_biUnion_finset_le`) `≤ ofReal (24ⁿ (2r/t)^{n−1} (3t)ⁿ |B₁|.toReal)
   = ofReal (24ⁿ 2^{n−1} 3ⁿ |B₁|.toReal · t r^{n−1})` (`n = (n−1)+1`) `≤ ofReal (C t r^{n−1})`
   (`24ⁿ 2^{n−1} 3ⁿ ≤ 144ⁿ`). Convert `|B₁| = ofReal |B₁|.toReal` (`ENNReal.ofReal_toReal`,
   `measure_ball_lt_top.ne`), `ENNReal.ofReal_mul`, `ENNReal.ofReal_natCast`.

(The set uses `δ(y) ≤ t` rather than `< t` so that the dyadic decomposition of 4.4a can use
`exists_nat_pow_near_of_lt_one` directly.)

### 4.4a `HasUniformBalls.lintegral_bdist_rpow_neg_le_of_le` (small balls; `[Nontrivial E]`)

Statement: `Ω` open, `Ω ≠ univ`, `HasUniformBalls Ω R`, `0 ≤ s < 1` ⇒ `∃ C, ∀ x₀ r, 0 < r →
r ≤ R/8 → ∫⁻ y in B(x₀, r) ∩ Ω, ofReal (δ(y))^(−s) ≤ ofReal (C r^{n−s})`.

Proof. `C₀` from 4.3, `C₀' := max C₀ 0`, `q := 2^{s−1} = 2⁻¹ · 2^s ∈ (0, 1)`
(`Real.rpow_lt_one_of_one_lt_of_neg`, `s − 1 < 0`), and
`C := |B₁|.toReal + 2^s C₀' /(1 − q)`. Fix `x₀`, `0 < r ≤ R/8`.
1. *Pointwise bound* for `y ∈ Ω` (so `δ(y) > 0`, `bdist_pos hΩo hne`):
   `ofReal(δ y)^(−s) ≤ ofReal(r^{−s}) + ∑' k, ofReal((2⁻¹^(k+1) r)^{−s}) ·
   {z | δ z ≤ 2⁻¹^k r}.indicator 1 y`.
   - If `δ(y) > r`: `δ(y)^{−s} ≤ r^{−s}` (`Real.rpow_le_rpow_of_nonpos`, `−s ≤ 0`), then
     `le_add_right` (after `ENNReal.ofReal_rpow_of_pos`).
   - If `δ(y) ≤ r`: 4.0 (`ofReal_rpow_neg_le_tsum_Iic hs0 hδ hδr`), then `le_add_left`;
     the indicators agree: `{z | δ z ≤ c}.indicator 1 y = (Iic c).indicator 1 (δ y)`
     (`Set.indicator_apply`, `Set.mem_setOf_eq`, `Set.mem_Iic`).
2. *Integrate* over `B(x₀, r) ∩ Ω` (measurable: `measurableSet_ball.inter hΩo.measurableSet`):
   `setLIntegral_mono'` with step 1, then `lintegral_add_left` (constant function, measurable),
   `lintegral_tsum` (each term `const * indicator` of the closed set `{δ ≤ c}`, measurable by
   `measurableSet_le (measurable_bdist Ω) measurable_const`, so `AEMeasurable`),
   `lintegral_const_mul`, `lintegral_indicator_one`/`lintegral_indicator_const` with
   `Measure.restrict_apply`:
   `∫ ≤ ofReal(r^{−s}) · volume(B(x₀, r) ∩ Ω) + ∑' k ofReal((2⁻¹^(k+1) r)^{−s}) ·
   volume ({δ ≤ 2⁻¹^k r} ∩ (B(x₀, r) ∩ Ω))`.
3. *First term* `≤ ofReal(r^{−s}) · ofReal(rⁿ) |B₁| = ofReal(|B₁|.toReal · r^{n−s})`
   (`measure_mono` to `B(x₀, r)`, `Measure.addHaar_ball_of_pos`, `Real.rpow_natCast`,
   `Real.rpow_add`, `ENNReal.ofReal_toReal`).
4. *Sum.* The sets equal `B(x₀, r) ∩ {y | y ∈ Ω ∧ δ y ≤ 2⁻¹^k r}`; 4.3 with `t = 2⁻¹^k r ∈ (0, r]`
   gives `volume ≤ ofReal(C₀' 2⁻¹^k r · r^{n−1}) = ofReal(C₀' 2⁻¹^k rⁿ)`; and
   `(2⁻¹^(k+1) r)^{−s} · 2⁻¹^k rⁿ = 2^s r^{n−s} qᵏ` (`Real.mul_rpow`, `Real.inv_rpow`,
   `Real.rpow_natCast`, `← Real.rpow_mul_natCast`/`Real.rpow_add`). So the sum is
   `≤ ∑' k, ofReal(2^s C₀' r^{n−s} · qᵏ) = ofReal(2^s C₀' r^{n−s}/(1 − q))`
   (`ENNReal.tsum_le_tsum`, `ENNReal.ofReal_mul`, 4.0 `tsum_ofReal_mul_geometric`).
5. Add (`ENNReal.ofReal_add`, both nonnegative) and factor `r^{n−s}`.

### 4.4 `HasUniformBalls.lintegral_bdist_rpow_neg_le` (`[Nontrivial E]`)

Statement: `Ω` open and bounded, `0 < R`, `HasUniformBalls Ω R`, `0 ≤ s < 1` ⇒
`∃ C, ∀ x₀ r, 0 < r → ∫⁻ y in B(x₀, r) ∩ Ω, ofReal (δ(y))^(−s) ≤ ofReal (C r^{n−s})`.

Proof. `hne : Ω ≠ univ` from boundedness (`NormedSpace.unbounded_univ`). `C₁` from 4.4a,
`C₁' := max C₁ 0`, `r₁ := R/8 > 0`.
1. `closure Ω` is compact (`hΩb.isCompact_closure`); `finite_cover_balls_of_compact` gives a finite
   `T` with `closure Ω ⊆ ⋃_{c ∈ T} B(c, r₁)`; `J := hT.toFinset.card`.
2. `∫⁻_Ω ofReal(δ)^(−s) ≤ ∑_{c ∈ T} ∫⁻_{B(c, r₁) ∩ Ω} ofReal(δ)^(−s) ≤ J · C₁' r₁^{n−s}`:
   `Ω = ⋃_{c ∈ T} (B(c, r₁) ∩ Ω)` up to inclusion (`subset_closure`), `lintegral_mono_set`,
   the bound `∫⁻_{⋃ c ∈ T, B(c,r₁) ∩ Ω} ≤ ∑_{c ∈ T} ∫⁻_{B(c,r₁) ∩ Ω}` (rewrite the union as
   `⋃ c : ↥T, …` by `Set.biUnion_eq_iUnion`, then `lintegral_iUnion_le` on the finite, hence
   countable, subtype `↥T`, and `tsum_fintype`), then 4.4a with `r = r₁` for each `c`.
3. `C := C₁' · max 1 J`. For `r ≤ r₁`: 4.4a and `C₁' ≤ C`. For `r > r₁`:
   `∫_{B(x₀,r)∩Ω} ≤ ∫_Ω ≤ J C₁' r₁^{n−s} ≤ C r^{n−s}` (`lintegral_mono_set inter_subset_right`;
   `Real.rpow_le_rpow` with exponent `n − s ≥ 0` because `s < 1 ≤ n`).

### 4.5 `IsC2Domain.lintegral_bdist_rpow_neg_le` (`[Nontrivial E]`)

`obtain ⟨R, hR, hb⟩ := hΩ.exists_hasUniformBalls`; apply 4.4 with `hΩ.isOpen`, `hΩ.isBounded`.

### 4.6 `lintegral_compl_ball_le_of_ball` (generic tail lemma)

Statement: `w : E → ℝ≥0∞` a.e.-measurable for `volume.restrict A`, `β > 0`, `a + β > 0`,
`∀ x r, 0 < r → ∫⁻ y in B(x, r) ∩ A, w ≤ ofReal (C r^a)` ⇒
`∃ C', ∀ x ρ, 0 < ρ → ∫⁻ y in A \ B(x, ρ), edist x y ^ (−(a + β)) * w y ≤ ofReal (C' ρ^{−β})`.

Proof. `C⁺ := max C 0`, `C' := C⁺ 2^a (1 − 2^{−β})⁻¹`.
1. Pointwise for `y ∉ B(x, ρ)`, `d := dist x y ≥ ρ > 0`: `exists_nat_pow_near` (`1 ≤ d/ρ`,
   `1 < 2`) gives `k` with `2^k ρ ≤ d < 2^{k+1} ρ`. Since `−(a + β) < 0`,
   `d^{−(a+β)} ≤ (2^k ρ)^{−(a+β)}` and `y ∈ B(x, 2^{k+1} ρ)`. Hence
   `edist x y ^ (−(a+β)) ≤ ∑' k, ofReal((2^k ρ)^{−(a+β)}) · (B(x, 2^{k+1}ρ)).indicator 1 y`
   (`edist_dist`, `ENNReal.ofReal_rpow_of_pos`, `ENNReal.le_tsum`).
2. `A` need not be measurable, so work on `volume.restrict A` with indicators of balls (which
   are measurable): `∫⁻ y in A \ B(x, ρ), f = ∫⁻ y in A, (B(x, ρ)ᶜ).indicator f`
   (`Set.sdiff_eq` — `A \ B = A ∩ Bᶜ` — and `Set.inter_comm`,
   `Measure.restrict_restrict measurableSet_ball.compl`, `lintegral_indicator`).
   By 1, `(B(x,ρ)ᶜ).indicator (edist x · ^ (−(a+β)) * w) y ≤ ∑' k, ofReal((2^kρ)^{−(a+β)}) ·
   (B(x, 2^{k+1}ρ)).indicator w y` for **every** `y` (both sides `0`-compatible on `B(x,ρ)`).
   `lintegral_mono`, then `lintegral_tsum` (terms `AEMeasurable` for `volume.restrict A`:
   `(hw.indicator measurableSet_ball).const_mul _`), `lintegral_const_mul''`, and back
   (`lintegral_indicator`, `Measure.restrict_restrict measurableSet_ball`):
   `∫ ≤ ∑' k, ofReal((2^k ρ)^{−(a+β)}) ∫⁻ y in B(x, 2^{k+1}ρ) ∩ A, w`.
3. Hypothesis: `∫⁻_{B(x,2^{k+1}ρ)∩A} w ≤ ofReal(C⁺ (2^{k+1} ρ)^a)`, and
   `(2^k ρ)^{−(a+β)} (2^{k+1} ρ)^a = 2^a ρ^{−β} (2^{−β})^k`. Geometric series with ratio
   `2^{−β} < 1`: `tsum_ofReal_mul_geometric` (4.0).
   Pointwise bound of step 1: `ofReal_rpow_neg_le_tsum_Iio` (4.0) with `γ = a + β`, `d = dist x y`,
   after `edist_dist`; the indicator `(Iio c).indicator 1 (dist x y) = (B(x, c)).indicator 1 y`
   (`Metric.mem_ball`, `dist_comm`).

### 4.7 `lintegral_ball_le_of_ball` (generic kernel lemma; `[Nontrivial E]`)

Statement: as 4.6 but with `0 ≤ κ < a` and conclusion
`∫⁻ y in B(x, ρ) ∩ A, edist x y ^ (−κ) * w y ≤ ofReal (C' ρ^{a−κ})`.

Proof. `C' := C⁺ 2^{a+κ} (1 − 2^{κ−a})⁻¹`.
1. Write the integral as `∫⁻ y in A, (B(x, ρ)).indicator (edist x · ^ (−κ) * w) y` (as in 4.6).
   The singleton `{x}` is null (`measure_singleton x`; Lebesgue measure has no atoms on a nontrivial
   space), so `∀ᵐ y ∂(volume.restrict A), y ≠ x` (`ae_restrict_of_ae`, and
   `ae_iff.2` with `{y | ¬ y ≠ x} = {x}`), and it suffices to bound the integrand for `y ≠ x`
   (`lintegral_mono_ae`). (For `κ > 0` the integrand is `⊤ · w x` at `y = x`.)
2. For `y ∈ B(x, ρ)`, `y ≠ x`: `d := dist x y ∈ (0, ρ)`. `exists_nat_pow_near_of_lt_one`
   (`x = d/ρ ∈ (0, 1]`, `y = 1/2`) gives `k` with `2^{−(k+1)} ρ < d ≤ 2^{−k} ρ`. Then
   `d^{−κ} ≤ (2^{−(k+1)} ρ)^{−κ}` (`−κ ≤ 0`) and `y ∈ B(x, 2^{1−k} ρ)` (since `d ≤ 2^{−k}ρ <
   2^{1−k}ρ`). So `edist x y^(−κ) ≤ ∑' k, ofReal((2^{−(k+1)}ρ)^{−κ}) · B(x, 2^{1−k}ρ).indicator 1 y`.
3. As in 4.6: `∫ ≤ ∑' k ofReal((2^{−(k+1)}ρ)^{−κ}) ofReal(C⁺ (2^{1−k}ρ)^a)` and
   `(2^{−(k+1)}ρ)^{−κ} (2^{1−k}ρ)^a = 2^{a+κ} ρ^{a−κ} (2^{κ−a})^k`, ratio `2^{κ−a} < 1`
   (`tsum_ofReal_mul_geometric`).
   Pointwise bound of step 2: `ofReal_rpow_neg_le_tsum_Iic` (4.0) with `r = ρ`, `d = dist x y`;
   `{d ≤ 2⁻¹^k ρ}` is contained in `B(x, 2 · 2⁻¹^k ρ)` (`Metric.mem_ball`, `2⁻¹^k ρ > 0`), so
   the indicator of `Iic` is bounded by that of the ball (`Set.indicator_le_indicator_of_subset`).

### 4.8 `IsC2Domain.lintegral_compl_ball_le`, `IsC2Domain.lintegral_ball_edist_le` (`[Nontrivial E]`)

Weight `w y := ofReal(δ y)^(−s)`, `A := Ω`; `w` is measurable
(`((measurable_bdist Ω).ennreal_ofReal).pow_const (−s)`); the ball hypothesis is 4.5 with
exponent `a := n − s`.
- Tail: 4.6 with `a = n − s`, `β' := β + s > 0`, `a + β' = n + β > 0`; then
  `−(a + β') = −(n + β)` and `ρ^{−β'} = ρ^{−(β+s)}` (`ring_nf` on the exponents).
- Kernel: 4.7 with `a = n − s`, `κ := n − γ` (`0 ≤ κ` from `γ ≤ n`, `κ < a` from `s < γ`);
  `−κ = γ − n`, `a − κ = γ − s`.

**Use in M08 (Theorem 3.4, Schur test with `h = δ^{−a}`).** With
`K(x,y) = δ(x)^{−2}|k(x,y)|`, `|k| ≲ δ(x)³|x−y|^{−n−1}` (`|x−y| ≥ 3δ(x)`), `≲ |x−y|^{2−n}`
(resp. `≲_ε (δ(x)/|x−y|)^ε` for `n = 2`) otherwise, and `b := a q' < 1`:
`∫ K(x,y) δ(y)^{−b} dy ≲ δ(x)^{−2} ∫_{B(x,3δ(x))∩Ω} |x−y|^{2−n} δ^{−b}
+ δ(x) ∫_{Ω∖B(x,3δ(x))} |x−y|^{−n−1} δ^{−b} ≲ δ(x)^{−b}` by `lintegral_ball_edist_le`
(`γ = 2`, or `γ = 2 − ε` for `n = 2`) and `lintegral_compl_ball_le` (`β = 1`). The other Schur
integral (in `x`) needs no boundary estimate when `c := a q < 1`.

---

## 5. `Domain/Covering.lean`: Besicovitch families and bounded overlap (p. 576)

### 5.1 `BesicovitchFamilies` (structure) and `pairwiseDisjoint_ball`

Fields: `N : ℕ`, `centers : Fin N → Set E`, `centers_subset : centers i ⊆ Ω`,
`countable : (centers i).Countable`, `pairwiseDisjoint : (centers i).PairwiseDisjoint
(fun x ↦ closedBall x (τδ(x)))`, `cover : Ω ⊆ ⋃ i, ⋃ x ∈ centers i, B(x, τδ(x))`.

`pairwiseDisjoint_ball`: `(B.pairwiseDisjoint i).mono (fun x ↦ ball_subset_closedBall)`.

### 5.2 `exists_besicovitchFamilies` (`[InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]`)

Statement: `Ω` open and bounded, `τ > 0` ⇒ `Nonempty (BesicovitchFamilies Ω τ)`.

Proof.
1. `hne : Ω ≠ univ` (bounded, `NormedSpace.unbounded_univ`), so `δ > 0` on `Ω` (`bdist_pos`).
2. Ball package on `β := ↥Ω`: `q : Besicovitch.BallPackage ↥Ω E` with `c := Subtype.val`,
   `r x := τ δ(x)`, `rpos` from 1 and `τ > 0`, `r_bound := τ · diam Ω`, `r_le` from
   `bdist_le_diam hΩb` (`mul_le_mul_of_nonneg_left`).
3. `obtain ⟨N, τ₀, hτ₀, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := E)` (instance for
   finite-dimensional normed spaces, `Besicovitch.instHasBesicovitchCovering` in `BesicovitchVectorSpace.lean`), then
   `Besicovitch.exist_disjoint_covering_families hτ₀ hN q` gives `s : Fin N → Set ↥Ω` with
   `(s i).PairwiseDisjoint (fun j ↦ closedBall j.1 (τδ j.1))` and
   `range q.c ⊆ ⋃ i, ⋃ j ∈ s i, ball j.1 (τδ j.1)`.
4. `centers i := Subtype.val '' s i`.
   - `centers_subset`: `Subtype.coe_image_subset`.
   - `pairwiseDisjoint`: `(Subtype.val_injective.injOn).pairwiseDisjoint_image.2` (statement
     `Set.InjOn.pairwiseDisjoint_image : InjOn g s → ((g '' s).PairwiseDisjoint f ↔
     s.PairwiseDisjoint (f ∘ g))`).
   - `cover`: `range Subtype.val = Ω` (`Subtype.range_coe`) and `Set.biUnion_image`.
   - `countable`: `Set.PairwiseDisjoint.countable_of_isOpen` applied to the open balls
     (`pairwiseDisjoint` mono `ball_subset_closedBall`), open (`isOpen_ball`), nonempty
     (`nonempty_ball.2`, radius `τδ(x) > 0` for `x ∈ centers i ⊆ Ω`); `E` is separable
     (second countable, finite dimension).

### 5.3 `tsum_indicator_ball_le` (bounded overlap, pointwise)

Statement: `τ > 0`, `κτ < 1`, `S` with the balls `B(x, τδ(x))`, `x ∈ S`, pairwise disjoint ⇒
for every `y`, `∑' x : S, (B(x, κτδ(x))).indicator 1 y ≤ ofReal (Nκ)`,
`Nκ := ((κ+1)(1+κτ)/(1−κτ))ⁿ`.

Proof.
1. `tsum_eq_iSup_sum` and `iSup_le`: it suffices that for every `T : Finset S`,
   `∑_{x ∈ T} indicator = card T' ≤ ofReal Nκ`, where `T' := T.filter (fun x ↦ y ∈ B(x, κτδ(x)))`
   (`Set.indicator_apply`, `Finset.sum_ite`, `Finset.sum_const_zero`, `Finset.sum_const`,
   `nsmul_one`). If `T' = ∅` the sum is `0`.
2. Otherwise fix some `x₁ ∈ T'`. For `x ∈ T'`: `dist y x < κτδ(x)`; as `dist ≥ 0`, `κτδ(x) > 0`,
   so `δ(x) > 0` and `κ > 0`. `bdist_comparable` (with `dist x y ≤ κτ δ(x)`):
   `(1 − κτ)δ(x) ≤ δ(y) ≤ (1 + κτ)δ(x)`; so `δ(y) > 0`, `δ(x) ≤ δ(y)/(1−κτ)`,
   `δ(x) ≥ δ(y)/(1+κτ)`.
3. `B(x, τδ(x)) ⊆ B(y, P)`, `P := (κ+1)τ δ(y)/(1 − κτ)`: for `w` in the ball,
   `dist w y ≤ dist w x + dist x y < τδ(x) + κτδ(x) = (κ+1)τδ(x) ≤ P`.
4. Apply `card_mul_pow_le_of_pairwiseDisjoint` (1.6) to `I := T'` (index type `↥S`),
   `c := Subtype.val`, `r x := τδ(x)`, `ρ := τδ(y)/(1+κτ) > 0` (`ρ ≤ r x` by 2), `P` as in 3
   (`P ≥ 0`); disjointness from `hS` (`Set.PairwiseDisjoint` on `S` transported to `↑T' ⊆ univ`
   of `↥S` via `Subtype.val_injective`: for `a ≠ b` in `T'`, `a.1 ≠ b.1`). Get
   `card T' · ρⁿ ≤ Pⁿ`.
5. Divide by `ρⁿ > 0`: `card T' ≤ (P/ρ)ⁿ = Nκ` (`div_pow`, `field_simp`), then
   `ENNReal.ofReal_natCast` and `ENNReal.ofReal_le_ofReal`.

Check against the paper (p. 576, `κ = 3`): `m = (1 − 3τ)⁻¹` satisfies
`m⁻¹δ(y) ≤ δ(x) ≤ mδ(y)` (since `(1+3τ)⁻¹ ≥ 1 − 3τ`); `B_x ⊆ B(y, 4τδ(x)) ⊆ B(y, 4τmδ(y)) ⊆
B(y, (3τ + m)δ(y))` (as `4τm ≤ 3τ + m ⟺ m(4τ − 1) ≤ 3τ`, true for `τ < 1/4`); and for `τ < 1/8`,
`N₃ = (4(1+3τ)/(1−3τ))ⁿ ≤ (44/5)ⁿ` depends only on `n`, as claimed.

### 5.4 `tsum_lintegral_ball_le` (bounded overlap, integrated; any `F`)

Statement: as 5.3, for any `F : E → ℝ≥0∞` (explicit argument; no measurability, rv2 F2) ⇒
`∑' x : S, ∫⁻ y in B(x, κτδ(x)), F ≤ ofReal Nκ · ∫⁻ y in Ω, F`.

Proof (only the superadditivity of `∫⁻`, which needs no measurability). Write `B'_x := B(x, κτδ(x))`.
1. `B'_x ⊆ Ω` (`ball_subset_of_le_one hκτ.le`; if `κτ ≤ 0` the ball is empty), so
   `∫⁻ y in B'_x, F y = ∫⁻ y in Ω, B'_x.indicator F y`
   (`lintegral_indicator measurableSet_ball` with `Measure.restrict_restrict measurableSet_ball`,
   `Set.inter_eq_left.2`): only `measurableSet_ball` is needed, not `MeasurableSet Ω`.
2. `tsum_eq_iSup_sum` (`ENNReal.tsum_eq_iSup_sum` is deprecated), `iSup_le`; fix `T : Finset S`.
   - *Superadditivity:* `∑_{x∈T} ∫⁻_Ω B'_x.indicator F ≤ ∫⁻_Ω ∑_{x∈T} B'_x.indicator F`, by induction on
     `T` (`Finset.induction_on`, `Finset.sum_insert`, `le_lintegral_add` — the direction
     `∫⁻ f + ∫⁻ g ≤ ∫⁻ (f + g)` holds for all `f, g`; `add_le_add_left` for the induction step).
   - *Pointwise:* `∑_{x∈T} B'_x.indicator F y = (∑_{x∈T} B'_x.indicator 1 y) · F y`
     (`Set.indicator_apply`, `Finset.sum_mul`) `≤ ofReal Nκ · F y` (`sum_le_tsum`, the root name; `ENNReal.sum_le_tsum` is deprecated; then 5.3,
     `mul_le_mul_left`), hence `lintegral_mono`.
   - `∫⁻_Ω ofReal Nκ · F = ofReal Nκ ∫⁻_Ω F` (`lintegral_const_mul' _ _ ENNReal.ofReal_ne_top`; this form
     needs no measurability because the constant is `≠ ∞`).

### 5.5 `BesicovitchFamilies.lintegral_le` (covering inequality, any `F`)

`∫⁻_Ω F ≤ ∫⁻_{⋃ i ⋃ x ∈ centers i, B(x,τδ(x))} F` (`lintegral_mono_set B.cover`)
`≤ ∑' i, ∫⁻_{⋃ x ∈ centers i, ...} F` (`lintegral_iUnion_le`, `Fin N` countable) `= ∑ i, ...`
(`tsum_fintype`); for each `i`, rewrite `⋃ x ∈ centers i, B = ⋃ x : centers i, B`
(`Set.biUnion_eq_iUnion`) and apply `lintegral_iUnion_le` again
(`haveI := (B.countable i).to_subtype`). No measurability of `F` is needed.

### 5.6 `BesicovitchFamilies.lintegral_le_of_forall_ball` (local-to-global, p. 576)

Statement: `τ > 0`, `κτ < 1`, any `F, G` (no measurability, rv2 F2), `C : ℝ≥0∞`,
`hloc : ∀ x ∈ Ω, ∫⁻_{B(x, τδ(x))} F ≤ C ∫⁻_{B(x, κτδ(x))} G` ⇒
`∫⁻_Ω F ≤ N · C · ofReal Nκ · ∫⁻_Ω G`.

Proof. By 5.5, `∫_Ω F ≤ ∑_i ∑'_{x} ∫_{B_x} F ≤ ∑_i ∑'_x C ∫_{B'_x} G` (`hloc` with
`x ∈ centers i ⊆ Ω`; `ENNReal.tsum_le_tsum`, `Finset.sum_le_sum`)
`= ∑_i C ∑'_x ∫_{B'_x} G` (`ENNReal.tsum_mul_left`) `≤ ∑_i C · ofReal Nκ ∫_Ω G` (5.4 with
`S = centers i`, `B.pairwiseDisjoint_ball i`, `F := G`) `= N · C · ofReal Nκ · ∫_Ω G`
(`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`, `nsmul_eq_mul`, `mul_assoc`).

**Use in M06.** With `F = (T_{τ'}μ)^p`, `G = (μ*_{λ})^p` and `hloc` from Lemma 3.2 on
`B(x, τδ(x))` (radii adjusted as in SOURCE_DIFFERENCES E-21, using `bdist_comparable`), and
`κ = 3`, this is exactly the argument of p. 576. `B(x, 8τδ(x)) ⊆ Ω` for `τ ≤ 1/8` is
`ball_subset_of_le_one`.

---

## 6. Lean statements (verbatim from the scaffold)

Each file starts with the copyright header, `module`, `public import …`, the module docstring,
`open MeasureTheory Metric Set Filter Module`, `open scoped ENNReal NNReal Topology` and
`@[expose] public noncomputable section`; the rest is copied below.

### `BrunaOrtegaCerda/Domain/Distance.lean`

```lean
namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] {Ω : Set E}

/-! ### Lipschitz continuity and elementary bounds -/

/-- `δ = bdist Ω` is `1`-Lipschitz. -/
theorem lipschitzWith_bdist (Ω : Set E) : LipschitzWith 1 (bdist Ω) := by
  sorry

/-- `δ = bdist Ω` is continuous. -/
theorem continuous_bdist (Ω : Set E) : Continuous (bdist Ω) := by
  sorry

/-- `δ = bdist Ω` is Borel measurable. -/
theorem measurable_bdist [MeasurableSpace E] [OpensMeasurableSpace E] (Ω : Set E) :
    Measurable (bdist Ω) := by
  sorry

theorem bdist_nonneg (Ω : Set E) (x : E) : 0 ≤ bdist Ω x := by
  sorry

/-- `δ(y) ≤ δ(x) + |x − y|`. -/
theorem bdist_le_bdist_add_dist (Ω : Set E) (x y : E) : bdist Ω y ≤ bdist Ω x + dist x y := by
  sorry

/-- `δ = 0` off `Ω`. -/
theorem bdist_eq_zero_of_notMem {x : E} (hx : x ∉ Ω) : bdist Ω x = 0 := by
  sorry

/-- `δ(x) ≤ |x − y|` for every `y ∉ Ω`. -/
theorem bdist_le_dist_of_notMem {y : E} (hy : y ∉ Ω) (x : E) : bdist Ω x ≤ dist x y := by
  sorry

/-- `B(x, cδ(x)) ⊆ Ω` for `c ≤ 1` (any set `Ω`; the ball is empty if `x ∉ Ω`). -/
theorem ball_subset_of_le_one {c : ℝ} (hc : c ≤ 1) (x : E) : ball x (c * bdist Ω x) ⊆ Ω := by
  sorry

/-- On an open set `Ω ≠ univ`, `δ > 0` exactly on `Ω`. -/
theorem bdist_pos_iff (hΩo : IsOpen Ω) (hne : Ω ≠ univ) {x : E} : 0 < bdist Ω x ↔ x ∈ Ω := by
  sorry

/-- `δ(x) > 0` for `x` in an open set `Ω ≠ univ`. -/
theorem bdist_pos (hΩo : IsOpen Ω) (hne : Ω ≠ univ) {x : E} (hx : x ∈ Ω) : 0 < bdist Ω x :=
  (bdist_pos_iff hΩo hne).2 hx

/-! ### Comparability of `δ` on the balls `B(x, τδ(x))` -/

/-- If `|x − y| ≤ τ δ(x)` then `(1 − τ) δ(x) ≤ δ(y) ≤ (1 + τ) δ(x)` (p. 575: "`δ(x) ≃ δ(y)`
whenever `|x − y| ≤ λδ(x)`"). -/
theorem bdist_comparable {τ : ℝ} {x y : E} (h : dist x y ≤ τ * bdist Ω x) :
    (1 - τ) * bdist Ω x ≤ bdist Ω y ∧ bdist Ω y ≤ (1 + τ) * bdist Ω x := by
  sorry

/-- If `|x − y| < a δ(x)` with `a < 1`, then `B(x, b δ(x)) ⊆ B(y, (a + b)/(1 − a) · δ(y))`.
With `a = b = τ` this is `B(x, τδ(x)) ⊆ B(y, εδ(y))`, `ε = 2τ/(1 − τ)` (p. 580). -/
theorem ball_subset_ball_of_dist_lt {a b : ℝ} (ha : a < 1) {x y : E}
    (h : dist x y < a * bdist Ω x) :
    ball x (b * bdist Ω x) ⊆ ball y ((a + b) / (1 - a) * bdist Ω y) := by
  sorry

/-- The points `x` with `y ∈ B(x, τδ(x))` lie in `B(y, τ/(1 − τ) · δ(y))` (`τ < 1`). -/
theorem setOf_dist_lt_subset_ball {τ : ℝ} (hτ : τ < 1) (y : E) :
    {x | dist x y < τ * bdist Ω x} ⊆ ball y (τ / (1 - τ) * bdist Ω y) := by
  sorry

/-- `{δ ≥ ε} ⊆ Ω` for `ε > 0`. -/
theorem setOf_le_bdist_subset {ε : ℝ} (hε : 0 < ε) : {x | ε ≤ bdist Ω x} ⊆ Ω := by
  sorry

open Classical in
/-- A closest boundary point of `x` (a junk value, `x` itself, when there is none). -/
def nearestPt (Ω : Set E) (x : E) : E :=
  if h : ∃ p ∈ frontier Ω, dist x p = bdist Ω x then h.choose else x

/-! ### Boundedness, compactness, closest points (finite dimension) -/

section FiniteDimensional

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For bounded `Ω`, `δ ≤ diam Ω` everywhere. -/
theorem bdist_le_diam (hΩb : Bornology.IsBounded Ω) (x : E) : bdist Ω x ≤ diam Ω := by
  sorry

/-- For bounded `Ω` and `ε > 0`, `{δ ≥ ε}` is compact (and contained in `Ω`). -/
theorem isCompact_setOf_le_bdist (hΩb : Bornology.IsBounded Ω) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {x | ε ≤ bdist Ω x} := by
  sorry

/-- Every `x ∈ Ω` (`Ω ≠ univ`) has a closest point `p ∈ ∂Ω`: `|x − p| = δ(x)`. -/
theorem exists_mem_frontier_dist_eq_bdist (hne : Ω ≠ univ) {x : E} (hx : x ∈ Ω) :
    ∃ p ∈ frontier Ω, dist x p = bdist Ω x := by
  sorry

theorem nearestPt_mem_frontier (hne : Ω ≠ univ) {x : E} (hx : x ∈ Ω) :
    nearestPt Ω x ∈ frontier Ω := by
  sorry

theorem dist_nearestPt (hne : Ω ≠ univ) {x : E} (hx : x ∈ Ω) :
    dist x (nearestPt Ω x) = bdist Ω x := by
  sorry

end FiniteDimensional

/-! ### Packing by volume -/

section Packing

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Packing by volume.** If finitely many pairwise disjoint balls `B(cᵢ, rᵢ)`, `i ∈ I`, with
radii `rᵢ ≥ ρ > 0`, lie in `B(y, P)` (`P ≥ 0`), then `#I · ρⁿ ≤ Pⁿ`. (The statement does not
involve a measure; the proof compares Lebesgue measures.) -/
theorem card_mul_pow_le_of_pairwiseDisjoint {ι : Type*} {I : Finset ι} {c : ι → E} {r : ι → ℝ}
    {y : E} {ρ P : ℝ} (hρ : 0 < ρ) (hP : 0 ≤ P) (hr : ∀ i ∈ I, ρ ≤ r i)
    (hdisj : (I : Set ι).PairwiseDisjoint fun i ↦ ball (c i) (r i))
    (hsub : ∀ i ∈ I, ball (c i) (r i) ⊆ ball y P) :
    (I.card : ℝ) * ρ ^ finrank ℝ E ≤ P ^ finrank ℝ E := by
  sorry

end Packing

end BrOC
```

### `BrunaOrtegaCerda/Domain/Balls.lean`

```lean
namespace BrOC

/-- A continuous function that is positive on a compact set has a positive lower bound there. -/
theorem exists_pos_le_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {g : X → ℝ} (hg : ContinuousOn g K) (hpos : ∀ x ∈ K, 0 < g x) :
    ∃ m, 0 < m ∧ ∀ x ∈ K, m ≤ g x := by
  sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E}

/-- `Ω` satisfies the uniform interior and exterior ball condition with radius `R`: at every
boundary point `ξ` there is a unit vector `ν` with `B(ξ − Rν, R) ⊆ Ω` and `B(ξ + Rν, R) ∩ Ω = ∅`. -/
def HasUniformBalls (Ω : Set E) (R : ℝ) : Prop :=
  ∀ ξ ∈ frontier Ω, ∃ ν : E, ‖ν‖ = 1 ∧ ball (ξ - R • ν) R ⊆ Ω ∧ Disjoint (ball (ξ + R • ν) R) Ω

/-- The ball condition passes to smaller radii. -/
theorem HasUniformBalls.mono {R R' : ℝ} (h : HasUniformBalls Ω R) (hR' : R' ≤ R) :
    HasUniformBalls Ω R' := by
  sorry

/-! ### Basic properties of `C²` domains -/

theorem IsC2Domain.isOpen (hΩ : IsC2Domain Ω) : IsOpen Ω := by
  sorry

theorem IsC2Domain.isBounded (hΩ : IsC2Domain Ω) : Bornology.IsBounded Ω :=
  hΩ.1

/-- A bounded set of a nontrivial normed space is not the whole space. -/
theorem IsC2Domain.ne_univ [Nontrivial E] (hΩ : IsC2Domain Ω) : Ω ≠ univ := by
  sorry

/-! ### Geometry of closest points under the ball condition -/

/-- **Tangency.** If `p` is a closest point of `Ωᶜ` to `x` and the ball `B(p + Rν, R)` (`R > 0`,
`‖ν‖ = 1`) does not meet `Ω`, then `p − x = δ(x) ν`: the exterior ball at `p` lies on the
opposite side of the interior ball `B(x, δ(x))`. -/
theorem sub_eq_bdist_smul_of_disjoint {x p ν : E} {R : ℝ} (hR : 0 < R) (hν : ‖ν‖ = 1)
    (hp : dist x p = bdist Ω x) (hdisj : Disjoint (ball (p + R • ν) R) Ω) :
    p - x = bdist Ω x • ν := by
  sorry

/-- **The closest-point map is `2`-Lipschitz near the boundary** (Federer). If `p, p'` are closest
boundary points of `x, x'` and `δ(x), δ(x') ≤ R/2`, then `|p − p'| ≤ 2|x − x'|`. -/
theorem HasUniformBalls.dist_le_two_mul {R : ℝ} (hΩo : IsOpen Ω) (hR : 0 < R)
    (hb : HasUniformBalls Ω R) {x x' p p' : E} (hp : p ∈ frontier Ω) (hp' : p' ∈ frontier Ω)
    (hxp : dist x p = bdist Ω x) (hxp' : dist x' p' = bdist Ω x') (hx : bdist Ω x ≤ R / 2)
    (hx' : bdist Ω x' ≤ R / 2) : dist p p' ≤ 2 * dist x x' := by
  sorry

/-- **Normal segments.** If `B(ξ − Rν, R) ⊆ Ω` (`ξ ∈ ∂Ω`, `‖ν‖ = 1`, `Ω` open) and
`0 ≤ h ≤ R`, then `δ(ξ − hν) = h`. -/
theorem bdist_sub_smul {ξ ν : E} {R h : ℝ} (hΩo : IsOpen Ω) (hξ : ξ ∈ frontier Ω) (hν : ‖ν‖ = 1)
    (hin : ball (ξ - R • ν) R ⊆ Ω) (hh : 0 ≤ h) (hhR : h ≤ R) : bdist Ω (ξ - h • ν) = h := by
  sorry

/-- The two balls at one boundary point, given the gradient direction: if `ρ(ξ) = 0`,
`Dρ(ξ) h = G ⟪ν, h⟫` with `‖ν‖ = 1`, the Taylor remainder at `ξ` is at most `M |y − ξ|²` on
`B̄(ξ, 1)`, `M ≥ 0`, `R ≤ 1/2` and `2MR < G`, then `B(ξ − Rν, R) ⊆ {ρ < 0}` and
`B(ξ + Rν, R) ∩ {ρ < 0} = ∅`. -/
theorem balls_of_inner_taylor {ρ : E → ℝ} {ξ ν : E} {M G R : ℝ} (hM : 0 ≤ M) (hR1 : R ≤ 1 / 2)
    (hRG : 2 * M * R < G) (hν : ‖ν‖ = 1) (hρξ : ρ ξ = 0)
    (hD : ∀ h, fderiv ℝ ρ ξ h = G * inner ℝ ν h)
    (htaylor : ∀ y, dist y ξ ≤ 1 → |ρ y - ρ ξ - fderiv ℝ ρ ξ (y - ξ)| ≤ M * ‖y - ξ‖ ^ 2) :
    ball (ξ - R • ν) R ⊆ {x | ρ x < 0} ∧ Disjoint (ball (ξ + R • ν) R) {x | ρ x < 0} := by
  sorry

section FiniteDimensional

variable [FiniteDimensional ℝ E]

theorem IsC2Domain.isCompact_closure (hΩ : IsC2Domain Ω) : IsCompact (closure Ω) := by
  sorry

/-! ### From the defining function to the ball condition -/

/-- Uniform first-order Taylor bound for a `C²` function near a compact set:
`|ρ(y) − ρ(ξ) − Dρ(ξ)(y − ξ)| ≤ M |y − ξ|²` for `ξ ∈ K`, `|y − ξ| ≤ 1`. -/
theorem exists_taylor_bound {ρ : E → ℝ} (hρ : ContDiff ℝ 2 ρ) {K : Set E} (hK : IsCompact K) :
    ∃ M, 0 ≤ M ∧ ∀ ξ ∈ K, ∀ y, dist y ξ ≤ 1 →
      |ρ y - ρ ξ - fderiv ℝ ρ ξ (y - ξ)| ≤ M * ‖y - ξ‖ ^ 2 := by
  sorry

/-- The two balls at one boundary point: if `ρ(ξ) = 0`, `‖Dρ(ξ)‖ ≥ m`, the Taylor remainder at `ξ`
is at most `M |y − ξ|²` on `B̄(ξ, 1)`, `0 ≤ R ≤ 1/2` and `2MR < m`, then with
`ν = ∇ρ(ξ)/|∇ρ(ξ)|`, `B(ξ − Rν, R) ⊆ {ρ < 0}` and `B(ξ + Rν, R) ∩ {ρ < 0} = ∅`. -/
theorem uniformBalls_of_taylor {ρ : E → ℝ} {ξ : E} {M m R : ℝ} (hM : 0 ≤ M) (hR0 : 0 ≤ R)
    (hR1 : R ≤ 1 / 2) (hRm : 2 * M * R < m) (hρξ : ρ ξ = 0) (hgrad : m ≤ ‖fderiv ℝ ρ ξ‖)
    (htaylor : ∀ y, dist y ξ ≤ 1 → |ρ y - ρ ξ - fderiv ℝ ρ ξ (y - ξ)| ≤ M * ‖y - ξ‖ ^ 2) :
    ∃ ν : E, ‖ν‖ = 1 ∧ ball (ξ - R • ν) R ⊆ {x | ρ x < 0} ∧
      Disjoint (ball (ξ + R • ν) R) {x | ρ x < 0} := by
  sorry

/-- **Uniform interior and exterior balls.** A bounded `C²` domain satisfies the uniform
two-sided ball condition for some radius `R > 0`. -/
theorem IsC2Domain.exists_hasUniformBalls (hΩ : IsC2Domain Ω) :
    ∃ R, 0 < R ∧ HasUniformBalls Ω R := by
  sorry

/-! ### The reflected point -/

/-- `nearestPt Ω` is `2`-Lipschitz on `{x ∈ Ω | δ(x) ≤ R/2}`. -/
theorem HasUniformBalls.lipschitzOnWith_nearestPt {R : ℝ} (hΩo : IsOpen Ω) (hne : Ω ≠ univ)
    (hR : 0 < R) (hb : HasUniformBalls Ω R) :
    LipschitzOnWith 2 (nearestPt Ω) {x | x ∈ Ω ∧ bdist Ω x ≤ R / 2} := by
  sorry

variable [MeasurableSpace E] [BorelSpace E]

/-- **Reflected point** (p. 578). For `x ∈ Ω` with `δ(x) ≤ R/2`, `z(x) = 2p(x) − x` satisfies
`|x − z(x)| = 2δ(x)` and `|z(x) − y| ≥ δ(x)` for every `y ∈ Ω`; `z` can be chosen measurable. -/
theorem HasUniformBalls.exists_reflection {R : ℝ} (hΩo : IsOpen Ω) (hne : Ω ≠ univ) (hR : 0 < R)
    (hb : HasUniformBalls Ω R) :
    ∃ z : E → E, Measurable z ∧ ∀ x ∈ Ω, bdist Ω x ≤ R / 2 →
      dist x (z x) = 2 * bdist Ω x ∧ ∀ y ∈ Ω, bdist Ω x ≤ dist (z x) y := by
  sorry

/-- **Reflected point for `C²` domains.** There are `R₁ > 0` and a measurable `z : E → E` such
that for `x ∈ Ω` with `δ(x) ≤ R₁`: `|x − z(x)| = 2δ(x)` and `|z(x) − y| ≥ δ(x)` for all `y ∈ Ω`. -/
theorem IsC2Domain.exists_reflection [Nontrivial E] (hΩ : IsC2Domain Ω) :
    ∃ R₁, 0 < R₁ ∧ ∃ z : E → E, Measurable z ∧ ∀ x ∈ Ω, bdist Ω x ≤ R₁ →
      dist x (z x) = 2 * bdist Ω x ∧ ∀ y ∈ Ω, bdist Ω x ≤ dist (z x) y := by
  sorry

end FiniteDimensional

end BrOC
```

### `BrunaOrtegaCerda/Domain/Boundary.lean`

```lean
namespace BrOC

/-- A finite maximal `t`-separated subset of a compact set: its points are pairwise at distance
`≥ t` and the balls of radius `2t` around them cover the set. -/
theorem exists_finset_separated_cover {X : Type*} [MetricSpace X] {S : Set X} (hS : IsCompact S)
    {t : ℝ} (ht : 0 < t) :
    ∃ F : Finset X, ↑F ⊆ S ∧ (F : Set X).Pairwise (fun a b ↦ t ≤ dist a b) ∧
      S ⊆ ⋃ ξ ∈ F, ball ξ (2 * t) := by
  sorry

/-! ### Dyadic pointwise bounds and geometric sums -/

/-- Dyadic bound for small values: if `0 < d ≤ r` and `κ ≥ 0`, then
`d^{−κ} ≤ ∑ₖ (2^{−(k+1)} r)^{−κ} 1_{d ≤ 2^{−k} r}`. -/
theorem ofReal_rpow_neg_le_tsum_Iic {κ r d : ℝ} (hκ : 0 ≤ κ) (hd : 0 < d) (hdr : d ≤ r) :
    ENNReal.ofReal d ^ (-κ) ≤
      ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * r) ^ (-κ)) *
        (Set.Iic ((2 : ℝ)⁻¹ ^ k * r)).indicator (1 : ℝ → ℝ≥0∞) d := by
  sorry

/-- Dyadic bound for large values: if `0 < ρ ≤ d` and `γ ≥ 0`, then
`d^{−γ} ≤ ∑ₖ (2^k ρ)^{−γ} 1_{d < 2^{k+1} ρ}`. -/
theorem ofReal_rpow_neg_le_tsum_Iio {γ ρ d : ℝ} (hγ : 0 ≤ γ) (hρ : 0 < ρ) (hρd : ρ ≤ d) :
    ENNReal.ofReal d ^ (-γ) ≤
      ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-γ)) *
        (Set.Iio ((2 : ℝ) ^ (k + 1) * ρ)).indicator (1 : ℝ → ℝ≥0∞) d := by
  sorry

/-- The geometric series in `ℝ≥0∞`: `∑ₖ A qᵏ = A/(1 − q)` for `A ≥ 0`, `0 ≤ q < 1`. -/
theorem tsum_ofReal_mul_geometric {A q : ℝ} (hA : 0 ≤ A) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' k : ℕ, ENNReal.ofReal (A * q ^ k) = ENNReal.ofReal (A / (1 - q)) := by
  sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E}

/-- Balls on inner normal segments of different boundary points: if `y` lies in
`B(ξ − hν, ε)` and in `B(ξ' − h'ν', ε)` (normals with interior balls of radius `R`,
`ε ≤ h, h' ≤ R/4`), then `|ξ − ξ'| < 4ε`. -/
theorem HasUniformBalls.dist_lt_of_mem_ball_sub_smul {R : ℝ} (hΩo : IsOpen Ω)
    (hb : HasUniformBalls Ω R) {ξ ξ' ν ν' y : E} {h h' ε : ℝ} (hξ : ξ ∈ frontier Ω)
    (hξ' : ξ' ∈ frontier Ω) (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1) (hin : ball (ξ - R • ν) R ⊆ Ω)
    (hin' : ball (ξ' - R • ν') R ⊆ Ω) (hεh : ε ≤ h) (hεh' : ε ≤ h') (hhR : h ≤ R / 4)
    (hh'R : h' ≤ R / 4) (hy : y ∈ ball (ξ - h • ν) ε) (hy' : y ∈ ball (ξ' - h' • ν') ε) :
    dist ξ ξ' < 4 * ε := by
  sorry

/-- **Packing.** Under the uniform ball condition with radius `R`, if `0 < t ≤ r ≤ R/4`, a
`t`-separated finite subset of `∂Ω ∩ B̄(x₀, r)` has at most `24ⁿ (r/t)^{n−1}` points. -/
theorem HasUniformBalls.card_le_of_separated [Nontrivial E] {R : ℝ} (hΩo : IsOpen Ω)
    (hb : HasUniformBalls Ω R) {x₀ : E} {r t : ℝ} (ht : 0 < t) (htr : t ≤ r) (hrR : r ≤ R / 4)
    {F : Finset E} (hF : ↑F ⊆ frontier Ω ∩ closedBall x₀ r)
    (hsep : (F : Set E).Pairwise fun a b ↦ t ≤ dist a b) :
    (F.card : ℝ) ≤ 24 ^ finrank ℝ E * (r / t) ^ (finrank ℝ E - 1) := by
  sorry

variable [MeasurableSpace E] [BorelSpace E]

/-- **Tube estimate.** `|{y ∈ B(x₀, r) ∩ Ω : δ(y) ≤ t}| ≤ C t r^{n−1}` for `0 < t ≤ r ≤ R/8`. -/
theorem HasUniformBalls.volume_tube_le [Nontrivial E] {R : ℝ} (hΩo : IsOpen Ω) (hne : Ω ≠ univ)
    (hb : HasUniformBalls Ω R) :
    ∃ C : ℝ, ∀ (x₀ : E) (r t : ℝ), 0 < t → t ≤ r → r ≤ R / 8 →
      volume (ball x₀ r ∩ {y | y ∈ Ω ∧ bdist Ω y ≤ t}) ≤
        ENNReal.ofReal (C * t * r ^ (finrank ℝ E - 1)) := by
  sorry

/-- Boundary integrability on small balls (`r ≤ R/8`), from the tube estimate by a dyadic
decomposition in the values of `δ`. -/
theorem HasUniformBalls.lintegral_bdist_rpow_neg_le_of_le [Nontrivial E] {R : ℝ}
    (hΩo : IsOpen Ω) (hne : Ω ≠ univ) (hb : HasUniformBalls Ω R) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) :
    ∃ C : ℝ, ∀ (x₀ : E) (r : ℝ), 0 < r → r ≤ R / 8 →
      ∫⁻ y in ball x₀ r ∩ Ω, ENNReal.ofReal (bdist Ω y) ^ (-s) ≤
        ENNReal.ofReal (C * r ^ ((finrank ℝ E : ℝ) - s)) := by
  sorry

/-- **Boundary integrability** under the uniform ball condition: for `0 ≤ s < 1`,
`∫_{B(x₀, r) ∩ Ω} δ^{−s} ≤ C r^{n−s}` for all `x₀ ∈ E`, `r > 0`. -/
theorem HasUniformBalls.lintegral_bdist_rpow_neg_le [Nontrivial E] {R : ℝ} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hR : 0 < R) (hb : HasUniformBalls Ω R) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) :
    ∃ C : ℝ, ∀ (x₀ : E) (r : ℝ), 0 < r →
      ∫⁻ y in ball x₀ r ∩ Ω, ENNReal.ofReal (bdist Ω y) ^ (-s) ≤
        ENNReal.ofReal (C * r ^ ((finrank ℝ E : ℝ) - s)) := by
  sorry

/-- **Boundary integrability for `C²` domains**: for `0 ≤ s < 1` there is `C` with
`∫_{B(x₀, r) ∩ Ω} δ(y)^{−s} dy ≤ C r^{n−s}` for all `x₀ ∈ E`, `r > 0`. -/
theorem IsC2Domain.lintegral_bdist_rpow_neg_le [Nontrivial E] (hΩ : IsC2Domain Ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ C : ℝ, ∀ (x₀ : E) (r : ℝ), 0 < r →
      ∫⁻ y in ball x₀ r ∩ Ω, ENNReal.ofReal (bdist Ω y) ^ (-s) ≤
        ENNReal.ofReal (C * r ^ ((finrank ℝ E : ℝ) - s)) := by
  sorry

/-! ### Dyadic consequences (tail and kernel integrals for the Schur test) -/

/-- **Tail integral.** If `∫_{B(x, r) ∩ A} w ≤ C r^a` for all balls, `β > 0` and `a + β > 0`, then
`∫_{A ∖ B(x, ρ)} |x − y|^{−(a+β)} w(y) dy ≤ C' ρ^{−β}`. -/
theorem lintegral_compl_ball_le_of_ball {A : Set E} {w : E → ℝ≥0∞}
    (hw : AEMeasurable w (volume.restrict A)) {C a β : ℝ} (hβ : 0 < β) (haβ : 0 < a + β)
    (hball : ∀ (x : E) (r : ℝ), 0 < r → ∫⁻ y in ball x r ∩ A, w y ≤ ENNReal.ofReal (C * r ^ a)) :
    ∃ C' : ℝ, ∀ (x : E) (ρ : ℝ), 0 < ρ →
      ∫⁻ y in A \ ball x ρ, edist x y ^ (-(a + β)) * w y ≤ ENNReal.ofReal (C' * ρ ^ (-β)) := by
  sorry

/-- **Kernel integral on a ball.** If `∫_{B(x, r) ∩ A} w ≤ C r^a` for all balls and `0 ≤ κ < a`,
then `∫_{B(x, ρ) ∩ A} |x − y|^{−κ} w(y) dy ≤ C' ρ^{a−κ}`. -/
theorem lintegral_ball_le_of_ball [Nontrivial E] {A : Set E} {w : E → ℝ≥0∞}
    (hw : AEMeasurable w (volume.restrict A)) {C a κ : ℝ} (hκ : 0 ≤ κ) (hκa : κ < a)
    (hball : ∀ (x : E) (r : ℝ), 0 < r → ∫⁻ y in ball x r ∩ A, w y ≤ ENNReal.ofReal (C * r ^ a)) :
    ∃ C' : ℝ, ∀ (x : E) (ρ : ℝ), 0 < ρ →
      ∫⁻ y in ball x ρ ∩ A, edist x y ^ (-κ) * w y ≤ ENNReal.ofReal (C' * ρ ^ (a - κ)) := by
  sorry

/-- Tail integral with the weight `δ^{−s}` (`0 ≤ s < 1`, `β > 0`):
`∫_{Ω ∖ B(x, ρ)} |x − y|^{−n−β} δ(y)^{−s} dy ≤ C ρ^{−β−s}`. -/
theorem IsC2Domain.lintegral_compl_ball_le [Nontrivial E] (hΩ : IsC2Domain Ω) {s β : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hβ : 0 < β) :
    ∃ C : ℝ, ∀ (x : E) (ρ : ℝ), 0 < ρ →
      ∫⁻ y in Ω \ ball x ρ,
          edist x y ^ (-((finrank ℝ E : ℝ) + β)) * ENNReal.ofReal (bdist Ω y) ^ (-s) ≤
        ENNReal.ofReal (C * ρ ^ (-(β + s))) := by
  sorry

/-- Kernel integral with the weight `δ^{−s}` (`0 ≤ s < 1`, `s < γ ≤ n`):
`∫_{B(x, ρ) ∩ Ω} |x − y|^{γ−n} δ(y)^{−s} dy ≤ C ρ^{γ−s}`. -/
theorem IsC2Domain.lintegral_ball_edist_le [Nontrivial E] (hΩ : IsC2Domain Ω) {s γ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hsγ : s < γ) (hγn : γ ≤ finrank ℝ E) :
    ∃ C : ℝ, ∀ (x : E) (ρ : ℝ), 0 < ρ →
      ∫⁻ y in ball x ρ ∩ Ω,
          edist x y ^ (γ - finrank ℝ E) * ENNReal.ofReal (bdist Ω y) ^ (-s) ≤
        ENNReal.ofReal (C * ρ ^ (γ - s)) := by
  sorry

end BrOC
```

### `BrunaOrtegaCerda/Domain/Covering.lean`

```lean
namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] {Ω : Set E} {τ : ℝ}

/-- Finitely many families of pairwise disjoint balls `B(x, τδ(x))`, `x ∈ Ω`, whose union covers
`Ω` (the conclusion of Besicovitch's covering lemma, p. 576). -/
structure BesicovitchFamilies (Ω : Set E) (τ : ℝ) where
  /-- The number of families. -/
  N : ℕ
  /-- The centers of the balls of the `i`-th family. -/
  centers : Fin N → Set E
  centers_subset : ∀ i, centers i ⊆ Ω
  countable : ∀ i, (centers i).Countable
  pairwiseDisjoint : ∀ i, (centers i).PairwiseDisjoint fun x ↦ closedBall x (τ * bdist Ω x)
  cover : Ω ⊆ ⋃ i, ⋃ x ∈ centers i, ball x (τ * bdist Ω x)

theorem BesicovitchFamilies.pairwiseDisjoint_ball (B : BesicovitchFamilies Ω τ) (i : Fin B.N) :
    (B.centers i).PairwiseDisjoint fun x ↦ ball x (τ * bdist Ω x) := by
  sorry

section FiniteDimensional

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Besicovitch families exist** for every bounded open set (`τ > 0`). -/
theorem exists_besicovitchFamilies [Nontrivial E] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hτ : 0 < τ) : Nonempty (BesicovitchFamilies Ω τ) := by
  sorry

/-- **Bounded overlap.** If the balls `B(x, τδ(x))`, `x ∈ S`, are pairwise disjoint (`τ > 0`) and
`κτ < 1`, every point lies in at most `((κ+1)(1+κτ)/(1−κτ))ⁿ` of the balls `B(x, κτδ(x))`. -/
theorem tsum_indicator_ball_le {κ : ℝ} (hτ : 0 < τ) (hκτ : κ * τ < 1) {S : Set E}
    (hS : S.PairwiseDisjoint fun x ↦ ball x (τ * bdist Ω x)) (y : E) :
    ∑' x : S, (ball (x : E) (κ * τ * bdist Ω x)).indicator (1 : E → ℝ≥0∞) y ≤
      ENNReal.ofReal (((κ + 1) * (1 + κ * τ) / (1 - κ * τ)) ^ finrank ℝ E) := by
  sorry

variable [MeasurableSpace E] [BorelSpace E]

/-- Integrated form of the bounded overlap:
`∑_{x ∈ S} ∫_{B(x, κτδ(x))} F ≤ ((κ+1)(1+κτ)/(1−κτ))ⁿ ∫_Ω F` (any `F`: only superadditivity of
`∫⁻` over finite sums is used). -/
theorem tsum_lintegral_ball_le {κ : ℝ} (hτ : 0 < τ) (hκτ : κ * τ < 1) {S : Set E}
    (hS : S.PairwiseDisjoint fun x ↦ ball x (τ * bdist Ω x)) (F : E → ℝ≥0∞) :
    ∑' x : S, ∫⁻ y in ball (x : E) (κ * τ * bdist Ω x), F y ≤
      ENNReal.ofReal (((κ + 1) * (1 + κ * τ) / (1 - κ * τ)) ^ finrank ℝ E) * ∫⁻ y in Ω, F y := by
  sorry

/-- The covering inequality `∫_Ω F ≤ ∑ᵢ ∑_{x ∈ 𝓑ᵢ} ∫_{B(x, τδ(x))} F` (any `F`). -/
theorem BesicovitchFamilies.lintegral_le (B : BesicovitchFamilies Ω τ) (F : E → ℝ≥0∞) :
    ∫⁻ y in Ω, F y ≤ ∑ i, ∑' x : B.centers i, ∫⁻ y in ball (x : E) (τ * bdist Ω x), F y := by
  sorry

/-- **Local-to-global** (the argument of p. 576). If `∫_{B(x, τδ(x))} F ≤ C ∫_{B(x, κτδ(x))} G`
for every `x ∈ Ω` (`τ > 0`, `κτ < 1`), then
`∫_Ω F ≤ N · C · ((κ+1)(1+κτ)/(1−κτ))ⁿ ∫_Ω G` (no measurability of `F`, `G` needed). -/
theorem BesicovitchFamilies.lintegral_le_of_forall_ball (B : BesicovitchFamilies Ω τ) {κ : ℝ}
    (hτ : 0 < τ) (hκτ : κ * τ < 1) {F G : E → ℝ≥0∞} {C : ℝ≥0∞}
    (hloc : ∀ x ∈ Ω, ∫⁻ y in ball x (τ * bdist Ω x), F y ≤
      C * ∫⁻ y in ball x (κ * τ * bdist Ω x), G y) :
    ∫⁻ y in Ω, F y ≤ B.N * C *
      ENNReal.ofReal (((κ + 1) * (1 + κ * τ) / (1 - κ * τ)) ^ finrank ℝ E) * ∫⁻ y in Ω, G y := by
  sorry

end FiniteDimensional

end BrOC
```

---

## 7. NOTEBOOK candidates

1. **S/D — no tubular neighbourhood (p. 578, TeX l. 409–414).** Printed: "Let `U` be a tubular
   neighborhood of `∂Ω`, that is, there is a well-defined projection `p : U → ∂Ω` of class
   `C^∞`, `p(x)` is the unique closest point to `x`, and the line between `x` and `p(x)` is
   orthogonal to `∂Ω` at `p(x)`. Let `z = 2p(x) − x` …". Formalization: for `C²` domains we
   prove the uniform two-sided ball condition (`IsC2Domain.exists_hasUniformBalls`) by a Taylor
   estimate, and derive from it only what is used: a closest point exists, the outer normal of
   the exterior ball at `p(x)` is `(p(x) − x)/δ(x)` (`sub_eq_bdist_smul_of_disjoint`), the
   closest-point map is `2`-Lipschitz on `{δ ≤ R/2}` (`HasUniformBalls.dist_le_two_mul`,
   Federer), and `z(x) = 2p(x) − x` satisfies `|x − z| = 2δ(x)`, `dist(z, Ω) ≥ δ(x)`, `z`
   measurable (`IsC2Domain.exists_reflection`). No smoothness of `p` is needed.
2. **S/D — boundary integrability instead of Hardy's inequality (p. 580, TeX l. 545–560).**
   The proof of Theorem 3.4 uses tubular coordinates and Hardy's inequality. The formalization
   (README §2.7, M08) uses a Schur test with weights `δ^{−a}`, which needs
   `∫_{B(x,r)∩Ω} δ^{−s} ≤ C r^{n−s}` (`0 ≤ s < 1`), proved here by a packing argument from the
   uniform ball condition (`IsC2Domain.lintegral_bdist_rpow_neg_le`), with the dyadic
   consequences `IsC2Domain.lintegral_compl_ball_le`, `IsC2Domain.lintegral_ball_edist_le`.
   (Shared entry with M08.)
3. **G (minor) — p. 576, TeX l. 298–303; merged with M06 §8.2 (one entry, rv2 F8).** "if
   `y ∈ B'_x` then `m⁻¹δ(y) ≤ δ(x) ≤ mδ(y)` for some constant `m = m(τ)`, whence the balls
   `B_x ∈ B_i` such that `y ∈ B'_x` … are all of them in the ball `B(y, (3τ + m)δ(y))`". The
   printed **claim** (bounded overlap with a constant depending only on `n`) is correct; the printed
   **justification** (all balls inside `B(y, (3τ+m)δ(y))`) only gives the `τ`-dependent count
   `(m(3τ+m)/τ)ⁿ`. Fix: `m = (1 − 3τ)⁻¹` works, the balls lie in `B(y, 4τmδ(y))` (indeed
   `B_x ⊆ B(y, 4τδ(x)) ⊆ B(y, 4τmδ(y))`), and the count is `(4(1+3τ)/(1−3τ))ⁿ ≤ (44/5)ⁿ` for
   `τ < 1/8` (`tsum_indicator_ball_le` with `κ = 3`). The full entry is M06 §8.2; cite it from
   both modules.
4. **G (unformalized remark) — p. 579, TeX l. 442–447.** "The same proof will go through if for
   any point `x` close to the boundary, we can find a point `z` outside `Ω` such that the distance
   of `z` to the boundary of `Ω` is comparable to `|z − x|`." The proof of Theorem 3.3 also needs
   `|z − x| ≲ δ(x)`: with `L = |x − z|` and `dist(z, Ω) ≳ L` the argument gives
   `|Φ(x)| ≲ L² ‖ΔΦ‖∞`, not `δ(x)²‖ΔΦ‖∞` (e.g. the unit disc, `x` near `∂𝔻`, `z` with `|z| = 10`
   satisfies the printed condition and yields only `|Φ(x)| ≲ 100 ‖ΔΦ‖∞`). Since `z ∉ Ω`,
   `|z − x| ≥ δ(x)` is automatic; the intended condition is `dist(z, ∂Ω) ≃ |z − x| ≃ δ(x)`, which
   the uniform exterior cone condition does provide. (Remark not formalized, README §4.)
5. **(verified, no entry) p. 575 l. 230, p. 577, p. 580 l. 496–498, 514–516.**
   "`δ(x) ≃ δ(y)` whenever `|x − y| ≤ λδ(x)`": exact constants `(1 ± λ)` (`bdist_comparable`).
   "With `ε = 2τ/(1−τ)` one has `B(x, τδ(x)) ⊂ B(y, εδ(y))` if `x ∈ E`" and "choosing `ε` with
   `2ε/(1−ε) = λ`, `B(y, εδ(y)) ⊂ B(x, λδ(x))` for `y ∈ F`": both correct
   (`ball_subset_ball_of_dist_lt` with `a = b = τ`, resp. `a = b = ε`).

---

## 8. Requests

1. **README §3 (M05 row) and root file:** the module has a fourth file `Domain/Boundary.lean`
   (packing, tube estimate, boundary integrability and its dyadic corollaries). The root file
   `BrunaOrtegaCerda.lean` should import all four `Domain/*` files (the root owner decides). The
   four files are `module`s with `public import` and `@[expose] public noncomputable section`;
   checked: a `module` can `public import` them, and a plain file (such as the plain root, README
   §2.9) can `import` them (and unfold `nearestPt`). Note for all modules: a `module` file cannot
   import a plain file ("cannot import non-`module` … from `module`"). (Done: the root imports all
   four files.)
2. **M00 (`Basic.lean`):** please do not declare the general `bdist` lemmas provided here
   (`BrOC.lipschitzWith_bdist`, `BrOC.continuous_bdist`, `BrOC.measurable_bdist`,
   `BrOC.bdist_nonneg`, `BrOC.bdist_pos`, `BrOC.bdist_pos_iff`, `BrOC.bdist_comparable`,
   `BrOC.bdist_le_diam`), to avoid duplicate declarations; the ball/disc specific facts
   (`δ(x) = 1 − ‖x‖` on the unit ball, `IsC2Domain` of balls) stay in M00. If M00 already
   declares some of them, the M00 owner decides which file keeps them. M10 may want
   `HasUniformBalls (ball 0 1) 1` (immediate from `δ(x) = 1 − ‖x‖`), M00 or M10 can add it.
3. **M08:** the reflected point is provided only for `δ(x) ≤ R₁` (`IsC2Domain.exists_reflection`,
   measurable `z`); suggested kernel `k(x,y) = Γ(x − y) − 1_{δ(x) ≤ R₁} h_x(y)` (§3.5 above). The
   boundary estimates are `IsC2Domain.lintegral_bdist_rpow_neg_le`,
   `IsC2Domain.lintegral_compl_ball_le`, `IsC2Domain.lintegral_ball_edist_le` (`0 ≤ s < 1`); choose
   the Schur exponent `a` with `a q < 1` and `a q' < 1`.
4. **M06:** use `exists_besicovitchFamilies` and `BesicovitchFamilies.lintegral_le_of_forall_ball`
   (`κ = 3`); since rv2 F2 no measurability of `F`, `G` is required (M06 Request 3).
5. No change to `Defs.lean` requested.
