# M17 — §5.3: hyperbolic stability and subsequences (`𝒜_p`), Theorem 5.3 (`ℬ_p`)

**Paper.** §5.3, journal pp. 588–589 (PDF pp. 19–20), TeX ll. 1038–1100. (p. 590 is the reference list.)

**Lean files** (plain files: they import plain OC/M12 files).
- `BrunaOrtegaCerda/Zeros/Stability.lean`: the dyadic condition as a sum over `ℕ × ℕ`, subsequences,
  the geometry of dyadic regions under pseudo-hyperbolic perturbation, the abstract transfer lemma,
  `BrOC.zeroSeq_A_subtype`, `BrOC.zeroSeq_A_hyperbolic`. Imports `BrunaOrtegaCerda.Defs`,
  `OrtegaCerdaMultipliers.Foundations.DiscGeometry`.
- `BrunaOrtegaCerda/Zeros/Theorem53.lean`: the kernels `qKernel`, `qOp` (`= Q`), `psiKernel`, the identity
  for `Q[u]`, the solution `v = 𝕂[ν] + ℙ[u]`, `BrOC.theorem5_3`. Imports `BrunaOrtegaCerda.Disc.Decomposition`,
  `BrunaOrtegaCerda.Zeros.Stability`.
- When the proofs are written, both files import M15's `Zeros/Theorem51.lean` (and `Zeros/Classes.lean`,
  `Zeros/LogModulus.lean`) for the facts listed under "Requests".

Helpers live in `BrOC.Stab`.

**Depends on.**
- M00: `disc`, `arg02pi`, `dyadicRegion`, `dyadicAnnulus`, `dyadicCount`, `annulusCount`, `DyadicCondition`,
  `RadialCondition`, `MemA`, `MemB`, `IsZeroSeqOf`, `discKernel`, `discSolution`, `harmonicBergmanKernel`,
  `harmonicProj`, `IsWeakLaplacian`.
- M02 (`WeakLaplacian.lean`): `IsWeakLaplacian.add_zero`, `IsWeakLaplacian.locallyIntegrableOn`.
- M12: `disc_decomposition`, `lemma4_1`, `Disc.isWeakLaplacian_harmonicProj`, `Disc.isWeakLaplacian_discSolution`,
  `Disc.stronglyMeasurable_discSolution`, `Disc.ae_integrable_discKernel`, `Disc.ae_measure_singleton_eq_zero`,
  `Disc.IsFlat`, `Disc.IsFlat.integrable`, `Disc.integral_eq_integral_mul_laplacian_of_isFlat`,
  `Disc.measure_lt_top_of_lintegral`, `Disc.measurable_harmonicBergmanKernel`,
  `Disc.abs_harmonicBergmanKernel_le_of_norm_le`, `Disc.laplacian_one_sub_normSq_mul_re` (RegKernel).
- OC (`Foundations/DiscGeometry.lean`, `Foundations/Basic.lean`, `Foundations/Wirtinger.lean`):
  `OC.pseudoHyp`, `OC.pseudoHyp_comm`, `OC.pseudoHyp_nonneg`, `OC.pseudoHyp_zero_right`,
  `OC.one_sub_normSq_comparable`, `OC.pseudoBall_subset_ball`, `OC.norm_one_sub_conj_mul_sq_sub`,
  `OC.one_sub_mul_le_norm_one_sub_conj_mul`, `OC.mobius`, `OC.hasDerivAt_mobius`, `OC.lap_comp_holomorphic`,
  `OC.lap_comp_normSq`, `OC.laplacian_eq_four_mul_lap`.
- M15 (cited by statement, see "Requests"): `theorem5_1_A` (pinned); `MemA.memB`; `MemB.memW`;
  `MemW.memA_one`; `IsZeroSeqOf.finite_norm_le`; `IsZeroSeqOf.isWeakLaplacian_log_norm` (for `Stab.diracSum`).
- OC (`LogModulus.lean`, `LogModulusWeak.lean`): `OC.IsWeakLogModulus`,
  `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus`, `OC.weylLaplacian`, `OC.logKernel`,
  `OC.laplacian_testFunction`.

**Provides.** `BrOC.zeroSeq_A_subtype`, `BrOC.zeroSeq_A_hyperbolic`, `BrOC.theorem5_3`; helpers
`Stab.DyadicCondition.subtype`, `Stab.RadialCondition.subtype`, `Stab.DyadicCondition.of_pseudoHyp_lt`,
`Stab.exists_isWeakLaplacian_posPart_memLp`, `Stab.harmonicProj_add_integral_psiKernel`,
`Stab.ae_eq_qOp_add_integral`, `Stab.memB_of_ae_log_norm_eq`, `Stab.diracSum`, `Stab.zeroCount`,
`Stab.exists_isZeroSeqOf_log_norm_ae_eq` (the a.e. converse of `Δ log|f| = 2πΣδ`).

---

## 0. Overview and route changes

**Subsequences of 𝒜_p zero sequences.** `n_{kj}` of a subsequence is `≤` `n_{kj}` of the sequence, so (6)
passes to subsequences; Theorem 5.1 both ways (§1).

**Hyperbolic stability.** "Immediate from the characterization": we make precise that a pseudo-hyperbolic
`δ`-neighbourhood of a dyadic region `T_{kj}` meets at most `M(δ)` regions `T_{k'j'}`, all with
`|k − k'| < K(δ)` (§§2–3). Then `n_{kj}(b) ≤ Σ_{(k',j') near (k,j)} n_{k'j'}(a)` for `k ≥ k₀(δ)`
(the finitely many indices with `a_i = 0`, which lie in no region, only affect `k < k₀`), and an abstract
counting lemma (convexity `(Σ_{l ≤ M} x_l)^p ≤ M^{p−1} Σ x_l^p` and an exchange of sums) gives
`Σ_{k ≥ k₀} 2^{−2k} Σ_j n_{kj}(b)^p ≤ M^p 4^K Σ_k 2^{−2k} Σ_j n_{kj}(a)^p` (§4). The statement needs
`b_n ∈ 𝔻` (with `b_n = 1/ā_n` the Lean quotient is `0 < δ`); `0 < δ` is not needed.

**Theorem 5.3, `1 < p < ∞`.** The paper writes `u(z) = Q[u](z) + (1/2π)∫{…}dμ` by applying the pointwise
formula for `v(0)` to `u ∘ φ_z` and changing variables. Our `disc_decomposition` is an a.e. statement and
`u = log|f|` has no meaningful pointwise values on a null set, so we **do not use automorphisms**
(NOTEBOOK N17-3, S): the identity we need,

`Q[u](z) = ℙ[u](z) + (4π)⁻¹ ∫_𝔻 |z|² ((1 − |ζ|²)/|1 − ζ̄z|)² dμ(ζ)` **for every** `z ∈ 𝔻`,

is the extended Green identity (`Disc.integral_eq_integral_mul_laplacian_of_isFlat`) for the flat function
`ψ_z(ζ) = (4π)⁻¹|z|²(1 − |ζ|²)²/|1 − ζ̄z|²`, whose Laplacian in `ζ` is `π⁻¹(q(z, ζ) − P(z, ζ))`
(`q` the kernel of `Q`, `P` that of `ℙ`; checked with sympy, proof in §5.4). The printed identity lacks the
constant (`(4π)⁻¹`, or `(2π)⁻¹` with the printed normalisation of (4)) — NOTEBOOK E-01/E-18.
Then `v = 𝕂[ν] + ℙ[u]` satisfies `Δv = ν` and, for a.e. `z` (not an atom of `ν`, `K(z,·) ∈ L¹(ν)`),
`v(z) = ∫K(z,·)dν + ℙ[u](z) ≤ ∫ψ_z dν + ℙ[u](z) ≤ ∫ψ_z dμ + ℙ[u](z) = Q[u](z) ≤ Q[u⁺](z)`,
using `K(z, ζ) ≤ ψ_z(ζ)` for `ζ ≠ z` (`log s + 1 − s ≤ 0`; it fails at `ζ = z` in Lean, `log 0 = 0`).
Finally `q(z, ζ) ≤ 4|1 − zζ̄|⁻²` (because `|1 − ζ̄z| ≥ 1 − |z|`), so `v⁺ ≤ (4/π) T(u⁺)` with `T` the
operator of **Lemma 4.1**: no new Schur test is needed (NOTEBOOK N17-4, S).

**Theorem 5.3, `p = 1`.** The Schur argument fails (NOTEBOOK E-08: the kernel
`((1−|z|²)/|1−ζ̄z|²)²` is not bounded on `L¹`). We use `ℬ_1 ⊆ 𝒲_1 = 𝒜_1 ⊆ ℬ_1` (M15) and the 𝒜_1 result
`zeroSeq_A_subtype` (§1). (Equivalently: `theorem5_1_W` and `RadialCondition.subtype`.)

**From `v` to `g ∈ ℬ_p`.** With `ν = diracSum (a ∘ val) = 2π Σ_{i ∈ s} δ_{a_i}`, §7a proves
"`Δv = 2πΣδ_{b_i}` ⇒ `v = log|g|` a.e. with `IsZeroSeqOf g b`" from OC `LogModulus`. OC needs a `v`
continuous off the zeros, while `v = 𝕂[ν] + ℙ[u]` is only an a.e. class: we first build a continuous
representative by Weyl's lemma on balls and gluing (7a.5–7a.7). Then `log⁺|g| = v⁺` a.e. gives `g ∈ ℬ_p`
(`memB_of_ae_log_norm_eq`).

**`u ∈ L¹(𝔻)`.** The decomposition and the Green identity need `u = log|f| ∈ L¹(𝔻)`, not only
`u⁺ ∈ L^p`: this is `ℬ_p ⊆ ℬ_1 ⊆ 𝒲_1 = 𝒜_1` (M15, "the negative part of a subharmonic function is
controlled by the positive part", p. 586).

---

## 1. `Stability.lean`: the dyadic condition, subsequences

### 1.1 `dyadicWeight`, `dyadicCondition_iff_tsum`

`dyadicWeight (k, j) = 2^{−2k}` if `1 ≤ j ≤ 2^k`, else `0`. By `ENNReal.tsum_prod'`,
`Σ'_{x : ℕ×ℕ} w x n_x^p = Σ'_k Σ'_j dyadicWeight (k, j) n_{kj}^p`. For fixed `k`,
`dyadicWeight (k, j) * n_{kj}^p = (↑(Finset.Icc 1 (2^k)) : Set ℕ).indicator (fun j ↦ 2^{−2k} n_{kj}^p) j`
(`dyadicWeight`, `Finset.coe_Icc`, `Set.indicator_apply`, `Set.mem_Icc`, `ite_mul`, `zero_mul`), and
`Σ'_j s.indicator φ j = Σ_{j ∈ s} φ j` (`sum_eq_tsum_indicator` read backwards); then `Finset.mul_sum`. So the two sums are equal (`tsum_congr`) and the iff is
`Iff.rfl` after rewriting.

### 1.2 `dyadicCount_lt_top`

`T_{kj} ⊆ {z | ‖z‖ ≤ 1 − 2^{−k−1}}`, so `{i | a i ∈ T_{kj}} ⊆ {i | ‖a i‖ ≤ 1 − 2^{−k−1}}`, finite by
`hfin` (`1 − 2^{−k−1} < 1`). `Set.Finite.encard_lt_top` and the cast `ℕ∞ → ℝ≥0∞` (`ENat.toENNReal_lt_top`,
or `simp`).

### 1.3 `dyadicCount_subtype_le`, `annulusCount_subtype_le`

`{i : s | a i ∈ T} = Subtype.val ⁻¹' {i | a i ∈ T}` and `Subtype.val '' (Subtype.val ⁻¹' X) ⊆ X`;
`(Subtype.val '' A).encard = A.encard` (`Set.InjOn.encard_image Subtype.val_injective.injOn`), then
`Set.encard_le_encard` (`encard_mono`) and the monotone cast `ℕ∞ → ℝ≥0∞` (`ENat.toENNReal_le`).

### 1.4 `DyadicCondition.subtype`, `RadialCondition.subtype` (`0 ≤ p`)

Termwise: `n_{kj}(a|s)^p ≤ n_{kj}(a)^p` (`ENNReal.rpow_le_rpow` (needs `0 ≤ p`), 1.3), `Finset.sum_le_sum`,
`mul_le_mul_right` (or `gcongr`), `ENNReal.tsum_le_tsum`, `lt_of_le_of_lt`. Same for (7) with `annulusCount`.

### 1.5 `BrOC.zeroSeq_A_subtype`

Let `⟨f, hfA, hf⟩`. `ha := hf.2.2.1`, `hfin := hf.finite_norm_le` (M15 request 4). `(theorem5_1_A hp a ha
hfin).1 ⟨f, hfA, hf⟩ : DyadicCondition p a`, then 1.4 (`0 ≤ p`). For the subsequence `a ∘ val`:
`ha' i = ha i`, `hfin' r hr = (hfin r hr).preimage Subtype.val_injective.injOn` (the set is
`Subtype.val ⁻¹' {i | ‖a i‖ ≤ r}`, `Set.Finite.preimage`). Conclude with `(theorem5_1_A hp _ ha' hfin').2`.

---

## 2. Geometry of the dyadic regions

Write `h_k = 2·2^{−k}·π` (Lean `2 * (2:ℝ)⁻¹ ^ k * Real.pi`). `z ∈ T_{kj}` means
`1 − 2^{−k} < |z| ≤ 1 − 2^{−k−1}` and `(j − 1)h_k < arg02pi z ≤ j h_k`.

### 2.1 `arg02pi_mem_Ioc`

`toIocMod_mem_Ioc Real.two_pi_pos 0 (arg z) : _ ∈ Ioc 0 (0 + 2π)`; `zero_add`.

### 2.2 `exp_arg02pi_mul_I` (`z ≠ 0`)

`arg02pi z = arg z − toIocDiv two_pi_pos 0 (arg z) • (2π)` (`self_sub_toIocDiv_zsmul`). So
`exp(arg02pi z · I) = exp(arg z · I) · exp(−n·(2πI))` (`Complex.ofReal_sub`, `sub_mul`, `Complex.exp_sub`,
`zsmul_eq_mul`, push casts) `= exp(arg z · I)` (`Complex.exp_int_mul_two_pi_mul_I`, after `neg`/`div_one`;
or use `Complex.exp_mul_I_periodic.sub_zsmul_eq`). And `‖z‖ · exp(arg z · I) = z`
(`Complex.norm_mul_exp_arg_mul_I`), so `exp(arg z · I) = z/‖z‖` (`eq_div_iff`, `‖z‖ ≠ 0` cast to `ℂ`:
`Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)`).

### 2.3 `one_sub_norm_mem_of_mem_dyadicRegion`, `index_mem_of_mem_dyadicRegion`, `mem_disc_of_mem_dyadicRegion`

- Radial: from `1 − 2^{−k} < ‖z‖ ≤ 1 − 2^{−k−1}` by `linarith` (`(2:ℝ)⁻¹ ^ (k+1)` as is).
- Index: `A := arg02pi z ∈ (0, 2π]` (2.1). From `0 < A ≤ j h_k`: `0 < j` (else `j h_k = 0`), so `1 ≤ j`
  (`Nat.one_le_iff_ne_zero`; cast with `Nat.cast_pos`). From `(j − 1) h_k < A ≤ 2π`:
  `(j − 1)·2·2^{−k} < 2`, i.e. `(j : ℝ) − 1 < 2^k` (multiply by `2^k/2`, `(2:ℝ)⁻¹ ^ k * 2 ^ k = 1`:
  `inv_pow`, `inv_mul_cancel₀`), so `j < 2^k + 1` in `ℕ` (`exact_mod_cast`), `j ≤ 2^k`.
- `‖z‖ ≤ 1 − 2^{−k−1} < 1` (`mem_ball_zero_iff`) and `‖z‖ > 1 − 2^{−k} ≥ 0` so `z ≠ 0`.

### 2.4 `exists_mem_dyadicRegion` (`z ∈ 𝔻`, `z ≠ 0`)

Let `x = 1 − ‖z‖ ∈ (0, 1)`.
- *Generation.* `∃ n, (2:ℝ)⁻¹ ^ (n+1) ≤ x` (`exists_pow_lt_of_lt_one hx (by norm_num : (2:ℝ)⁻¹ < 1)`, then
  `le_of_lt`). Let `k = Nat.find` of this. Then `2^{−k−1} ≤ x` (`Nat.find_spec`), and `x < 2^{−k}`:
  if `k = 0`, `x < 1 = 2^0`; if `k = k' + 1`, `¬ 2^{−k'−1} ≤ x` by `Nat.find_min`. So
  `1 − 2^{−k} < ‖z‖ ≤ 1 − 2^{−k−1}`.
- *Angle.* `A = arg02pi z ∈ (0, 2π]`, `j := ⌈A / h_k⌉₊`. Then `A/h_k > 0`, so `1 ≤ j` (`Nat.one_le_ceil_iff`
  / `Nat.ceil_pos`); `A/h_k ≤ j` (`Nat.le_ceil`) gives `A ≤ j h_k`; `j < A/h_k + 1` (`Nat.ceil_lt_add_one`,
  `A/h_k ≥ 0`) gives `(j − 1) h_k < A` (`div_lt_iff₀`, `h_k > 0`). Unfold `dyadicRegion`.

### 2.5 `one_sub_norm_le_of_pseudoHyp_lt` (`z, w ∈ 𝔻`, `δ < 1`, `ρ(z, w) < δ`)

`δ > 0` (`OC.pseudoHyp_nonneg`). `OC.one_sub_normSq_comparable hz hw hδ h` (center `a = z`) gives
`(1 − δ)/(1 + δ) (1 − ‖z‖²) ≤ 1 − ‖w‖²`. Then
`1 − ‖w‖ ≥ (1 − ‖w‖²)/2` (`1 + ‖w‖ ≤ 2`), `1 − ‖z‖² ≥ 1 − ‖z‖` (`‖z‖² ≤ ‖z‖`, `‖z‖ ≤ 1`),
`(1−δ)/(1+δ)/2 ≥ (1−δ)/4` (`1 + δ ≤ 2`, `1 − δ > 0`). `nlinarith`/`calc` with `div_le_div_iff₀`.

### 2.6 `norm_sub_lt_of_pseudoHyp_lt`

`OC.pseudoBall_subset_ball hz hδ ⟨hw, h⟩ : w ∈ ball z (δ (1 − ‖z‖²)/(1 − δ))`, so
`‖w − z‖ < δ(1 − ‖z‖²)/(1 − δ)` (`mem_ball`, `dist_eq_norm`). With `0 < δ < 1`, `1 − ‖z‖² = (1−‖z‖)(1+‖z‖)`,
`δ(1 + ‖z‖) < 2`: `δ(1 − ‖z‖²)/(1 − δ) ≤ 2(1 − ‖z‖)/(1 − δ)` (`div_le_div_of_nonneg_right`, `nlinarith`).

### 2.7 `norm_div_norm_sub_div_norm_le` (`z ≠ 0`)

Write `ŵ = w/‖w‖`, `ẑ = z/‖z‖` (complex casts of norms).
`‖ŵ − ẑ‖ ≤ ‖w/‖w‖ − w/‖z‖‖ + ‖w/‖z‖ − z/‖z‖‖` (`norm_sub_le_norm_sub_add_norm_sub`).
- Second term: `‖w − z‖/‖z‖` (`sub_div`, `norm_div`, `Complex.norm_real`, `abs_norm`).
- First term: if `w = 0` it is `0`. Else `‖w‖ · |1/‖w‖ − 1/‖z‖| = |‖z‖ − ‖w‖|/‖z‖ ≤ ‖w − z‖/‖z‖`
  (`abs_norm_sub_norm_le`, `norm_sub_rev`; `field_simp`).
Sum `≤ 2‖w − z‖/‖z‖`.

### 2.8 `exists_int_abs_sub_le` (chord and arc)

Let `t = toIocMod two_pi_pos (−π) (B − A) ∈ (−π, π]` (`toIocMod_mem_Ioc`), `m = toIocDiv two_pi_pos (−π) (B − A)`,
so `t = B − A − m·2π` (`self_sub_toIocDiv_zsmul`, `zsmul_eq_mul`). Then
- `exp(BI) − exp(AI) = exp(AI)(exp((B − A)I) − 1)` and `‖exp(AI)‖ = 1` (`Complex.norm_exp_ofReal_mul_I`),
  `exp((B − A)I) = exp(tI)` (periodicity: `Complex.exp_mul_I_periodic.sub_zsmul_eq` or
  `Complex.exp_int_mul_two_pi_mul_I`). So `‖exp(BI) − exp(AI)‖ = ‖exp(I t) − 1‖ = |2 sin(t/2)|`
  (`Complex.norm_exp_I_mul_ofReal_sub_one`, `mul_comm`, `Real.norm_eq_abs`).
- `|t/2| ≤ π/2`; Jordan: `Real.mul_le_sin : 0 ≤ x → x ≤ π/2 → 2/π · x ≤ sin x`, applied to `|t|/2`
  (for `t < 0` use `Real.sin_neg` and `abs_neg`; `Real.sin_nonneg_of_nonneg_of_le_pi` to drop the absolute
  value): `|sin(t/2)| = sin(|t|/2) ≥ (2/π)|t|/2 = |t|/π`.
So `|t| ≤ (π/2)·2|sin(t/2)| = (π/2)‖exp(BI) − exp(AI)‖`, and `|B − A − 2πm| = |t|`.

### 2.8a `exists_int_abs_arg02pi_sub_le` (`z, w ≠ 0`)

By 2.2, `exp(arg02pi w · I) − exp(arg02pi z · I) = w/‖w‖ − z/‖z‖`, of norm `≤ 2‖w − z‖/‖z‖` (2.7). By 2.8
with `A = arg02pi z`, `B = arg02pi w`: `∃ m`, `|B − A − 2πm| ≤ (π/2)·2‖w − z‖/‖z‖ = π‖w − z‖/‖z‖`
(`mul_div_assoc`, `ring_nf`; monotonicity `mul_le_mul_of_nonneg_left`, `π/2 ≥ 0`).

### 2.9 `card_le_of_forall_exists_mem_Ioc` (`h > 0`, `η ≥ 0`)

Let `a = ⌈(c − η)/h⌉`, `b = ⌈(c + η)/h⌉` (integers). For `j ∈ t` with its `β`:
- `(j−1)h < β ≤ c + η` ⇒ `(j : ℝ) − 1 < (c+η)/h` (`lt_div_iff₀`) ⇒ `(j : ℤ) − 1 < b` (`Int.lt_ceil`) ⇒
  `(j : ℤ) ≤ b`;
- `c − η ≤ β ≤ jh` ⇒ `(c−η)/h ≤ j` (`div_le_iff₀`) ⇒ `a ≤ j` (`Int.ceil_le`).
So `j ↦ (j : ℤ)` maps `t` injectively (`Nat.cast_injective`) into `Finset.Icc a b`:
`t.card ≤ (Finset.Icc a b).card = (b + 1 − a).toNat` (`Finset.card_le_card_of_injOn`, `Int.card_Icc`).
In `ℝ`: `((b + 1 − a).toNat : ℝ) ≤ max (b + 1 − a) 0` and `b < (c+η)/h + 1` (`Int.ceil_lt_add_one`),
`a ≥ (c−η)/h` (`Int.le_ceil`), so `b + 1 − a < 2η/h + 2`; `0 ≤ 2η/h + 2`. (`Int.toNat_of_nonneg`, case split
on the sign of `b + 1 − a`.) (~30 lines.)

---

## 3. Near regions

`IsNear δ x y :⇔ ∃ z ∈ T_x, ∃ w ∈ T_y, ρ(z, w) < δ`, `ρ = OC.pseudoHyp`.
`nearSet δ K x = (range (x.1+K+1) ×ˢ range (2^(x.1+K)+1)).filter (IsNear δ x)` (classical).

### 3.1 `IsNear.symm`, `IsNear.mono`, `IsNear.index_mem`

Swap the witnesses, `OC.pseudoHyp_comm`. `mono`: same witnesses, `lt_of_lt_of_le`. `index_mem`: 2.3 applied to the witness `w ∈ T_y`.

### 3.2 `exists_index_gap` (`δ < 1`)

Pick `K` with `8/(1 − δ) < 2^K` (`pow_unbounded_of_one_lt _ one_lt_two`). Let `z ∈ T_x`, `w ∈ T_y`,
`ρ(z,w) < δ`; `z, w ∈ 𝔻` (2.3). By 2.5 and 2.3:
`2^{−y.1} > 1 − ‖w‖ ≥ (1−δ)/4 · (1 − ‖z‖) ≥ (1−δ)/4 · 2^{−x.1−1}`, i.e. `2^{y.1} < 8/(1−δ) · 2^{x.1} < 2^{x.1+K}`
(multiply out; `pow_add`, `inv_pow`). Hence `y.1 < x.1 + K` (`pow_lt_pow_iff_right₀ one_lt_two`).

### 3.3 `mem_nearSet_of_isNear`

`Finset.mem_filter`, `Finset.mem_product`, `Finset.mem_range`: `y.1 < x.1 + K < x.1 + K + 1` (`hK`), and
`y.2 ≤ 2^{y.1} ≤ 2^{x.1+K}` (3.1, `pow_le_pow_right₀ one_le_two (le_of_lt …)`), so `y.2 < 2^{x.1+K} + 1`.

### 3.4a `card_filter_isNear_le_of_lt` (fine generations: `16/(1 − δ) < 2^k`)

Let `J := t.filter (IsNear δ (k, j) (k', ·))`, `E := 2/(1 − δ)`, `h_k = 2·2^{−k}π`. If `δ ≤ 0`, `J = ∅`
(`ρ ≥ 0`, `OC.pseudoHyp_nonneg`) and the bound is `≥ 0`. Let `0 < δ < 1`; then `2^k > 16/(1 − δ) > 16`, so
`2^{−k} < 1/16`. For `j' ∈ J` take witnesses `z ∈ T_{kj}`, `w ∈ T_{k'j'}` with `ρ(z, w) < δ`. Then
- `‖z‖ > 1 − 2^{−k} ≥ 1/2` (2.3), `z, w ≠ 0` (2.3);
- `‖w − z‖ < E (1 − ‖z‖) < E 2^{−k}` (2.6, 2.3);
- `k' < k + K` (`hK`), so `2^{k'} · 2^{−k} ≤ 2^K`;
- by 2.8a, `∃ m ∈ ℤ`: `|B_w − A_z − 2πm| ≤ π‖w − z‖/‖z‖ ≤ 2π‖w − z‖ < 2πE 2^{−k} = 4π/((1 − δ)2^k) < π/4`,
  where `A_z = arg02pi z`, `B_w = arg02pi w ∈ (0, 2π]` (2.1). Hence `|2πm| < |B_w − A_z| + π/4 < 2π + π/4`,
  so `|(m : ℝ)| < 9/8` and `m ∈ {−1, 0, 1}` (`Int.cast_abs`, `Int.abs_le_one_iff`/`omega` after
  `exact_mod_cast`).
- With `c := (j − 1/2) h_k`: `|A_z − c| ≤ h_k/2` (from `(j−1)h_k < A_z ≤ jh_k`), so
  `|B_w − (c + 2πm)| ≤ η := h_k/2 + 2πE2^{−k} = 2π 2^{−k} (1/2 + E)`, and `B_w ∈ Ioc ((j'−1)h_{k'}) (j' h_{k'})`
  (`w ∈ T_{k'j'}`).
So `J ⊆ J₋₁ ∪ J₀ ∪ J₁` with `J_m := t.filter (fun j' ↦ ∃ β ∈ Ioc ((j'−1)h_{k'}) (j' h_{k'}), |β − (c + 2πm)| ≤ η)`
(classical), and by 2.9 (`h = h_{k'} > 0`, `η ≥ 0`): `#J_m ≤ 2η/h_{k'} + 2 = 2^{k'}2^{−k}(1 + 2E) + 2 ≤
2^K(1 + 4/(1 − δ)) + 2`. `Finset.card_union_le` (twice), `Finset.card_le_card`, cast to `ℝ`:
`#J ≤ 3 (2^K (1 + 4/(1 − δ)) + 2)`. (~70 lines.)

### 3.4 `exists_card_filter_isNear_le` (angular count)

`A := ⌈16·2^K/(1 − δ) + 3(2^K(1 + 4/(1 − δ)) + 2)⌉₊`. Given `k, j, k', t`, let `J` as in 3.4a.
- If `2^k ≤ 16/(1 − δ)`: every `j' ∈ J` has `1 ≤ j' ≤ 2^{k'}` (3.1) and `k' < k + K` (`hK`), so
  `J ⊆ Finset.Icc 1 (2^{k'})`, `#J ≤ 2^{k'} ≤ 2^{k+K} = 2^k 2^K ≤ 16·2^K/(1 − δ)` (`Nat.card_Icc`,
  `Finset.card_le_card`, `pow_le_pow_right₀`, casts).
- Else 3.4a.
In both cases `(#J : ℝ) ≤` the real inside the ceiling, so `#J ≤ A` (`Nat.le_ceil`, `Nat.cast_le`).

### 3.5 `exists_card_nearSet_le`

`M := (2K + 1)·A` with `A` from 3.4. Let `S = nearSet δ K x`, `s = range (x.1+K+1)`,
`t = range (2^(x.1+K)+1)`. Fiberwise over `Prod.fst` (`Finset.card_eq_sum_card_fiberwise`, maps `S → s`):
`#S = Σ_{k' ∈ s} #(S.filter (·.1 = k'))`, and `#(S.filter (·.1 = k')) ≤ #(t.filter (IsNear δ x (k', ·)))`
(`Finset.card_le_card_of_injOn Prod.snd`) `≤ A` (3.4). Moreover the fiber is empty unless `x.1 < k' + K`
(3.1 symmetry + `hK`). So only `k' ∈ s.filter (x.1 < · + K)` count, and this set has at most `2K + 1`
elements (it is contained in `Finset.Ico (x.1 + 1 − K) (x.1 + K + 1)`, `Nat.card_Ico`). `Finset.sum_le_card_nsmul`.

---

## 4. Transfer of (6)

### 4.1 `tsum_mul_rpow_le_of_le_sum` (abstract; `p ≥ 1`)

1. *Pointwise.* For each `x`: `w₁ x * f x ^ p ≤ M^{p−1} * Σ_{y ∈ N x} w₁ x * g y ^ p`. If `w₁ x = 0` both sides
   are `0`/`≥ 0`. Else `f x ^ p ≤ (Σ_{N x} g)^p` (`ENNReal.rpow_le_rpow (hfg x hx) (by linarith)`)
   `≤ (#N x)^{p−1} Σ_{N x} g^p` (`ENNReal.rpow_sum_le_const_mul_sum_rpow hp`) `≤ M^{p−1} Σ_{N x} g^p`
   (`ENNReal.rpow_le_rpow (Nat.cast_le.2 (hcard x)) (sub_nonneg.2 hp)`); multiply by `w₁ x`, `Finset.mul_sum`.
2. *Exchange.* `Σ_{y∈N x} φ y = Σ'_y if y ∈ N x then φ y else 0` (`sum_eq_tsum_indicator`/`Finset.tsum_subtype`).
   `Σ'_x Σ'_y [y ∈ N x] w₁ x g(y)^p = Σ'_y g(y)^p · Σ'_x [y ∈ N x] w₁ x` (`ENNReal.tsum_comm`,
   `ENNReal.tsum_mul_left`/`_right`, `ite_mul`).
3. *Column bound.* For each `y`, termwise `[y ∈ N x] w₁ x ≤ [x ∈ N y] C w₂ y` (if `y ∈ N x` and `w₁ x ≠ 0`:
   `hsymm`, `hw`); so `Σ'_x [y ∈ N x] w₁ x ≤ C w₂ y · #(N y) ≤ C w₂ y · M` (`tsum` of a finitely supported
   constant: `sum_eq_tsum_indicator`, `Finset.sum_const`, `nsmul_eq_mul`).
4. Combine (`ENNReal.tsum_le_tsum`, `ENNReal.tsum_mul_left`, `mul_comm`, `mul_assoc`).

### 4.2 `dyadicCount_le_sum_nearSet`

`{i | b i ∈ T_x} ⊆ ⋃_{y ∈ nearSet δ K x} {i | a i ∈ T_y}`; then `Finset.set_encard_biUnion_le` (casts:
`ENat.toENNReal_le`, and the cast of a finite sum by `Finset.induction_on` with `ENat.toENNReal_add`,
or `push_cast`). Proof of the inclusion: let `b i ∈ T_x`.
- `a i ≠ 0`: else `ρ(b i, 0) = ‖b i‖` (`OC.pseudoHyp_zero_right`) `< δ ≤ 1 − 2^{−k₀} ≤ 1 − 2^{−x.1} < ‖b i‖`
  (`pow_le_pow_of_le_one`, `hx`, 2.3) — contradiction.
- `a i ∈ 𝔻 \ {0}`, so `a i ∈ T_y` for some `y` (2.4); `IsNear δ x y` with witnesses `b i`, `a i` (`hab i`);
  `y ∈ nearSet δ K x` (3.3).

### 4.3 `finite_norm_le_of_pseudoHyp_lt`

For `r < 1` and `‖b i‖ ≤ r`: by 2.5 with `(z, w) = (b i, a i)` (`OC.pseudoHyp_comm`),
`1 − ‖a i‖ ≥ (1−δ)/4 · (1 − ‖b i‖) ≥ (1−δ)/4 · (1 − r)`, so `‖a i‖ ≤ r' := 1 − (1−δ)(1−r)/4 < 1`.
`{i | ‖b i‖ ≤ r} ⊆ {i | ‖a i‖ ≤ r'}` (`Set.Finite.subset`). (Uses `δ < 1`: `(1−δ)(1−r) > 0`.)

### 4.3a `tsum_dyadicWeight_low_lt_top` (`p ≥ 0`)

The summand vanishes unless `x.1 < k₀` and `1 ≤ x.2 ≤ 2^{x.1}`, i.e. outside the finset
`S = range k₀ ×ˢ range (2^{k₀} + 1)`; so the `tsum` is `Σ_{x ∈ S}` (`tsum_eq_sum`, `dyadicWeight`, `split_ifs`,
`pow_le_pow_right₀`). Each term is `< ∞`: `dyadicWeight x ≤ 1`, `dyadicCount b x.1 x.2 < ∞` (1.2), and
`ENNReal.rpow_lt_top_of_nonneg hp`; `ENNReal.mul_lt_top`, `ENNReal.sum_lt_top`.

### 4.4 `DyadicCondition.of_pseudoHyp_lt` (`p ≥ 1`)

Let `K` (3.2), `M` (3.5), `k₀` with `δ ≤ 1 − 2^{−k₀}` (if `δ ≤ 0` take `k₀ = 0`; else
`exists_pow_lt_of_lt_one (sub_pos.2 hδ) (two_inv_lt_one)` gives `2^{−k₀} < 1 − δ`). By 1.1 we must show
`Σ'_x dyadicWeight x · n_x(b)^p < ∞`. Split `dyadicWeight = w₁ + w₀` with
`w₁ x = if k₀ ≤ x.1 then dyadicWeight x else 0`, `w₀ x = if x.1 < k₀ then dyadicWeight x else 0`
(`ENNReal.tsum_add`, `add_mul`, pointwise `split_ifs`).
- *Finite part:* `tsum_dyadicWeight_low_lt_top` (4.3a).
- *Main part.* Apply 4.1 with `α = ℕ × ℕ`, `w₁`, `w₂ = dyadicWeight`, `f = n(b)`, `g = n(a)`,
  `N = nearSet δ K`, `C = 4^K`:
  - `hcard`: 3.5;
  - `hsymm`: `w₁ x ≠ 0` ⇒ `1 ≤ x.2 ≤ 2^{x.1}`; `y ∈ nearSet δ K x` ⇒ `IsNear δ x y` ⇒ `IsNear δ y x` ⇒
    `x ∈ nearSet δ K y` (3.3);
  - `hw`: `w₂ y = 2^{−2y.1}` (`y` valid by 3.1) and `y.1 < x.1 + K` ⇒ `2^{−2x.1} ≤ 4^K 2^{−2y.1}`
    (`(2:ℝ≥0∞)⁻¹ ^ (2 x.1) * 2^(2 x.1) = 1`, `pow_le_pow_right₀`; cleanest: compare `2^{2y.1} ≤ 4^K 2^{2x.1}`
    and use `ENNReal.inv_pow`, `ENNReal.inv_le_inv`);
  - `hfg`: 4.2 (`hk₀`, `k₀ ≤ x.1` from `w₁ x ≠ 0`; `hab` with `OC.pseudoHyp_comm`).
  So `Σ' w₁ n(b)^p ≤ M^{p−1} M 4^K Σ' dyadicWeight n(a)^p < ∞` (1.1 for `a`; constants finite).

### 4.5 `BrOC.zeroSeq_A_hyperbolic`

`hab' i : OC.pseudoHyp (a i) (b i) < δ` from `hab i` (`OC.pseudoHyp`, `norm_div`). From `⟨f, hfA, hf⟩`:
`ha := hf.2.2.1`, `hfin := hf.finite_norm_le` (M15). `hbfin := finite_norm_le_of_pseudoHyp_lt hδ ha hb hab' hfin`
(4.3). `(theorem5_1_A hp a ha hfin).1 ⟨f, hfA, hf⟩`, 4.4, then `(theorem5_1_A hp b hb hbfin).2`.

---

## 5. `Theorem53.lean`: kernels

Notation: `D = ‖1 − conj ζ * z‖` (`= ‖1 − conj z * ζ‖ = ‖1 − z * conj ζ‖`, conjugates/commutativity:
`map_sub`, `map_one`, `map_mul`, `Complex.conj_conj`, `Complex.norm_conj`, `mul_comm`), `q(z, ζ) = qKernel z ζ
= ((1 − |z|²)/D²)²`, `ψ_z = psiKernel z`.

### 5.1 `psiKernel_nonneg`, `qKernel_nonneg`, `measurable_qKernel`, `discKernel_eq_add_psiKernel`

Positivity (`positivity`; `(4π)⁻¹ > 0`). Measurability: `fun_prop`/`measurability` (`Measurable.div`, norms,
`Complex.continuous_conj.measurable`). `discKernel_eq_add_psiKernel`: unfold both, `ring`.

### 5.2 `discKernel_le_psiKernel` (`ζ ≠ z`)

By 5.1 it suffices that `log(‖ζ−z‖²/D²) + (1−‖ζ‖²)(1−‖z‖²)/D² ≤ 0`.
- `D = 0`: both terms are `log(x/0) = log 0 = 0` and `y/0 = 0` (`div_zero`, `Real.log_zero`).
- `D ≠ 0`: `s := ‖ζ−z‖²/D² > 0` (`ζ ≠ z`), and `(1−‖ζ‖²)(1−‖z‖²)/D² = 1 − s` by
  `OC.norm_one_sub_conj_mul_sq_sub ζ z : ‖1 − conj ζ * z‖² − ‖ζ − z‖² = (1 − ‖ζ‖²)(1 − ‖z‖²)` (`field_simp`).
  `Real.log_le_sub_one_of_pos : 0 < s → log s ≤ s − 1`.
(No hypothesis `z, ζ ∈ 𝔻` is needed.)

### 5.3 `qKernel_le`, `qKernel_le_of_mem` (`z, ζ ∈ 𝔻`)

`D ≥ 1 − ‖ζ‖‖z‖ ≥ 1 − ‖z‖ > 0` (`OC.one_sub_mul_le_norm_one_sub_conj_mul`, `‖ζ‖ ≤ 1`), and
`1 − ‖z‖² = (1 − ‖z‖)(1 + ‖z‖) ≤ 2(1 − ‖z‖)`. Hence `(1 − ‖z‖²)/D ≤ 2` and
`q = ((1 − ‖z‖²)/D)² · D⁻² ≤ 4 D⁻² = 4 ‖1 − z conj ζ‖⁻²` (`div_pow`, `inv_pow`). Also
`D⁻² ≤ (1 − ‖z‖)⁻²` gives `q ≤ 4/(1 − ‖z‖)²`. (`1 − ‖z‖² ≥ 0` for the square bound.)

### 5.4 `psiKernel_eq`, `laplacian_normSq_mobius`, `laplacian_psiKernel` (`1 − conj z * ζ ≠ 0`)

Put `c = conj z * ζ`, `D' = ‖1 − c‖ = D ≠ 0`.
- **`psiKernel_eq`.** `((1 + c)/(1 − c)).re = (1 − ‖c‖²)/‖1 − c‖²` (`Complex.div_re`, `Complex.normSq_apply`,
  or: `(1 + c)·conj(1 − c) = 1 − ‖c‖² + (c − conj c)` and `(c − conj c).re = 0`), `‖c‖² = ‖z‖²‖ζ‖²`.
  `1 − ‖OC.mobius z ζ‖² = (1 − ‖z‖²)(1 − ‖ζ‖²)/D'²` (`OC.mobius`, `norm_div`, `div_pow`,
  `OC.norm_one_sub_conj_mul_sq_sub z ζ`, `field_simp`). Difference:
  `(1 − ‖ζ‖²)[(1 − ‖z‖²‖ζ‖²) − (1 − ‖z‖²)]/D'² = ‖z‖²(1 − ‖ζ‖²)²/D'²`, which is `4π ψ_z(ζ)`
  (`div_pow`, `D = D'`). `field_simp; ring`.
- **`laplacian_normSq_mobius`.** On the open set `U = {w | 1 − conj z * w ≠ 0}` (`isOpen_ne_fun`), `OC.mobius z`
  is holomorphic (`OC.hasDerivAt_mobius`), so `∀ᶠ w in 𝓝 ζ, DifferentiableAt ℂ (OC.mobius z) w` and it is
  `C²` at `ζ` (complex differentiable on an open set ⇒ `ContDiffAt ℝ 2`: `DifferentiableOn.contDiffOn`
  (`Analysis/Complex/CauchyIntegral.lean`, needs `IsOpen`), then `ContDiffOn.restrict_scalars ℝ`). With `u = (‖·‖²)`, `Δ (u ∘ F) = 4 lap (u ∘ F)`
  (`OC.laplacian_eq_four_mul_lap`), `lap (u ∘ F) ζ = lap u (F ζ) · ‖F′ ζ‖²` (`OC.lap_comp_holomorphic`), and
  `lap u = 1` (`OC.lap_comp_normSq` with `F = id`: `deriv id = 1`, `deriv (deriv id) = 0`). Finally
  `‖F′ ζ‖ = ‖1 − conj z * z‖/D'² ` (`OC.hasDerivAt_mobius`, `norm_div`, `norm_neg`, `norm_pow`) and
  `‖1 − conj z * z‖² = (1 − ‖z‖²)²` (`OC.one_sub_conj_mul_self`, `Complex.norm_real`, `sq_abs`), so
  `4 ‖F′ ζ‖² = 4 q(z, ζ)`.
- **`laplacian_psiKernel`.** By `psiKernel_eq` on the neighbourhood `U` of `ζ`,
  `psiKernel z =ᶠ[𝓝 ζ] (4π)⁻¹ • (G − 1 + ‖OC.mobius z ·‖²)`, `G(w) = (1 − ‖w‖²)((1 + conj z w)/(1 − conj z w)).re`
  (`Filter.eventually_of_mem`, `laplacian_congr_nhds`). Linearity: `laplacian_smul`, `ContDiffAt.laplacian_add`,
  `ContDiffAt.laplacian_sub` (both pieces `C²` at `ζ`: products/quotients of smooth functions with
  nonvanishing denominator); `Δ (fun _ ↦ 1) = 0` (`laplacian_const`, a `simp` lemma).
  `Δ G ζ = −4 P(z, ζ)` (`Disc.laplacian_one_sub_normSq_mul_re h`), `Δ ‖φ_z‖² = 4q` (above). So
  `Δψ_z(ζ) = (4π)⁻¹(−4P + 4q) = π⁻¹(q − P)`. (sympy check: `simplify(Δψ − (q − P)/π) = 0`, done during the
  blueprint.)

### 5.5 `isFlat_psiKernel` (`z ∈ 𝔻`)

`U = {w | 1 − conj z * w ≠ 0}` is open and contains `closedBall 0 1` (`‖conj z * w‖ ≤ ‖z‖ < 1`:
`OC.one_sub_conj_mul_ne_zero`). On `U`, `ψ_z(w) = (4π)⁻¹ ‖z‖² (1 − ‖w‖²)² / ‖1 − conj w * z‖²` (`div_pow`), a
quotient of smooth functions (`contDiff_norm_sq ℝ`, `ContDiff.comp`, `‖·‖²` of an affine map) with
nonvanishing denominator: `ContDiffOn ℝ ⊤` (`ContDiffOn.div`). Bound on `𝔻`: `D ≥ 1 − ‖z‖` (5.3), so
`|ψ_z(ζ)| ≤ (4π)⁻¹ (1 − ‖ζ‖²)²/(1 − ‖z‖)² ≤ (π(1 − ‖z‖)²)⁻¹ (1 − ‖ζ‖)²` (`(1 − ‖ζ‖²)² ≤ 4(1 − ‖ζ‖)²`).
Take `C = (π (1 − ‖z‖)²)⁻¹`.

---

## 6. The identity for `Q[u]`

### 6.1 `harmonicProj_add_integral_psiKernel` (every `z ∈ 𝔻`)

1. `Disc.integral_eq_integral_mul_laplacian_of_isFlat hu hμ hΔ (isFlat_psiKernel hz)`:
   `∫_𝔻 ψ_z dμ = ∫_𝔻 u ζ * Δψ_z ζ`.
2. On `𝔻`, `Δψ_z ζ = π⁻¹(q(z, ζ) − P(z, ζ))` (5.4; `1 − conj z ζ ≠ 0` for `ζ ∈ 𝔻`:
   `OC.one_sub_conj_mul_ne_zero_of_mem`). `setIntegral_congr_fun measurableSet_ball`.
3. Integrability on `𝔻`: `q(z, ·) ≤ 4/(1 − ‖z‖)²` (5.3) and `|P(z, ·)| ≤ 2/(1 − ‖z‖)² + 1`
   (`Disc.abs_harmonicBergmanKernel_le_of_norm_le` with `r = ‖z‖`), both measurable (5.1,
   `Disc.measurable_harmonicBergmanKernel.comp`), so `u·q(z,·)`, `u·P(z,·)` are integrable on `𝔻`
   (`Integrable.bdd_mul` / `Integrable.mul_bdd`).
4. `∫ u π⁻¹(q − P) = π⁻¹∫ q u − π⁻¹∫ u P = qOp u z − harmonicProj u z` (`integral_sub`,
   `integral_const_mul`, `mul_comm`; `harmonicProj u z = π⁻¹ ∫_𝔻 u ζ * P(z, ζ)` by definition). Rearrange.

### 6.2 `ae_eq_qOp_add_integral` (the corrected invariant decomposition)

`disc_decomposition hu hμ hΔ` gives, for a.e. `z ∈ 𝔻`: `K(z,·) ∈ L¹(μ|𝔻)` and `u z = ℙu z + 𝕂μ z`;
`ae_restrict_mem measurableSet_ball` gives `z ∈ 𝔻`. `ψ_z ∈ L¹(μ|𝔻)` (first component of
`Disc.integral_eq_integral_mul_laplacian_of_isFlat`). By 5.1, `K(z,·) = L_z + ψ_z` with `L_z` the integrand of the
statement, so `L_z = K(z,·) − ψ_z` is integrable and `𝕂μ z = ∫ L_z dμ + ∫ ψ_z dμ` (`integral_add`). With 6.1:
`u z = ℙu z + ∫ψ_z dμ + ∫ L_z dμ = qOp u z + ∫ L_z dμ`.

---

## 7. The solution `v = 𝕂[ν] + ℙ[u]` and `v⁺ ∈ L^p`

### 7.1 `ae_discSolution_add_harmonicProj_le_qOp`

Let `hfinμ : ∫⁻_𝔻 (1 − |ζ|²)² dμ < ∞` (`(disc_decomposition hu hμ hΔ).1`), `hfinν` the same for `ν`
(`lintegral_mono'` with `Measure.restrict_mono subset_rfl hνμ`), `hν := Disc.measure_lt_top_of_lintegral hfinν`.
For a.e. `z ∈ 𝔻` (intersection of `ae_restrict_mem`, `Disc.ae_integrable_discKernel hfinν`,
`Disc.ae_measure_singleton_eq_zero hν`):
1. `discSolution ν z = ∫_𝔻 K(z,·) dν ≤ ∫_𝔻 ψ_z dν`: `integral_mono_ae` (integrable: `K(z,·)` by choice of
   `z`, `ψ_z` by `Disc.IsFlat.integrable (isFlat_psiKernel hz) hfinν`), the inequality holding `ν|𝔻`-a.e.
   since `{z}` is `ν`-null (5.2 off `z`; `measure_mono_null`, `ae_iff`, `Measure.restrict_apply`).
2. `∫_𝔻 ψ_z dν ≤ ∫_𝔻 ψ_z dμ`: `integral_mono_measure (Measure.restrict_mono subset_rfl hνμ)
   (ae_of_all _ (psiKernel_nonneg z)) (Disc.IsFlat.integrable (isFlat_psiKernel hz) hfinμ)`.
3. Add `harmonicProj u z` and use 6.1.

### 7.2 `ofReal_qOp_le` (`z ∈ 𝔻`; no integrability hypothesis on `u`)

Write `u⁺ = max u 0`, `D⁻² = ‖1 − z conj ζ‖⁻¹ ^ 2`. Case split on
`Integrable (fun ζ ↦ qKernel z ζ * u ζ) (volume.restrict disc)`.
- *Not integrable:* `∫_𝔻 q u = 0` (`integral_undef`), so `qOp u z = 0` and the left side is `0`.
- *Integrable:* `q u⁺ = max (q u) 0` pointwise (`q ≥ 0`, `mul_max_of_nonneg`), so `q u⁺` is integrable
  (`Integrable.pos_part`/`Integrable.sup` with `integrable_zero`), and `q u ≤ q u⁺` (`le_max_left`,
  `mul_le_mul_of_nonneg_left`), hence `qOp u z ≤ π⁻¹ ∫_𝔻 q u⁺` (`integral_mono`, `mul_le_mul_of_nonneg_left`).
  Then `ofReal(π⁻¹ ∫_𝔻 q u⁺) = ∫⁻_𝔻 ofReal(π⁻¹ q u⁺)` (`integral_const_mul`,
  `ofReal_integral_eq_lintegral_ofReal`, nonnegativity) `≤ ∫⁻_𝔻 ofReal(4/π) · (ofReal(D⁻²) · ofReal(u⁺))`
  (`setLIntegral_mono` on `𝔻` with 5.3 `qKernel_le hz hζ`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`)
  `= ofReal(4/π) ∫⁻_𝔻 ofReal(D⁻²) ofReal(u⁺)` (`lintegral_const_mul'`, `ofReal ≠ ∞`).
  Combine with `ENNReal.ofReal_le_ofReal`.

### 7.3 `exists_isWeakLaplacian_posPart_memLp` (`1 < p`)

`v z := discSolution ν z + harmonicProj u z` (with `hfinν`, `hν` as in 7.1).
- `IsWeakLaplacian disc v ν`: `(Disc.isWeakLaplacian_discSolution hfinν).add_zero
  (Disc.isWeakLaplacian_harmonicProj hu)`.
- `AEStronglyMeasurable v (volume.restrict disc)`: `(Disc.stronglyMeasurable_discSolution hν).aestronglyMeasurable`
  plus `(Disc.isWeakLaplacian_harmonicProj hu).1.aestronglyMeasurable` (`LocallyIntegrableOn.aestronglyMeasurable`;
  `disc` open). Then `fun z ↦ max (v z) 0` (`AEStronglyMeasurable.sup`, const).
- Pointwise a.e. on `𝔻`: `ofReal (max (v z) 0) = ofReal (v z) ≤ ofReal (qOp u z) ≤ ofReal(4/π) · T F z`
  (`ofReal (max x 0) = ofReal x`: case split, `max_eq_left`/`max_eq_right`, `ENNReal.ofReal_of_nonpos`;
  7.1, `ofReal_qOp_le u hz`), `F ζ := ofReal (max (u ζ) 0)`,
  `T F z := ∫⁻_𝔻 ofReal(‖1 − z conj ζ‖⁻¹²) F ζ`.
- `lemma4_1 hp` gives `C` with `∫⁻_𝔻 (T F)^p ≤ ofReal C ∫⁻_𝔻 F^p` (`F` a.e.-measurable:
  `hup.1.aemeasurable.ennreal_ofReal`).
- `∫⁻_𝔻 F^p < ∞`: from `hup` via `eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top` (`ofReal p ≠ 0, ≠ ∞`,
  `(ofReal p).toReal = p`) and `‖max (u ζ) 0‖ₑ = ofReal (max (u ζ) 0)` (`Real.eNorm_of_nonneg`).
- Hence `∫⁻_𝔻 ofReal(max v 0)^p ≤ ofReal(4/π)^p ofReal C ∫⁻ F^p < ∞` (`lintegral_mono_ae`,
  `ENNReal.rpow_le_rpow`, `ENNReal.mul_rpow_of_nonneg`, `lintegral_const_mul'`), and the same conversion
  backwards gives `MemLp (fun z ↦ max (v z) 0) (ofReal p) (volume.restrict disc)`.

---

## 7a. From `Δv = 2π Σ δ_{b_i}` to `v = log |g|` a.e. (OC `LogModulus`)

`diracSum b = Measure.sum (fun i ↦ ofReal (2π) • dirac (b i))`, `zeroCount b ζ = {i | b i = ζ}.ncard`.
Throughout, `hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite`. A compact `K ⊆ 𝔻` lies in `closedBall 0 r` for some
`r < 1` (`IsCompact.exists_bound_of_continuousOn` for `‖·‖`, or `IsCompact.exists_isMaxOn`; then
`r := max (sup ‖·‖) 0 < 1`), so `I_K := {i | b i ∈ K}` is finite.
(This section duplicates what M15 may prove as "the converse of `Δ log|f| = 2πΣδ`". If M15 provides the
same statement for `diracSum`, the implementer may replace 7a.8 by it; see Requests.)

### 7a.1 `diracSum_subtype_le`

`Measure.le_iff`: for measurable `E`, `diracSum (a ∘ val) E = Σ'_{i : s} c·dirac (a i) E`
(`Measure.sum_apply`) `≤ Σ'_i c·dirac (a i) E` (`ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective`)
`= diracSum a E`.

### 7a.2 `diracSum_lt_top`

`diracSum b K ≤ diracSum b (closedBall 0 r) = Σ'_i c·(closedBall 0 r).indicator 1 (b i)`
(`measure_mono`, `Measure.sum_apply`, `Measure.smul_apply`, `Measure.dirac_apply'` with `measurableSet_closedBall`)
`= c · #{i | ‖b i‖ ≤ r}` (the summand vanishes off the finite set: `tsum_eq_sum`, `Finset.sum_const`)
`< ∞` (`ENNReal.mul_lt_top`, `ENNReal.natCast_lt_top`).

### 7a.3 `integral_diracSum_eq_sum`

`Φ` is `diracSum b`-integrable (`hΦ.integrable (diracSum_lt_top hbfin)`, M02 `IsTestFunction.integrable`).
`integral_sum_measure`: `∫Φ d(diracSum b) = Σ'_i ∫Φ d(c • dirac (b i)) = Σ'_i c.toReal · Φ(b i)`
(`integral_smul_measure`, `integral_dirac`, `ENNReal.toReal_ofReal` (`2π ≥ 0`)). The summand vanishes unless
`b i ∈ support Φ ⊆ tsupport Φ`, hence unless `i ∈ F` (`hF`): `tsum_eq_sum`, `Finset.mul_sum`.

### 7a.4 `integral_diracSum_eq_finsum`

`K = tsupport Φ` is compact and `⊆ 𝔻`; `F := (finite I_K).toFinset`. By 7a.3,
`∫Φ d(diracSum b) = 2π Σ_{i∈F} Φ(b i) = 2π Σ_{ζ ∈ F.image b} #{i ∈ F | b i = ζ} · Φ ζ`
(`Finset.sum_comp`/`Finset.sum_fiberwise_of_maps_to`). For `ζ ∈ F.image b ⊆ K`, `{i | b i = ζ} ⊆ I_K`, so
`#{i ∈ F | b i = ζ} = zeroCount b ζ` (`Set.ncard_coe_finset`, `Set.ncard_eq_toFinset_card`). Finally
`Function.support (fun ζ ↦ zeroCount b ζ · Φ ζ) ⊆ F.image b` (if `Φ ζ ≠ 0` then `ζ ∈ K`; if `zeroCount b ζ ≠ 0`
then `{i | b i = ζ}` is nonempty, `Set.nonempty_of_ncard_ne_zero`), so the `finsum` is the finite sum
(`finsum_eq_sum_of_support_subset`).

### 7a.5 `exists_harmonicOnNhd_ae_eq` (`r < 1`)

Let `L z = Σ_{i∈F} log ‖z − b i‖` and `f = v − L`.
- `LocallyIntegrableOn f (ball 0 r)`: `hv.1.mono_set (ball_subset_ball (le_of_lt hr))` (`ball 0 r ⊆ disc`) minus
  `(locallyIntegrable_finsetSum …).locallyIntegrableOn`, each `log ‖· − b i‖` locally integrable
  (`OC.logKernel (b i)`.1).
- For `χ` smooth with compact support, `tsupport χ ⊆ ball 0 r`: `χ` is a test function on `𝔻`, so
  `∫ v Δχ = ∫χ d(diracSum b) = 2π Σ_{i∈F} χ(b i)` (`hv.2`, 7a.3 with `F`: if `b i ∈ tsupport χ ⊆ ball 0 r`
  then `‖b i‖ < r`, so `i ∈ F` by `hF`), and `∫ log‖· − b i‖ Δχ = 2π χ(b i)` (`OC.logKernel (b i)`.2).
  Integrability of each product exactly as in `OC.IsWeakLogModulus.ballwise`
  (`LocallyIntegrable.integrable_smul_right_of_hasCompactSupport`; `OC.laplacian_testFunction`). Hence
  `∫ f Δχ = 0` (`integral_sub`, `integral_finsetSum`, `Finset.mul_sum`).
- `OC.weylLaplacian (ball 0 r) isOpen_ball f hfloc hfΔ` gives `h` harmonic on `ball 0 r` with `f = h` a.e.;
  rearrange (`filter_upwards`, `linarith`).

### 7a.6 `eqOn_harmonic_add_sum_log`

`U := ball 0 r \ ↑((F ∪ G).image b)` is open (finite set closed: `Finset.finite_toSet`, `Set.Finite.isClosed`,
`IsOpen.sdiff`) and `ball 0 r \ range b ⊆ U`. On `U` both functions are continuous: `h₁, h₂` are harmonic, hence
continuous (`InnerProductSpace.HarmonicOnNhd` gives `ContDiffAt ℝ 2` at each point, `.continuousAt`), and
`log ‖z − b i‖` is continuous at `z ≠ b i` (`ContinuousAt.log`, `norm_ne_zero_iff`, `sub_ne_zero`) for
`i ∈ F ∪ G`. Both are a.e. equal to `v` on `U` (`ae_restrict_of_ae_restrict_of_subset sdiff_subset`), so a.e.
equal to each other on `U`; `Measure.eqOn_open_of_ae_eq` (`volume` is an open-positive measure) gives equality
on `U`.

### 7a.7 `exists_continuousOn_ae_eq` (gluing)

Radii `r_m := 1 − (2:ℝ)⁻¹ ^ (m + 1) ∈ [1/2, 1)`, increasing to `1`; `F_m := (hbfin r_m _).toFinset`
(`i ∈ F_m ↔ ‖b i‖ ≤ r_m`); `L_m z := Σ_{i∈F_m} log ‖z − b i‖`; `h_m` from 7a.5 (`choose`).
For `z ∈ 𝔻` let `m(z) := Nat.find (∃ m, ‖z‖ < r_m)` (exists: `exists_pow_lt_of_lt_one`). Define
`w z := if z ∈ disc then h_{m(z)} z + L_{m(z)} z else v z`.
1. *Consistency.* For `z ∈ 𝔻 \ range b` and every `m` with `‖z‖ < r_m`: `w z = h_m z + L_m z`.
   Indeed `m(z) ≤ m` (`Nat.find_min'`) and `z ∈ ball 0 r_{m(z)} \ range b`; apply 7a.6 on `ball 0 r_{m(z)}` to
   `(h_{m(z)}, F_{m(z)})` and `(h_m, F_m)` (the latter restricted from `ball 0 r_m ⊇ ball 0 r_{m(z)}`:
   `HarmonicOnNhd.mono`, `ae_restrict_of_ae_restrict_of_subset`).
2. *Continuity.* Fix `z ∈ 𝔻 \ range b`, `m = m(z)`, `V := ball 0 r_m \ ↑(F_m.image b)` (open, contains `z`).
   Every `y ∈ V` is in `𝔻 \ range b` (if `y = b i` then `‖b i‖ < r_m`, `i ∈ F_m`, `y ∈ F_m.image b`), so
   `w = h_m + L_m` on `V` (step 1), and `h_m + L_m` is continuous on `V` (as in 7a.6). Hence `w` is
   continuous at `z` (`ContinuousOn.continuousAt` + `Filter.EventuallyEq.continuousAt`), so
   `ContinuousOn w (disc \ range b)` (`ContinuousAt.continuousWithinAt`).
3. *A.e. equality.* `range b ∩ disc ⊆ ⋃_m ↑(F_m.image b)` is countable, hence `volume`-null
   (`Set.Countable.measure_zero`). For each `m`, on `ball 0 r_m`: off `range b`, `w = h_m + L_m` (step 1), and
   `h_m + L_m = v` a.e. (7a.5); so `w = v` a.e. on `ball 0 r_m`. `disc = ⋃_m ball 0 r_m`
   (`Set.ext`, `Set.mem_iUnion`, `exists_pow_lt_of_lt_one`), and `ae_restrict_iUnion_iff` (countable).
(~90 lines; the definition of `m(z)` and step 1 may be split off.)

### 7a.8 `exists_isZeroSeqOf_log_norm_ae_eq`

Let `w` from 7a.7, `n := zeroCount b`. Note `Function.support n ∩ disc = range b ∩ disc`: for `ζ ∈ 𝔻`,
`{i | b i = ζ} ⊆ {i | ‖b i‖ ≤ ‖ζ‖}` is finite, so `ncard ≠ 0 ↔ nonempty` (`Set.ncard_pos`).
1. `OC.IsWeakLogModulus disc n w`:
   - `finite_support`: for compact `K ⊆ 𝔻`, `K ∩ support n ⊆ b '' I_K`, finite (`Set.Finite.image`).
   - `locallyIntegrableOn`: `(hv.congr_ae hw).1` (M02 `IsWeakLaplacian.congr_ae`, `hw.symm`).
   - `continuousOn`: `disc \ support n = disc \ range b` (above), 7a.7.
   - `laplacian_eq`: `χ` smooth, compact support in `𝔻` is `IsTestFunction disc χ`;
     `∫ w Δχ = ∫χ d(diracSum b)` (`(hv.congr_ae hw).2`) `= 2π Σᶠ ζ, n ζ · χ ζ` (7a.4).
2. `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus (c := 0)` (with `hΩ z hz := ⟨(1 + ‖z‖)/2, …⟩`) gives `g`
   analytic on `𝔻`, `‖g z‖ = exp (w z)` for `z ∈ 𝔻` with `n z = 0`, `analyticOrderAt g z = n z` on `𝔻`.
3. `IsZeroSeqOf g b`: `DifferentiableOn` (`AnalyticOnNhd.differentiableOn`); a nonzero value: the set
   `closedBall 0 (1/2) ∩ support n` is finite (step 1) while `closedBall 0 (1/2)` is infinite
   (`infinite_of_mem_nhds 0 (closedBall_mem_nhds 0 one_half_pos)`), so some `z` with `‖z‖ ≤ 1/2`, `n z = 0`
   has `‖g z‖ = exp (w z) > 0`; `hb`; orders: `(n z : ℕ∞) = {i | b i = z}.encard`
   (`Set.Finite.cast_ncard_eq`, finiteness for `z ∈ 𝔻`).
4. `log ‖g z‖ = w z` for `z ∈ 𝔻 \ range b` (`Real.log_exp`); `range b ∩ disc` is null (7a.7 step 3), and
   `w = v` a.e.: `filter_upwards`.

---

## 8. From `v` to `g ∈ ℬ_p`; Theorem 5.3

### 8.1 `memB_one_of_memB` (`1 ≤ p`)

`MemB` is `DifferentiableOn ∧ (∃ z ∈ 𝔻, f z ≠ 0) ∧ MemLp (log⁺‖f‖) (ofReal p)`;
`MemLp.mono_exponent` (finite measure `volume.restrict disc`: `isFiniteMeasure_restrict`, `measure_ball_lt_top`)
with `1 = ofReal 1 ≤ ofReal p` (`ENNReal.ofReal_one`, `ENNReal.ofReal_le_ofReal`).

### 8.2 `memLp_max_log_norm_of_memB`

`Real.posLog x = max 0 (log x)` (`Real.posLog_def`), `max_comm`; `funext` and `hf.2.2`.

### 8.3 `memB_of_ae_log_norm_eq`

`⟨hg, hg0, _⟩`: `Real.posLog ‖g z‖ = max 0 (log ‖g z‖) = max (v z) 0` a.e. (`hv`, `filter_upwards`),
so `hvp.ae_eq` (`MemLp.ae_eq : f =ᵐ g → MemLp f p μ → MemLp g p μ`).

### 8.4 `BrOC.theorem5_3`

`rintro ⟨f, hfB, hf⟩`. `ha := hf.2.2.1`, `hfin := hf.finite_norm_le` (M15). The subsequence `b := a ∘ val`
has `hb i = ha i`, `hbfin r hr = (hfin r hr).preimage Subtype.val_injective.injOn`.
`hfA1 : MemA 1 f := MemW.memA_one (MemB.memW le_rfl (memB_one_of_memB hp hfB))` (M15).
Case `p = 1` (`hp.eq_or_lt`): `obtain ⟨g, hgA, hg⟩ := zeroSeq_A_subtype le_rfl a s ⟨f, hfA1, hf⟩`;
`⟨g, hgA.memB, hg⟩` (M15 `MemA.memB`).
Case `1 < p`:
1. `u := fun z ↦ Real.log ‖f z‖`; `hu : IntegrableOn u disc` from `hfA1.2.2` (`ENNReal.ofReal_one`, `memLp_one_iff_integrable`).
2. `μ := diracSum a`, `hμ := diracSum_lt_top hfin`, `hΔ : IsWeakLaplacian disc u (diracSum a)` (M15,
   "`Δ log|f| = 2πΣδ_{a_i}`", Request 6).
3. `hup := memLp_max_log_norm_of_memB hfB` (8.2).
4. `ν := diracSum b`; `hνμ := diracSum_subtype_le a s` (7a.1).
5. `obtain ⟨v, hvΔ, hvp⟩ := exists_isWeakLaplacian_posPart_memLp hp hu hμ hΔ hup hνμ` (7.3).
6. `obtain ⟨g, hg, hgv⟩ := exists_isZeroSeqOf_log_norm_ae_eq hb hbfin hvΔ` (7a.8).
7. `⟨g, memB_of_ae_log_norm_eq hg.1 hg.2.1 hgv hvp, hg⟩` (8.3).

---

## 9. Lean statements (verbatim)

### 9.1 `BrunaOrtegaCerda/Zeros/Stability.lean`

```lean
namespace BrOC

namespace Stab

/-- The weight of condition (6) on index pairs `(k, j)`: `2^{−2k}` if `1 ≤ j ≤ 2^k`, else `0`. -/
def dyadicWeight (x : ℕ × ℕ) : ℝ≥0∞ :=
  if 1 ≤ x.2 ∧ x.2 ≤ 2 ^ x.1 then (2 : ℝ≥0∞)⁻¹ ^ (2 * x.1) else 0

/-- (6) as one sum over `ℕ × ℕ`. -/
theorem dyadicCondition_iff_tsum {ι : Type*} {p : ℝ} {a : ι → ℂ} :
    DyadicCondition p a ↔ ∑' x : ℕ × ℕ, dyadicWeight x * dyadicCount a x.1 x.2 ^ p < ∞

/-- Each `n_{kj}` is finite when the sequence has no accumulation point in `𝔻`. -/
theorem dyadicCount_lt_top {ι : Type*} {a : ι → ℂ} (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite)
    (k j : ℕ) : dyadicCount a k j < ∞

theorem dyadicCount_subtype_le {ι : Type*} (a : ι → ℂ) (s : Set ι) (k j : ℕ) :
    dyadicCount (fun i : s ↦ a i) k j ≤ dyadicCount a k j

theorem annulusCount_subtype_le {ι : Type*} (a : ι → ℂ) (s : Set ι) (k : ℕ) :
    annulusCount (fun i : s ↦ a i) k ≤ annulusCount a k

/-- (6) passes to subsequences. -/
theorem DyadicCondition.subtype {ι : Type*} {p : ℝ} (hp : 0 ≤ p) {a : ι → ℂ}
    (h : DyadicCondition p a) (s : Set ι) : DyadicCondition p (fun i : s ↦ a i)

/-- (7) passes to subsequences. -/
theorem RadialCondition.subtype {ι : Type*} {p : ℝ} (hp : 0 ≤ p) {a : ι → ℂ}
    (h : RadialCondition p a) (s : Set ι) : RadialCondition p (fun i : s ↦ a i)

end Stab

/-- **Subsequences of zero sequences of `𝒜_p`** (p. 589, "it is also clear that a subsequence of a
zero sequence of `𝒜_p(𝔻)` is also a zero sequence of `𝒜_p(𝔻)`"). -/
theorem zeroSeq_A_subtype {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (s : Set ι) :
    (∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a) →
      ∃ g : ℂ → ℂ, MemA p g ∧ IsZeroSeqOf g (fun i : s ↦ a i)

namespace Stab

/-- The argument in `(0, 2π]` lies in `(0, 2π]`. -/
theorem arg02pi_mem_Ioc (z : ℂ) : arg02pi z ∈ Ioc 0 (2 * Real.pi)

/-- `e^{i arg₀₂π z} = z/|z|` for `z ≠ 0`. -/
theorem exp_arg02pi_mul_I {z : ℂ} (hz : z ≠ 0) : exp (arg02pi z * I) = z / (‖z‖ : ℂ)

/-- Radial position of a point of `T_{kj}`: `2^{−k−1} ≤ 1 − |z| < 2^{−k}`. -/
theorem one_sub_norm_mem_of_mem_dyadicRegion {k j : ℕ} {z : ℂ} (hz : z ∈ dyadicRegion k j) :
    (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - ‖z‖ ∧ 1 - ‖z‖ < (2 : ℝ)⁻¹ ^ k

/-- A nonempty `T_{kj}` has `1 ≤ j ≤ 2^k`. -/
theorem index_mem_of_mem_dyadicRegion {k j : ℕ} {z : ℂ} (hz : z ∈ dyadicRegion k j) :
    1 ≤ j ∧ j ≤ 2 ^ k

theorem mem_disc_of_mem_dyadicRegion {k j : ℕ} {z : ℂ} (hz : z ∈ dyadicRegion k j) :
    z ∈ disc ∧ z ≠ 0

/-- The dyadic regions cover `𝔻 \ {0}`. -/
theorem exists_mem_dyadicRegion {z : ℂ} (hz : z ∈ disc) (hz0 : z ≠ 0) :
    ∃ k j : ℕ, z ∈ dyadicRegion k j

/-- **Radial comparability** on pseudo-hyperbolic discs: `ρ(z, w) < δ < 1` implies
`(1 − δ)/4 · (1 − |z|) ≤ 1 − |w|` (from `OC.one_sub_normSq_comparable`). -/
theorem one_sub_norm_le_of_pseudoHyp_lt {z w : ℂ} (hz : z ∈ disc) (hw : w ∈ disc) {δ : ℝ}
    (hδ : δ < 1) (h : OC.pseudoHyp z w < δ) : (1 - δ) / 4 * (1 - ‖z‖) ≤ 1 - ‖w‖

/-- **Euclidean size** of pseudo-hyperbolic discs: `ρ(z, w) < δ < 1` implies
`|w − z| < 2/(1 − δ) · (1 − |z|)` (from `OC.pseudoBall_subset_ball`). -/
theorem norm_sub_lt_of_pseudoHyp_lt {z w : ℂ} (hz : z ∈ disc) (hw : w ∈ disc) {δ : ℝ}
    (hδ : δ < 1) (h : OC.pseudoHyp z w < δ) : ‖w - z‖ < 2 / (1 - δ) * (1 - ‖z‖)

/-- Unit vectors: `|w/|w| − z/|z|| ≤ 2|w − z|/|z|`. -/
theorem norm_div_norm_sub_div_norm_le {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ‖w / (‖w‖ : ℂ) - z / (‖z‖ : ℂ)‖ ≤ 2 * ‖w - z‖ / ‖z‖

/-- **Chord and arc**: some representative of `B − A` modulo `2π` has absolute value at most
`(π/2) |e^{iB} − e^{iA}|`. -/
theorem exists_int_abs_sub_le (A B : ℝ) :
    ∃ m : ℤ, |B - A - 2 * Real.pi * m| ≤ Real.pi / 2 * ‖exp (B * I) - exp (A * I)‖

/-- **Angles of nearby points**: for `z, w ≠ 0` some representative of
`arg₀₂π w − arg₀₂π z` modulo `2π` is at most `π |w − z|/|z|` (2.2, 2.7, 2.8). -/
theorem exists_int_abs_arg02pi_sub_le {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ∃ m : ℤ, |arg02pi w - arg02pi z - 2 * Real.pi * m| ≤ Real.pi * ‖w - z‖ / ‖z‖

/-- **Counting arcs**: at most `2η/h + 2` of the intervals `((j − 1)h, jh]` meet
`[c − η, c + η]`. -/
theorem card_le_of_forall_exists_mem_Ioc {t : Finset ℕ} {h c η : ℝ} (hh : 0 < h) (hη : 0 ≤ η)
    (ht : ∀ j ∈ t, ∃ β ∈ Ioc (((j : ℝ) - 1) * h) (j * h), |β - c| ≤ η) :
    (t.card : ℝ) ≤ 2 * η / h + 2

/-- Two index pairs are `δ`-near if their dyadic regions contain points at pseudo-hyperbolic
distance `< δ`. -/
def IsNear (δ : ℝ) (x y : ℕ × ℕ) : Prop :=
  ∃ z ∈ dyadicRegion x.1 x.2, ∃ w ∈ dyadicRegion y.1 y.2, OC.pseudoHyp z w < δ

theorem IsNear.symm {δ : ℝ} {x y : ℕ × ℕ} (h : IsNear δ x y) : IsNear δ y x

theorem IsNear.mono {δ δ' : ℝ} (hδ : δ ≤ δ') {x y : ℕ × ℕ} (h : IsNear δ x y) :
    IsNear δ' x y

/-- A `δ`-near pair is a pair of nonempty regions: `1 ≤ y.2 ≤ 2^{y.1}`. -/
theorem IsNear.index_mem {δ : ℝ} {x y : ℕ × ℕ} (h : IsNear δ x y) : 1 ≤ y.2 ∧ y.2 ≤ 2 ^ y.1

open Classical in
/-- The index pairs `δ`-near `x`, within the box `k' ≤ k + K`, `j' ≤ 2^{k+K}`. -/
def nearSet (δ : ℝ) (K : ℕ) (x : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (x.1 + K + 1)) ×ˢ (Finset.range (2 ^ (x.1 + K) + 1))).filter (IsNear δ x)

/-- **Radial index gap**: near regions have generations `k' < k + K(δ)`. -/
theorem exists_index_gap {δ : ℝ} (hδ : δ < 1) :
    ∃ K : ℕ, ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K

/-- With the gap `K`, every pair near `x` lies in `nearSet δ K x`. -/
theorem mem_nearSet_of_isNear {δ : ℝ} {K : ℕ} (hK : ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K)
    {x y : ℕ × ℕ} (h : IsNear δ x y) : y ∈ nearSet δ K x

open Classical in
/-- **Angular count, fine generations** (`2^k > 16/(1 − δ)`): at most
`3 (2^K (1 + 4/(1 − δ)) + 2)` indices `j'` give a region `T_{k'j'}` near `T_{kj}`. -/
theorem card_filter_isNear_le_of_lt {δ : ℝ} (hδ : δ < 1) {K : ℕ}
    (hK : ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K) {k : ℕ} (hk : 16 / (1 - δ) < 2 ^ k)
    (j k' : ℕ) (t : Finset ℕ) :
    ((t.filter fun j' ↦ IsNear δ (k, j) (k', j')).card : ℝ) ≤
      3 * (2 ^ K * (1 + 4 / (1 - δ)) + 2)

open Classical in
/-- **Angular count**: for fixed `(k, j)` and `k'`, at most `A(δ)` indices `j'` give a region
`T_{k'j'}` near `T_{kj}`. -/
theorem exists_card_filter_isNear_le {δ : ℝ} (hδ : δ < 1) {K : ℕ}
    (hK : ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K) :
    ∃ A : ℕ, ∀ (k j k' : ℕ) (t : Finset ℕ),
      (t.filter fun j' ↦ IsNear δ (k, j) (k', j')).card ≤ A

/-- **A `δ`-neighbourhood of a dyadic region meets boundedly many dyadic regions.** -/
theorem exists_card_nearSet_le {δ : ℝ} (hδ : δ < 1) {K : ℕ}
    (hK : ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K) :
    ∃ M : ℕ, ∀ x : ℕ × ℕ, (nearSet δ K x).card ≤ M

/-- **Abstract transfer lemma.** Let `f x ≤ Σ_{y ∈ N x} g y` where `w₁ x ≠ 0`, with `#N x ≤ M`,
`N` symmetric on the support of `w₁`, and `w₁ x ≤ C w₂ y` for `y ∈ N x`. Then
`Σ w₁ f^p ≤ M^{p−1} M C Σ w₂ g^p` (`p ≥ 1`). -/
theorem tsum_mul_rpow_le_of_le_sum {α : Type*} {p : ℝ} (hp : 1 ≤ p) {w₁ w₂ f g : α → ℝ≥0∞}
    {N : α → Finset α} {M : ℕ} {C : ℝ≥0∞} (hcard : ∀ x, (N x).card ≤ M)
    (hsymm : ∀ x y, w₁ x ≠ 0 → y ∈ N x → x ∈ N y)
    (hw : ∀ x y, w₁ x ≠ 0 → y ∈ N x → w₁ x ≤ C * w₂ y)
    (hfg : ∀ x, w₁ x ≠ 0 → f x ≤ ∑ y ∈ N x, g y) :
    ∑' x, w₁ x * f x ^ p ≤ (M : ℝ≥0∞) ^ (p - 1) * M * C * ∑' y, w₂ y * g y ^ p

/-- For generations `k ≥ k₀` (with `δ ≤ 1 − 2^{−k₀}`) each point `b_i ∈ T_{kj}` has its partner
`a_i` in a region near `T_{kj}`: `n_{kj}(b) ≤ Σ_{y ∈ nearSet} n_y(a)`. -/
theorem dyadicCount_le_sum_nearSet {ι : Type*} {δ : ℝ} {K : ℕ}
    (hK : ∀ x y : ℕ × ℕ, IsNear δ x y → y.1 < x.1 + K) {a b : ι → ℂ} (ha : ∀ i, a i ∈ disc)
    (hab : ∀ i, OC.pseudoHyp (b i) (a i) < δ) {k₀ : ℕ} (hk₀ : δ ≤ 1 - (2 : ℝ)⁻¹ ^ k₀)
    {x : ℕ × ℕ} (hx : k₀ ≤ x.1) :
    dyadicCount b x.1 x.2 ≤ ∑ y ∈ nearSet δ K x, dyadicCount a y.1 y.2

/-- The generations `k < k₀` contribute finitely to (6). -/
theorem tsum_dyadicWeight_low_lt_top {ι : Type*} {p : ℝ} (hp : 0 ≤ p) {b : ι → ℂ}
    (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite) (k₀ : ℕ) :
    ∑' x : ℕ × ℕ, (if x.1 < k₀ then dyadicWeight x else 0) * dyadicCount b x.1 x.2 ^ p < ∞

/-- Pseudo-hyperbolically close sequences: no accumulation point in `𝔻` passes from `a` to `b`. -/
theorem finite_norm_le_of_pseudoHyp_lt {ι : Type*} {δ : ℝ} (hδ : δ < 1) {a b : ι → ℂ}
    (ha : ∀ i, a i ∈ disc) (hb : ∀ i, b i ∈ disc) (hab : ∀ i, OC.pseudoHyp (a i) (b i) < δ)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite

/-- **(6) is hyperbolically stable.** -/
theorem DyadicCondition.of_pseudoHyp_lt {ι : Type*} {p : ℝ} (hp : 1 ≤ p) {δ : ℝ} (hδ : δ < 1)
    {a b : ι → ℂ} (ha : ∀ i, a i ∈ disc) (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite)
    (hab : ∀ i, OC.pseudoHyp (a i) (b i) < δ) (h : DyadicCondition p a) :
    DyadicCondition p b

end Stab

/-- **Hyperbolic stability of the zero sequences of `𝒜_p`** (p. 589): if `(a_n)` is a zero
sequence of `𝒜_p(𝔻)`, `b_n ∈ 𝔻` and `|(a_n − b_n)/(1 − ā_n b_n)| < δ < 1` for all `n`, then
`(b_n)` is a zero sequence of `𝒜_p(𝔻)`. (`b_n ∈ 𝔻` is needed: with `b_n = 1/ā_n` the Lean
quotient is `0`.) -/
theorem zeroSeq_A_hyperbolic {ι : Type*} {p : ℝ} (hp : 1 ≤ p) {δ : ℝ} (hδ : δ < 1)
    (a b : ι → ℂ) (hb : ∀ i, b i ∈ disc) (hab : ∀ i, ‖(a i - b i) / (1 - conj (a i) * b i)‖ < δ) :
    (∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a) → ∃ g : ℂ → ℂ, MemA p g ∧ IsZeroSeqOf g b

end BrOC
```

### 9.2 `BrunaOrtegaCerda/Zeros/Theorem53.lean`

```lean
namespace BrOC

namespace Stab

/-- The kernel of `Q`: `((1 − |z|²)/|1 − ζ̄z|²)²`. -/
def qKernel (z ζ : ℂ) : ℝ :=
  ((1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2) ^ 2

/-- The operator `Q[u](z) = π⁻¹ ∫_𝔻 ((1 − |z|²)/|1 − ζ̄z|²)² u(ζ) dA(ζ)` of p. 589. -/
def qOp (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  Real.pi⁻¹ * ∫ ζ in disc, qKernel z ζ * u ζ

/-- The last term of `K(z, ζ)` (with the normalisation `1/4π` of `discKernel`):
`(4π)⁻¹ |z|² ((1 − |ζ|²)/|1 − ζ̄z|)²`. -/
def psiKernel (z ζ : ℂ) : ℝ :=
  (4 * Real.pi)⁻¹ * (‖z‖ ^ 2 * ((1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖) ^ 2)

theorem psiKernel_nonneg (z ζ : ℂ) : 0 ≤ psiKernel z ζ

theorem qKernel_nonneg (z ζ : ℂ) : 0 ≤ qKernel z ζ

theorem measurable_qKernel : Measurable (Function.uncurry qKernel)

/-- `K(z, ζ) = (4π)⁻¹ {log ρ² + (1 − ρ²)} + psiKernel z ζ` (the definition of `discKernel`). -/
theorem discKernel_eq_add_psiKernel (z ζ : ℂ) :
    discKernel z ζ = (4 * Real.pi)⁻¹ *
      (Real.log (‖ζ - z‖ ^ 2 / ‖1 - conj ζ * z‖ ^ 2) +
        (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2) + psiKernel z ζ

/-- **`K(z, ζ) ≤ psiKernel z ζ` for `ζ ≠ z`** ("because `log s + 1 − s ≤ 0` for `s ≤ 1`",
p. 587, used on p. 589).  At `ζ = z` it fails in Lean (`log 0 = 0`). -/
theorem discKernel_le_psiKernel {z ζ : ℂ} (hne : ζ ≠ z) : discKernel z ζ ≤ psiKernel z ζ

/-- `Q`-kernel `≤ 4 |1 − z ζ̄|⁻²` on `𝔻 × 𝔻` (since `|1 − ζ̄z| ≥ 1 − |z|`): `Q` is dominated by the
operator of Lemma 4.1. -/
theorem qKernel_le {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    qKernel z ζ ≤ 4 * ‖1 - z * conj ζ‖⁻¹ ^ 2

/-- For `z ∈ 𝔻` the `Q`-kernel is bounded in `ζ ∈ 𝔻`. -/
theorem qKernel_le_of_mem {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    qKernel z ζ ≤ 4 / (1 - ‖z‖) ^ 2

/-- Off the pole, `4π psiKernel z = (1 − |ζ|²) Re((1 + z̄ζ)/(1 − z̄ζ)) − (1 − |φ_z(ζ)|²)`. -/
theorem psiKernel_eq {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    psiKernel z ζ = (4 * Real.pi)⁻¹ *
      ((1 - ‖ζ‖ ^ 2) * ((1 + conj z * ζ) / (1 - conj z * ζ)).re - (1 - ‖OC.mobius z ζ‖ ^ 2))

/-- `Δ_ζ |φ_z(ζ)|² = 4 |φ_z′(ζ)|² = 4 ((1 − |z|²)/|1 − z̄ζ|²)²`. -/
theorem laplacian_normSq_mobius {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    Δ (fun w ↦ ‖OC.mobius z w‖ ^ 2) ζ = 4 * qKernel z ζ

/-- **`Δ_ζ psiKernel z ζ = π⁻¹ (Q-kernel(z, ζ) − P(z, ζ))`** (checked with sympy). -/
theorem laplacian_psiKernel {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    Δ (psiKernel z) ζ = Real.pi⁻¹ * (qKernel z ζ - harmonicBergmanKernel z ζ)

/-- `psiKernel z` is flat for `z ∈ 𝔻`. -/
theorem isFlat_psiKernel {z : ℂ} (hz : z ∈ disc) : Disc.IsFlat (psiKernel z)

/-- **`Q[u](z) = ℙ[u](z) + (4π)⁻¹ ∫_𝔻 |z|² ((1 − |ζ|²)/|1 − ζ̄z|)² dμ(ζ)` for every `z ∈ 𝔻`**
(p. 589; the constant `(4π)⁻¹` is missing in print). -/
theorem harmonicProj_add_integral_psiKernel {u : ℂ → ℝ} {μ : Measure ℂ}
    (hu : IntegrableOn u disc) (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hΔ : IsWeakLaplacian disc u μ) {z : ℂ} (hz : z ∈ disc) :
    harmonicProj u z + ∫ ζ in disc, psiKernel z ζ ∂μ = qOp u z

/-- **The invariant decomposition** (p. 589, with the constant `1/4π` instead of the printed
`1/2π`): for a.e. `z ∈ 𝔻`,
`u(z) = Q[u](z) + (4π)⁻¹ ∫_𝔻 {log |(ζ − z)/(1 − ζ̄z)|² + (1 − |ζ|²)(1 − |z|²)/|1 − ζ̄z|²} dμ`. -/
theorem ae_eq_qOp_add_integral {u : ℂ → ℝ} {μ : Measure ℂ} (hu : IntegrableOn u disc)
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) (hΔ : IsWeakLaplacian disc u μ) :
    ∀ᵐ z ∂(volume.restrict disc), u z = qOp u z + ∫ ζ in disc, (4 * Real.pi)⁻¹ *
      (Real.log (‖ζ - z‖ ^ 2 / ‖1 - conj ζ * z‖ ^ 2) +
        (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2) ∂μ

/-- **`v = 𝕂[ν] + ℙ[u] ≤ Q[u]` a.e.** when `ν ≤ μ = Δu`. -/
theorem ae_discSolution_add_harmonicProj_le_qOp {u : ℂ → ℝ} {μ ν : Measure ℂ}
    (hu : IntegrableOn u disc) (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞)
    (hΔ : IsWeakLaplacian disc u μ) (hνμ : ν ≤ μ) :
    ∀ᵐ z ∂(volume.restrict disc), discSolution ν z + harmonicProj u z ≤ qOp u z

/-- **`Q[u] ≤ (4/π) T(u⁺)`** with `T F(z) = ∫_𝔻 |1 − z ζ̄|⁻² F(ζ) dA(ζ)` (Lemma 4.1). -/
theorem ofReal_qOp_le (u : ℂ → ℝ) {z : ℂ} (hz : z ∈ disc) :
    ENNReal.ofReal (qOp u z) ≤ ENNReal.ofReal (4 / Real.pi) *
      ∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * ENNReal.ofReal (max (u ζ) 0)

/-- **Core of Theorem 5.3, `1 < p < ∞`** (p. 589): if `u ∈ L¹(𝔻)`, `Δu = μ ≥ 0`, `u⁺ ∈ L^p(𝔻)` and
`0 ≤ ν ≤ μ`, then there is `v` with `Δv = ν` and `v⁺ ∈ L^p(𝔻)`. -/
theorem exists_isWeakLaplacian_posPart_memLp {p : ℝ} (hp : 1 < p) {u : ℂ → ℝ}
    {μ ν : Measure ℂ} (hu : IntegrableOn u disc)
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) (hΔ : IsWeakLaplacian disc u μ)
    (hup : MemLp (fun z ↦ max (u z) 0) (ENNReal.ofReal p) (volume.restrict disc)) (hνμ : ν ≤ μ) :
    ∃ v : ℂ → ℝ, IsWeakLaplacian disc v ν ∧
      MemLp (fun z ↦ max (v z) 0) (ENNReal.ofReal p) (volume.restrict disc)

/-- The measure `2π Σ_i δ_{b_i}`. -/
def diracSum {ι : Type*} (b : ι → ℂ) : Measure ℂ :=
  Measure.sum fun i ↦ ENNReal.ofReal (2 * Real.pi) • Measure.dirac (b i)

/-- The multiplicity `#{i | b_i = ζ}` (`0` if infinite). -/
def zeroCount {ι : Type*} (b : ι → ℂ) (ζ : ℂ) : ℕ :=
  {i | b i = ζ}.ncard

/-- Passing to a subsequence decreases `2π Σ δ`. -/
theorem diracSum_subtype_le {ι : Type*} (a : ι → ℂ) (s : Set ι) :
    diracSum (fun i : s ↦ a i) ≤ diracSum a

/-- `2π Σ δ_{b_i}` is finite on compact subsets of `𝔻` when `b` has no accumulation point in `𝔻`. -/
theorem diracSum_lt_top {ι : Type*} {b : ι → ℂ} (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → diracSum b K < ∞

/-- `∫ Φ d(2π Σ δ_{b_i}) = 2π Σ_{i ∈ F} Φ(b_i)` for any finite `F` containing the indices with
`b_i ∈ supp Φ`. -/
theorem integral_diracSum_eq_sum {ι : Type*} {b : ι → ℂ}
    (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite) {Φ : ℂ → ℝ} (hΦ : IsTestFunction disc Φ)
    {F : Finset ι} (hF : ∀ i, b i ∈ tsupport Φ → i ∈ F) :
    ∫ z, Φ z ∂(diracSum b) = 2 * Real.pi * ∑ i ∈ F, Φ (b i)

/-- `∫ Φ d(2π Σ δ_{b_i}) = 2π Σᶠ_ζ #{i | b_i = ζ} Φ(ζ)` (the form of `OC.IsWeakLogModulus`). -/
theorem integral_diracSum_eq_finsum {ι : Type*} {b : ι → ℂ}
    (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite) {Φ : ℂ → ℝ} (hΦ : IsTestFunction disc Φ) :
    ∫ z, Φ z ∂(diracSum b) = 2 * Real.pi * ∑ᶠ ζ, (zeroCount b ζ : ℝ) * Φ ζ

/-- On `|z| < r < 1`, `v − Σ_{|b_i| ≤ r} log |z − b_i|` is a.e. a harmonic function (Weyl). -/
theorem exists_harmonicOnNhd_ae_eq {ι : Type*} {b : ι → ℂ}
    (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite) {v : ℂ → ℝ}
    (hv : IsWeakLaplacian disc v (diracSum b)) {r : ℝ} (hr : r < 1) {F : Finset ι}
    (hF : ∀ i, i ∈ F ↔ ‖b i‖ ≤ r) :
    ∃ h : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd h (ball 0 r) ∧
      ∀ᵐ z ∂(volume.restrict (ball 0 r)), v z = h z + ∑ i ∈ F, Real.log ‖z - b i‖

/-- Two local representatives `h + Σ log |· − b_i|` of the same `v` agree off the points `b_i`. -/
theorem eqOn_harmonic_add_sum_log {ι : Type*} {b : ι → ℂ} {v h₁ h₂ : ℂ → ℝ} {r : ℝ}
    {F G : Finset ι} (hh₁ : InnerProductSpace.HarmonicOnNhd h₁ (ball 0 r))
    (hh₂ : InnerProductSpace.HarmonicOnNhd h₂ (ball 0 r))
    (hv₁ : ∀ᵐ z ∂(volume.restrict (ball 0 r)), v z = h₁ z + ∑ i ∈ F, Real.log ‖z - b i‖)
    (hv₂ : ∀ᵐ z ∂(volume.restrict (ball 0 r)), v z = h₂ z + ∑ i ∈ G, Real.log ‖z - b i‖) :
    EqOn (fun z ↦ h₁ z + ∑ i ∈ F, Real.log ‖z - b i‖)
      (fun z ↦ h₂ z + ∑ i ∈ G, Real.log ‖z - b i‖) (ball 0 r \ range b)

/-- **A representative of `v` continuous off the points `b_i`** (gluing the local
representatives of `exists_harmonicOnNhd_ae_eq`). -/
theorem exists_continuousOn_ae_eq {ι : Type*} {b : ι → ℂ}
    (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite) {v : ℂ → ℝ}
    (hv : IsWeakLaplacian disc v (diracSum b)) :
    ∃ w : ℂ → ℝ, w =ᵐ[volume.restrict disc] v ∧ ContinuousOn w (disc \ range b)

/-- **`Δv = 2π Σ δ_{b_i}` ⇒ `v = log |g|` a.e.** for a holomorphic `g` with zero sequence `b`
(OC `LogModulus` applied to the continuous representative). -/
theorem exists_isZeroSeqOf_log_norm_ae_eq {ι : Type*} {b : ι → ℂ} (hb : ∀ i, b i ∈ disc)
    (hbfin : ∀ r < 1, {i | ‖b i‖ ≤ r}.Finite) {v : ℂ → ℝ}
    (hv : IsWeakLaplacian disc v (diracSum b)) :
    ∃ g : ℂ → ℂ, IsZeroSeqOf g b ∧ ∀ᵐ z ∂(volume.restrict disc), Real.log ‖g z‖ = v z

/-- `ℬ_p ⊆ ℬ_1` (`L^p(𝔻) ⊆ L¹(𝔻)`). -/
theorem memB_one_of_memB {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} (hf : MemB p f) : MemB 1 f

/-- `log⁺ |f| ∈ L^p` written with `max · 0`. -/
theorem memLp_max_log_norm_of_memB {p : ℝ} {f : ℂ → ℂ} (hf : MemB p f) :
    MemLp (fun z ↦ max (Real.log ‖f z‖) 0) (ENNReal.ofReal p) (volume.restrict disc)

/-- If `log |g| = v` a.e. on `𝔻` and `v⁺ ∈ L^p(𝔻)`, then `g ∈ ℬ_p(𝔻)`. -/
theorem memB_of_ae_log_norm_eq {p : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g disc)
    (hg0 : ∃ z ∈ disc, g z ≠ 0) {v : ℂ → ℝ}
    (hv : ∀ᵐ z ∂(volume.restrict disc), Real.log ‖g z‖ = v z)
    (hvp : MemLp (fun z ↦ max (v z) 0) (ENNReal.ofReal p) (volume.restrict disc)) :
    MemB p g

end Stab

/-- **Theorem 5.3** (p. 589). Every subsequence of a zero sequence of `ℬ_p(𝔻)` is a zero sequence
of `ℬ_p(𝔻)`. (For `p = 1` the paper's Schur argument fails; the proof uses `ℬ_1 = 𝒜_1` and
Theorem 5.1, NOTEBOOK E-08.) -/
theorem theorem5_3 {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (s : Set ι) :
    (∃ f : ℂ → ℂ, MemB p f ∧ IsZeroSeqOf f a) →
      ∃ g : ℂ → ℂ, MemB p g ∧ IsZeroSeqOf g (fun i : s ↦ a i)

end BrOC
```

---

## 10. NOTEBOOK candidates

- **N17-1 (E, = SOURCE_DIFFERENCES E-01/E-18).** p. 589, TeX ll. 1066, 1073, 1084. (i) `v(0) = π⁻¹∫v dA +
  (1/2π)∫{log|ζ|² + 1 − |ζ|²}Δv dA`: the constant must be `1/4π` (check `v = |z|²`: `1/2 − 1 ≠ 0` printed,
  `1/2 − 1/2 = 0` corrected). (ii) The same `1/2π → 1/4π` in the display for `u(z)`. (iii)
  `Q[u](z) = ℙ[u](z) + ∫|z|²((1−|ζ|²)/|1−ζ̄z|)²dμ` has **no constant**; correct: `(4π)⁻¹∫…dμ`. Checked:
  `Δ_ζ ψ_z = π⁻¹(q − P)` (sympy `simplify(...) = 0`) and the Green identity of §6.1. (With the printed
  normalisation of (4) the constant would be `1/2π`, but then `ℙ[u] + 𝕂[μ] ≠ u`.)
- **N17-2 (E, = E-08).** p. 589, TeX ll. 1098–1099: "Schur's lemma can be applied as well to the kernel
  above" holds only for `p > 1`: `∫_𝔻 (1−|z|²)²/|1−ζ̄z|⁴ dA(z) ≍ log(1/(1−|ζ|²))` is unbounded, so `Q` is not
  bounded on `L¹`. Theorem 5.3 for `p = 1` holds by `ℬ_1 = 𝒜_1` and Theorem 5.1 ((6) is hereditary).
- **N17-3 (S/D).** The proof of Theorem 5.3 uses pointwise values (`v(0)` for `v = u ∘ φ_z`) of a function
  that is only defined a.e. We replace the automorphism argument by the extended Green identity for the flat
  function `ψ_z(ζ) = (4π)⁻¹|z|²(1−|ζ|²)²/|1−ζ̄z|²`, `Δψ_z = π⁻¹(q(z,·) − P(z,·))`; this gives the
  `Q`-identity **for every** `z ∈ 𝔻`. The paper's display `u = Q[u] + …` is recovered a.e.
  (`ae_eq_qOp_add_integral`).
- **N17-4 (S).** No separate Schur test for `Q` is needed: `((1−|z|²)/|1−ζ̄z|²)² ≤ 4|1−zζ̄|⁻²` on `𝔻 × 𝔻`, so
  `Q[u⁺] ≤ (4/π) T(u⁺)` with `T` the operator of Lemma 4.1.
- **N17-5 (G).** p. 589, TeX ll. 1059–1061 (proof of Theorem 5.3): "if … there is `u`, `u⁺ ∈ L^p(𝔻)`, with
  `Δu = μ`" — the decomposition `u = ℙ[u] + 𝕂[Δu]` used next requires `u ∈ L¹(𝔻)`; for `u = log|f|`,
  `f ∈ ℬ_p`, this is the `𝒜_1 = 𝒲_1` remark of p. 586 (`log⁻|f| ∈ L¹` by the sub-mean value property).
  Also `v(z) ≲ ∫|z|²(…)²dν + ℙ[u]` needs `K(z,·) ∈ L¹(ν)` and `ν{z} = 0` (true for a.e. `z`), since the
  bound `K ≤ ψ_z` fails at `ζ = z` (`K(z, z) = (1 + |z|²)/4π` with the convention `log 0 = 0`; in the
  paper `log 0 = −∞` and the bound holds).
- **N17-6 (G/S).** pp. 588–589, TeX ll. 1040–1047: hyperbolic stability "is immediate from the characterization
  in Theorem 5.1". The needed geometric fact — a pseudo-hyperbolic `δ`-neighbourhood of `T_{kj}` meets at
  most `M(δ)` regions `T_{k'j'}`, all with `|k − k'| < K(δ)` — and the convexity/exchange-of-sums argument
  are supplied in §§2–4. Also: points `a_n = 0` lie in no `T_{kj}`; they affect only finitely many
  generations (`k < k₀(δ)`). The statement needs `b_n ∈ 𝔻` (implicit in the paper); `0 < δ` is not needed.
- **N17-7 (T, = E-23).** p. 589, TeX l. 1051: "this later property" → "this latter property".

## 11. Requests

To **M15** (exact statements assumed; names are proposals, equivalent forms are fine — please confirm the
names so the implementers can cite them):
1. `theorem5_1_A` exactly as pinned.
2. `theorem MemA.memB {p : ℝ} {f : ℂ → ℂ} (hf : MemA p f) : MemB p f`.
3. `theorem MemB.memW {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} (hf : MemB p f) : MemW p f`.
4. `theorem MemW.memA_one {f : ℂ → ℂ} (hf : MemW 1 f) : MemA 1 f` (`𝒲_1 ⊆ 𝒜_1`).
5. `theorem IsZeroSeqOf.finite_norm_le {ι : Type*} {f : ℂ → ℂ} {a : ι → ℂ} (h : IsZeroSeqOf f a) :
   ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite` (zeros of `f ≢ 0` on the connected disc are isolated and of finite order;
   `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`, compactness of `closedBall 0 r`).
6. `Δ log|f| = 2π Σ δ_{a_i}`: `theorem IsZeroSeqOf.isWeakLaplacian_log_norm {ι} {f : ℂ → ℂ} {a : ι → ℂ}
   (h : IsZeroSeqOf f a) : IsWeakLaplacian disc (fun z ↦ Real.log ‖f z‖) (zeroMeasure a)`. M15 cannot import
   M17 (cycle), so please define `zeroMeasure a := Measure.sum fun i ↦ ENNReal.ofReal (2 * Real.pi) •
   Measure.dirac (a i)`, **the same body as `Stab.diracSum a`** (`Zeros/Theorem53.lean`), so that
   `Stab.diracSum a = zeroMeasure a` is `rfl`. (Alternatively the coordinator moves `diracSum`, `zeroCount` and
   §7a into an M15 file and M17 imports them.)
7. **Dedup notice.** §7a (`exists_isZeroSeqOf_log_norm_ae_eq`: `Δv = 2πΣδ_{b_i}` ⇒ `v = log|g|` a.e.) is the
   "converse" listed in README for M15. M17 states and plans it here because the a.e. form (for `v` without a
   continuous representative) is what Theorem 5.3 needs. If M15 proves the same statement, keep one copy.

To the **coordinator**: add `BrOC.zeroSeq_A_hyperbolic`, `BrOC.zeroSeq_A_subtype` to the main results table
(§5.3 claims). `Stab.exists_isWeakLaplacian_posPart_memLp` is a reusable "subsolution" lemma.
