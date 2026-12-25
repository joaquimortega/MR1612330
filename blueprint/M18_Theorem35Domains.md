# M18 — Theorem 3.5 for bounded `C²` domains

Paper: §3.6, p. 581. J. Bruna, J. Ortega-Cerdà, Ann. SNS Pisa **24** (1997).
Before this module only the unit ball was done (M10, `theorem3_5_ball`), with the explicit Green function of the ball.

**Status (2026-12-25):** implemented. The plan and the statements were reviewed in `reviews/rv10_M18.md` before the end of the
implementation; its findings are included here. The code is authoritative where it differs.

`E` is a real inner product space, `n = finrank ℝ E ≥ 2`, `Ω ⊂ E` with `IsC2Domain Ω` (bounded, `Ω = {ρ < 0}`, `ρ ∈ C²(E)`, `∇ρ ≠ 0` on
`{ρ = 0}`), `δ = bdist Ω`, `σ = sphereArea E`, `Γ = fundSol` (`ΔΓ = δ₀`, `Γ(w) = Γ̃(|w|²)`, `Γ̃'(t) = t^{−n/2}/(2σ)`).
`μ` is a positive measure on `E`, finite on the compact subsets of `Ω`. `ν = δ dμ`. `Ω` need not be connected.

## 0. Statements

**Theorem 3.5** (new main theorem). Let `0 < λ < 1`. There is `u` with `|u| ≤ C` a.e. on `Ω` and `Δu = μ` weakly on `Ω` if and only if
`ν` is a Carleson measure on `Ω` and

(2) `∫₀^{λδ(x)} μ(B(x, r)) r^{1−n} dr ≤ C'` for all `x ∈ Ω`.

```lean
theorem theorem3_5 (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    (∃ u : E → ℝ, (∃ C : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ C) ∧ IsWeakLaplacian Ω u μ) ↔
      IsCarlesonOn Ω (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)) ∧
        ∃ C : ℝ, ∀ x ∈ Ω,
          ∫⁻ r in Ioo 0 (lam * bdist Ω x),
              μ (ball x r) * ENNReal.ofReal r ^ (1 - (finrank ℝ E : ℝ)) ≤ ENNReal.ofReal C
```

**(3) ⟺ Carleson** (p. 581, l. 630–632) for the same domains, every positive `μ` (no finiteness needed), `0 < λ < 1`:

```lean
theorem isCarlesonOn_iff_cond3_of_isC2Domain [Nontrivial E] {Ω : Set E} (hΩ : IsC2Domain Ω)
    {μ : Measure E} {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    IsCarlesonOn Ω (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)) ↔
      ∃ C : ℝ, ∀ x ∈ Ω,
        ∫⁻ y in Ω \ ball x (lam * bdist Ω x),
            ENNReal.ofReal (bdist Ω x) * ENNReal.ofReal (bdist Ω y) *
              edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C
```

`theorem3_5_ball` and `isCarlesonOn_iff_cond3` (the unit ball) keep their names and statements.

## 1. Route, and what is different from the paper

The paper quotes the estimates of `G_Ω` and `P_Ω` ([Swe]) and the Green decomposition of a bounded subharmonic function. Neither is needed:

* **(⇐)** Replace `G_Ω(y, x)` by `k(x, y) = Γ(x − y) − Γ(z(x) − y)`, where `z(x) ∉ Ω` is the reflected point of the proof of Theorem 3.3.
  As a function of `y ∈ Ω` it has Laplacian `δ_x`. It does not vanish on `∂Ω`, but there it is small: `|k(x, y)| ≲ δ(x)(δ(y) + |x−y|²)/|x−y|ⁿ`
  far from the diagonal. The first term is the size of the Green function, the second one is integrable against a Carleson measure.
* **(⇒ (2))** Already proved for any `Ω` (`exists_cond2_of_bounded`).
* **(⇒ Carleson)** The test function is a cut-off of the defining function: `χ·(−ρ) ≃ δ` on `B(ξ, r) ∩ Ω`, made smooth and compactly supported in `Ω` with
  the convex ramp of M10. Since `∫ΔΦ = 0`, only `∫_Ω|Δ(χρ)| ≲ r^{n−1}` matters.

So only the uniform interior and exterior ball condition (M05) and `ρ ∈ C²` are used. No boundary regularity of solutions.

## 2. Geometry: a reflected point for every `x ∈ Ω`

**Lemma 2.1** (`IsC2Domain.exists_isFarReflection`; the properties are the structure `IsFarReflection Ω A z`). There are `A ≥ 1` and a measurable `z : E → E` such that for all `x, y ∈ Ω`
1. `δ(x) ≤ |z(x) − y|`;
2. `|x − z(x)| ≤ A δ(x)`;
3. `| |z(x) − y|² − |x − y|² | ≤ A δ(x) (δ(y) + (δ(x) + |x − y|)²)`.

In particular `z(x) ∉ Ω` (otherwise take `y = z(x)` in 1; `δ(x) > 0`).

*Proof.* Let `R > 0` be a radius of the uniform ball condition (`IsC2Domain.exists_hasUniformBalls`), `R₁ = R/2`, and `D > 0` with `D ≥ diam Ω`
(`D = diam Ω + 1`). Note `δ ≤ diam Ω ≤ D` (`bdist_le_diam`).

*Points with `δ(x) ≤ R₁`.* `z(x) = 2p − x`, `p = nearestPt Ω x ∈ ∂Ω`, `|x − p| = δ(x)`. This is the point of `HasUniformBalls.exists_reflection`, but
that lemma does not give the formula `z(x) = 2p − x`, so the construction is repeated: `z` is measurable because `nearestPt` is Lipschitz near `∂Ω`, and
`|x − z(x)| = 2δ(x)`. (`HasUniformBalls.reflection_bounds` has 1 and 3.) Let `ν` be the unit vector of the ball condition at `p`: `B(p − Rν, R) ⊂ Ω`, `B(p + Rν, R) ∩ Ω = ∅`. By
`sub_eq_bdist_smul_of_disjoint`, `p − x = δ(x)ν`, so `x = p − δ(x)ν`, `z(x) = p + δ(x)ν`. With `t = ⟨ν, p − y⟩`,
`|z(x) − y|² − |x − y|² = |(p−y) + δ(x)ν|² − |(p−y) − δ(x)ν|² = 4δ(x)t`. Claim: `|t| ≤ δ(y) + (2/R)(δ(x) + |x−y|)²`.
- *Property 1.* The lower bound below gives `2Rt ≥ −|y−p|²`, so `|z(x) − y|² = |p−y|² + 2δ(x)t + δ(x)² ≥ (1 − δ(x)/R)|p−y|² + δ(x)² ≥ δ(x)²`.
- *Lower bound.* `y ∈ Ω` is not in `B(p + Rν, R)`: `R² ≤ |y − p − Rν|² = |y−p|² + 2Rt + R²`, so `t ≥ −|y−p|²/(2R)`, and `|y−p| ≤ |x−y| + δ(x)`.
- *Upper bound.* Let `q ∈ ∂Ω` be a nearest point of `y`, `|y−q| = δ(y)`. `q ∉ Ω` (`Ω` open), so `q ∉ B(p − Rν, R)`:
  `R² ≤ |q − p + Rν|² = |q−p|² + 2R⟨q−p, ν⟩ + R²`, so `⟨p−q, ν⟩ ≤ |q−p|²/(2R)`. Then `t = ⟨ν, p−q⟩ + ⟨ν, q−y⟩ ≤ |q−p|²/(2R) + δ(y)`.
  Moreover `|q−p| ≤ δ(y) + |y−p| ≤ δ(y) + |x−y| + δ(x) ≤ 2(δ(x) + |x−y|)`, because `δ(y) ≤ δ(x) + |x−y|`. So `|q−p|²/(2R) ≤ (2/R)(δ(x)+|x−y|)²`.

This gives 3 with `A ≥ 4 max(1, 2/R)`, and 2 with `A ≥ 2`.

*Points with `δ(x) > R₁`.* `z(x) = x + 2D e`, `e` a fixed unit vector. For `y ∈ Ω`: `|z(x) − y| ≥ 2D − |x−y| ≥ D ≥ δ(x)`; `|x − z(x)| = 2D ≤ (2D/R₁)δ(x)`;
`|z(x)−y| ≤ 3D` and `|x−y| ≤ D`, so the left side of 3 is at most `9D² ≤ 9D² R₁^{−3} δ(x)·δ(x)²`, which is at most the right side if `A ≥ 9D²/R₁³`.

`A` is the maximum of the constants. Measurability: piecewise, on the measurable set `{x ∈ Ω : δ(x) ≤ R₁}` and its complement. ∎

## 3. The kernel

**Definition.** `reflectedKernel z x y = Γ̃(|x − y|²) − Γ̃(|z(x) − y|²) = Γ(x − y) − Γ(z(x) − y)` (`x` is the pole, `y` the variable). Measurable in `(x, y)`.

**Lemma 3.1** (`abs_fundProfile_sub_le`). If `m > 0` and `t₀, t₁ ≥ m²` then `|Γ̃(t₁) − Γ̃(t₀)| ≤ (2σ)^{−1} m^{−n} |t₁ − t₀|`.
*Proof.* Mean value inequality on the convex set `[m², ∞)`, where `|Γ̃'(t)| = t^{−n/2}/(2σ) ≤ m^{−n}/(2σ)`. ∎

**Lemma 3.2 (far bound)**. For `0 < λ < 1` there is `C` such that for `x, y ∈ Ω` with `|x − y| ≥ (λ/2)δ(y)` (so `x ≠ y`):
`|k(x, y)| ≤ C δ(x) (δ(y)|x−y|^{−n} + |x−y|^{2−n})`.
*Proof.* `a = |x−y| > 0`, `b = |z(x)−y|`. By 2.1, `a ≤ b + |x − z(x)| ≤ b + Aδ(x) ≤ (1+A)b`. So `a, b ≥ m := a/(1+A)`, and 3.1 with 2.1.3 gives
`|k| ≤ (2σ)^{−1}(1+A)ⁿ a^{−n} A δ(x)(δ(y) + (δ(x)+a)²)`. Here `δ(x) ≤ δ(y) + a ≤ (2/λ + 1)a`, so `(δ(x)+a)² ≤ (2 + 2/λ)²a²`. ∎

**Lemma 3.3 (near bound)**. For `0 < λ < 1` there is `C` such that for `y ∈ Ω`, `|x − y| < (λ/2)δ(y)`:
`|k(x, y)| ≤ C ∫_{|x−y|}^{λδ(y)} s^{1−n} ds`.
*Proof.* If `x = y` the right side is `∞` (`n ≥ 2`, `C > 0`). Let `x ≠ y`, `d = δ(y)`, `a = |x−y|`, `b = |z(x)−y|`. `δ(x) ≥ d − a > d/2`, so `x ∈ Ω`, and
`b ≥ δ(x) > d/2 > a`. Also `δ(x) ≤ d + a ≤ (3/2)d` and `b ≤ a + Aδ(x) ≤ (1/2 + 3A/2)d = K·λd` with `K = (1+3A)/(2λ) ≥ 1`. By `fundProfile_sq_sub_fundProfile_sq`,
`|k| = Γ̃(b²) − Γ̃(a²) = σ^{−1}∫_a^b s^{1−n}ds ≤ σ^{−1}(2K−1)∫_a^{λd}s^{1−n}ds` (`lintegral_Ioo_rpow_le_of_le_mul`, as `a < λd/2`; in `ℝ≥0∞`:
`ofReal_fundProfile_sq_sub_fundProfile_sq`). ∎

**Lemma 3.4 (representation)**. For a test function `Φ` on `Ω` and `x ∈ Ω`: `∫ k(x, y) ΔΦ(y) dy = Φ(x)`.
*Proof.* `integral_fundSol_mul_laplacian`: `∫ Γ(c − y)ΔΦ(y)dy = Φ(c)` for every `c ∈ E`. Take `c = x` and `c = z(x) ∉ Ω`, where `Φ = 0`. ∎

## 4. Carleson measures on `Ω`

`ν` is a Carleson measure: `ν(B(ξ, r) ∩ Ω) ≤ C r^{n−1}`, `ξ ∈ ∂Ω`, `r > 0`.

**Lemma 4.1**. `Ω` open, `Ω ≠ E`, `κ > 0`. If `ν` is Carleson there is `C ≥ 0` with `ν(B(x, t) ∩ Ω) ≤ C t^{n−1}` for `x ∈ Ω`, `t ≥ κδ(x)`.
*Proof.* `B(x, t) ⊂ B(ξ, (1 + κ^{−1})t)`, `ξ` a nearest boundary point. (The proof of M10 for the ball, unchanged.) ∎

**Lemma 4.2 (tail)**: M10, `lintegral_compl_ball_edist_rpow_le`: if `ν(B(x,t)) ≤ K t^a` for `t ≥ ρ > 0` and `a < s`, then
`∫_{|x−y| ≥ ρ}|x−y|^{−s}dν(y) ≤ C(a, s) K ρ^{a−s}`.

**Lemma 4.3 (the other side)** (`lintegral_annulus_edist_rpow_le`). If `ν(B(x,t)) ≤ K t^a` for `t ≥ ρ > 0`, `0 ≤ κ < a`, `D > 0`, then
`∫_{ρ ≤ |x−y| ≤ D}|x−y|^{−κ}dν(y) ≤ C(a, κ) K D^{a−κ}`, `C(a, κ) = 2^{κ+a}/(1 − 2^{κ−a})`.
*Proof.* For `0 < d ≤ D`: `d^{−κ} ≤ Σ_{k≥0}(2^{−k−1}D)^{−κ}1_{d ≤ 2^{−k}D}` (`ofReal_rpow_neg_le_tsum_Iic`). Integrate over `ρ ≤ |x−y| ≤ D`. The `k`-th term
is `0` if `2^{−k}D < ρ`; otherwise it is at most `(2^{−k−1}D)^{−κ}ν(B(x, 2·2^{−k}D)) ≤ (2^{−k−1}D)^{−κ}K(2^{1−k}D)^a = 2^{κ+a}K D^{a−κ}2^{−k(a−κ)}`. Sum
the geometric series. ∎

**Lemma 4.4 (Carleson ⇒ (3))**: as in M10 from 4.1 and 4.2 with `s = n`, `a = n − 1`:
`δ(x)∫_{Ω ∖ B(x, λδ(x))}|x−y|^{−n}dν(y) ≤ C`. `Ω` open, `Ω ≠ E`.

**Lemma 4.5 ((3) ⇒ Carleson)**, `Ω` a `C²` domain. *Proof.* (3) with constant `C ≥ 0` gives, for `x ∈ Ω`, `T > 0` and `S ⊂ (Ω ∖ B(x, λδ(x))) ∩ B(x, T)`,
`ν(S) ≤ C Tⁿ/δ(x)`. Let `κ = (1−λ)/(1+λ) ∈ (0, 1)`, so `1 − κ − λ = λκ`. Let `R` be the radius of the ball condition, `ξ ∈ ∂Ω`, `ν_ξ` its unit vector. For `0 < r ≤ R`
put `x₁ = ξ − rν_ξ`, `x₂ = ξ − κrν_ξ`. By `bdist_sub_smul`, `δ(x₁) = r`, `δ(x₂) = κr` (so both are in `Ω`), and `|x₁ − x₂| = (1−κ)r`. Then
- `(Ω ∖ B(x₁, λr)) ∩ B(ξ, r) ⊂ B(x₁, 2r)`: mass at most `C(2r)ⁿ/r`;
- `B(x₁, λr) ⊂ Ω`, does not meet `B(x₂, λκr)` because `(1−κ)r − λr = λκr`, and is inside `B(x₂, 2r)`: mass at most `C(2r)ⁿ/(κr)`.

So `ν(B(ξ, r) ∩ Ω) ≤ 2ⁿ(1 + κ^{−1})C r^{n−1}` for `r ≤ R`. For `r > R`: with `D > diam Ω` and the same two points for `r = R`, `Ω ⊂ B(x_i, D)`, so
`ν(Ω) ≤ C Dⁿ/R + C Dⁿ/(κR) < ∞`, and `ν(Ω) ≤ (ν(Ω)/R^{n−1}) r^{n−1}`. If `∂Ω = ∅` there is nothing to prove. ∎

## 5. Sufficiency

Assume `ν` Carleson and (2). Then:

**Lemma 5.1**. There is `C` with `∫_Ω|k(x, y)|dμ(x) ≤ C` for all `y ∈ Ω`.
*Proof.* `Ω ⊂ N ∪ F`, `N = B(y, (λ/2)δ(y))`, `F = Ω ∖ N`.
*Near part*: 3.3 and `setLIntegral_ball_le_of_le_lintegral_Ioo`, which is the layer-cake identity `∫₀^ρ μ(B(y,t))t^{1−n}dt = ∫_{B(y,ρ)}(∫_{|x−y|}^ρ s^{1−n}ds)dμ(x)` (`lintegral_measure_ball_mul_rpow_eq`), `ρ = λδ(y)`; `μ` is
finite on `B̄(y, λδ(y)) ⊂ Ω`. (The ball, M10, uses the same lemma.) So the near part is at most `C·C'`, `C'` the constant of (2).
*Far part*: 3.2, with `δ(x)dμ(x) = dν(x)`: at most `C(δ(y)∫_F|x−y|^{−n}dν + ∫_F|x−y|^{2−n}dν)`. The first term is bounded by 4.4 with `λ/2`. For the second: `|x−y| ≤ D`
on `Ω`, and by 4.1 (`κ = λ/2`) `ν(B(y,t) ∩ Ω) ≤ C t^{n−1}` for `t ≥ (λ/2)δ(y)`. 4.3 with `a = n − 1`, exponent `n − 2 ≥ 0`: at most `C·D`. ∎

**Lemma 5.2**. `u(y) = ∫_Ω k(x, y)dμ(x)` satisfies `|u| ≤ C` on `Ω` and `Δu = μ` weakly on `Ω`.
*Proof.* The bound is 5.1. `u` is measurable (`μ|_Ω` is σ-finite) and bounded on the bounded set `Ω`, so locally integrable. For a test function `Φ`:
`∫∫|k(x,y)||ΔΦ(y)|dμ(x)dy ≤ C∫|ΔΦ| < ∞` (`ΔΦ = 0` off `Ω`), so Fubini and 3.4 give
`∫uΔΦ = ∫_Ω(∫k(x,y)ΔΦ(y)dy)dμ(x) = ∫_ΩΦdμ = ∫Φdμ`. ∎

## 6. Necessity of the Carleson condition

Let `|u| ≤ M` a.e. on `Ω`, `Δu = μ` weakly; `M ≥ 0` without loss of generality.

`μ` is finite on the compact subsets of `Ω` in 6.1, 6.2 and 6.4.

**Lemma 6.1** (`C²` test functions). If `Φ ∈ C²(E)`, `Φ ≥ 0`, `supp Φ ⊂ Ω` compact, then `∫Φdμ ≤ M∫|ΔΦ|`.
*Proof.* For small `h`, `Φ_h = Φ * η_h` is a test function on `Ω`, `Φ_h ≥ 0`, `ΔΦ_h = (ΔΦ) * η_h` (`laplacian_integral_kernel_mul`), `∫|ΔΦ_h| ≤ ∫|ΔΦ|` (Tonelli). By
`IsWeakLaplacian.integral_le_mul_integral_abs_laplacian`, `∫Φ_hdμ ≤ M∫|ΔΦ|`. `Φ_h → Φ` pointwise as `h → 0`; Fatou. ∎

**Lemma 6.2**. Let `w ∈ C²(E)` with `w ≤ 0` off `Ω`. Then `∫w⁺dμ ≤ 2M∫_Ω|Δw|`.
*Proof.* Let `ψ = convexRamp` (M10): smooth, convex, `ψ = 0` on `(−∞, 1]`, `0 ≤ ψ' ≤ 1`, `ψ ≥ 0`, `ψ(t) ≥ t − 2`. For `ε > 0` let `Φ_ε = εψ(w/ε)`. It is `C²` and `≥ 0`, and its
support is in `{w ≥ ε}`, which is closed and contained in the bounded set `Ω`, so compact. By the chain rule
`ΔΦ_ε = ψ'(w/ε)Δw + ε^{−1}ψ''(w/ε)|∇w|² ≥ −1_Ω|Δw|` (off `Ω`, `Φ_ε = 0` near the point: `{w < ε}` is open and contains the complement of `Ω`). Since `∫ΔΦ_ε = 0`,
`∫|ΔΦ_ε| = 2∫(ΔΦ_ε)⁻ ≤ 2∫_Ω|Δw|`; the last integral is finite (`Δw` is continuous, `Ω̄` compact). By 6.1, `∫Φ_εdμ ≤ 2M∫_Ω|Δw|`. As `ε → 0`,
`liminf Φ_ε ≥ w⁺` (`Φ_ε ≥ max(0, w − 2ε)`); Fatou along `ε = 1/(k+1)`. ∎

**Lemma 6.3**. There is `c > 0` with `cδ(y) ≤ −ρ(y)` for `y ∈ Ω`.
*Proof.* `Ω̄` is compact and `ρ ≤ 0` on `Ω̄`; `ρ = 0` on `∂Ω`. Let `Z = {y ∈ Ω̄ : ρ(y) = 0}`, compact, `∇ρ ≠ 0` on `Z`. So the continuous function `−ρ + |∇ρ|` is positive on `Ω̄`, and
`−ρ + |∇ρ| ≥ 2m` there for some `m > 0`: `|∇ρ(y)| ≥ m` for `y ∈ Ω̄` with `ρ(y) ≥ −m`. `exists_taylor_bound` on `Ω̄` gives `N ≥ 0` with
`|ρ(x) − ρ(y) − Dρ(y)(x−y)| ≤ N|x−y|²` for `y ∈ Ω̄`, `|x−y| ≤ 1`. Let `y ∈ Ω`, `τ = −ρ(y) > 0`.
If `τ ≤ s₁ := min(m/2, m²/(4(N+1)))`: let `v = ∇ρ(y)/|∇ρ(y)|`, `h = 2τ/m ≤ 1`. Then `ρ(y + hv) ≥ −τ + h m − N h² = τ − 4Nτ²/m² = τ(1 − 4Nτ/m²) ≥ 0`, so `y + hv ∉ Ω` and
`δ(y) ≤ h = 2τ/m`. If `τ > s₁`: `δ(y) ≤ D < (D/s₁)τ`. So `c = min(m/2, s₁/D)`. ∎

**Lemma 6.4**. `ν = δdμ` is a Carleson measure on `Ω`.
*Proof.* Let `B₀` be a closed ball that contains `Ω`, hence `Ω̄`; it is convex and compact, so there is `L` with `|∇ρ| ≤ L`, `|Δρ| ≤ L` on `B₀`. Let `ξ ∈ ∂Ω`; `ρ(ξ) = 0`.

*`0 < r ≤ 1`.* `χ(y) = unitCut((2r)^{−1}(y − ξ))` (M09): smooth, `0 ≤ χ ≤ 1`, `χ = 1` on `B̄(ξ, r)`, `χ = 0` off `B(ξ, 2r)`, `|∇χ| ≤ C₀/(2r)`, `|Δχ| ≤ C₀/(2r)²`, both zero off `B̄(ξ, 2r)`. `w = −χρ` is
`C²`, and `w ≤ 0` off `Ω` because `ρ ≥ 0` there. On `Ω ∩ B̄(ξ, 2r) ⊂ B₀`: `|ρ(y)| = |ρ(y) − ρ(ξ)| ≤ L|y − ξ| ≤ 2Lr`, so
`|Δw| ≤ χ|Δρ| + 2|∇χ||∇ρ| + |ρ||Δχ| ≤ L + C₀L/r + C₀L/(2r) ≤ C₁/r`, and `Δw = 0` on `Ω ∖ B̄(ξ, 2r)`. So `∫_Ω|Δw| ≤ (C₁/r)|B̄(0, 1)|(2r)ⁿ = C₂r^{n−1}`. By 6.3 and 6.2
`cν(B(ξ, r) ∩ Ω) ≤ ∫_{B(ξ,r)∩Ω}(−ρ)dμ ≤ ∫w⁺dμ ≤ 2MC₂r^{n−1}`.

*`r > 1`.* 6.2 with `w = −ρ`: `cν(Ω) ≤ 2M∫_Ω|Δρ| ≤ 2ML|Ω| ≤ 2ML|Ω|r^{n−1}`. ∎

(2) is `exists_cond2_of_bounded`. This completes the proof of the theorem.

## 7. Lean files

| File (under `BrunaOrtegaCerda/`) | Content | Uses |
|---|---|---|
| `Domain/Carleson.lean` | §4 (4.2 moved from `Ball/Carleson.lean`; the rest generalized from it, the ball is the case `isC2Domain_ball`; NOTEBOOK I-08) | M05 |
| `Domain/Reflection.lean` | §2 | M05 |
| `Domain/ReflectedKernel.lean` | §3 | §2, `Kernel.lean` (measurability of `Γ`), `Ball/Green.lean` (integral identities of `Γ̃`) |
| `Domain/Potential.lean` | §5 | §3, §4 |
| `Domain/Necessity.lean` | §6 | `Ball/Necessity.lean` (ramp, chain rule, `∫ΔΦ = 0`), `Foundations/UnitCut.lean` (`unitCut`, moved from `Section35Kernel.lean`, which is not a `module`) |
| `Theorem35.lean` | `theorem3_5` next to `theorem3_5_ball` | all |
