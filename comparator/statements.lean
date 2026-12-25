/-! ### §§2–3: general dimension

`E` is a finite-dimensional real inner product space with Lebesgue measure, `n = finrank ℝ E`. -/

section MainGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Theorem 2.1** (p. 573).  Let `μ` be a positive measure on `E` (`n = dim E`, the hypothesis
`n > 2` of the paper is not needed), `1 < p < ∞` and `0 < α < n`.  Then `T_α μ ∈ L^p(E)` if and
only if `μ*_α ∈ L^p(E)`. -/
theorem theorem2_1 {α p : ℝ} (hα₀ : 0 < α) (hαn : α < finrank ℝ E) (hp : 1 < p)
    (μ : Measure E) :
    ∫⁻ x, rieszPotential α μ x ^ p < ∞ ↔ ∫⁻ x, fracMaximal α μ x ^ p < ∞ := by sorry

/-- **§2, claim 3** (p. 573): there are no nonzero subharmonic functions in `L^p(ℝ²)`,
`1 ≤ p < ∞`: if `Δu = μ` weakly on `E`, `dim E = 2`, `μ` finite on compact sets and
`u ∈ L^p(E)`, then `u = 0` a.e. and `μ = 0`. -/
theorem subharmonic_Lp_plane (hn : finrank ℝ E = 2) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    u =ᵐ[volume] 0 ∧ μ = 0 := by sorry

/-- **§2, claim 4** (p. 573): for `n ≥ 3` and `1 ≤ p < ∞`, a subharmonic `u ∈ L^p(E)` with
`Δu = μ` (`μ` finite on compact sets) is the Newtonian potential of `μ`:
`u ≤ 0` and `−u(x) = c_n ∫ |x − y|^{2−n} dμ(y)` for a.e. `x`, `c_n = 1/((n − 2)σ_n)`,
`σ_n = n · vol(B(0,1))`; the Riesz potential `T₂μ` is in `L^p(E)`; and `p > n/(n − 2)` unless
`μ = 0`. -/
theorem subharmonic_Lp_newtonian (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h : IsWeakLaplacian univ u μ) :
    (∀ᵐ x, u x ≤ 0 ∧ ENNReal.ofReal (-u x) =
        ENNReal.ofReal
            ((((finrank ℝ E : ℝ) - 2) * (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹) *
          rieszPotential 2 μ x) ∧
      ∫⁻ x, rieszPotential 2 μ x ^ p < ∞ ∧
      (μ ≠ 0 → (finrank ℝ E : ℝ) / (finrank ℝ E - 2) < p) := by sorry

/-- **§2, converse of claim 4** (p. 573, "exactly those Newtonian potentials belonging to
`L^p`"): for `n ≥ 3`, `1 ≤ p < ∞`, if `T₂μ ∈ L^p(E)` then `u = −c_n T₂μ` is in `L^p(E)` and
solves `Δu = μ` weakly on `E`. -/
theorem subharmonic_Lp_of_rieszPotential (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure E} (hT : ∫⁻ x, rieszPotential 2 μ x ^ p < ∞) :
    MemLp (fun x ↦ -((((finrank ℝ E : ℝ) - 2) * (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹ *
        (rieszPotential 2 μ x).toReal)) (ENNReal.ofReal p) volume ∧
      IsWeakLaplacian univ (fun x ↦ -((((finrank ℝ E : ℝ) - 2) *
        (finrank ℝ E * volume.real (ball (0 : E) 1)))⁻¹ * (rieszPotential 2 μ x).toReal)) μ :=
  by sorry

/-- **§2, claim 5** (p. 573): for `n ≥ 3` and `1 ≤ p < ∞`, there is a subharmonic `u ∈ L^p(E)`
with `Δu = μ` iff the Riesz potential of order `2` of `μ` is in `L^p(E)`. -/
theorem exists_subharmonic_Lp_iff (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 ≤ p) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) volume ∧ IsWeakLaplacian univ u μ) ↔
      ∫⁻ x, rieszPotential 2 μ x ^ p < ∞ := by sorry

/-- **§2, claim 5 for `p = ∞`, `n ≥ 3`** (p. 571 announces `1 ≤ p ≤ ∞`; NOTEBOOK N11-1): there is
a bounded `u` with `Δu = μ` weakly on `E` iff the Riesz potential `T₂μ` is bounded a.e. -/
theorem exists_subharmonic_Linfty_iff (hn : 3 ≤ finrank ℝ E) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u ∞ volume ∧ IsWeakLaplacian univ u μ) ↔
      ∃ C : ℝ, ∀ᵐ x, rieszPotential 2 μ x ≤ ENNReal.ofReal C :=
  by sorry

/-- **§2, claim 5 for `p = ∞`, `n = 2`**: there is a bounded `u` with `Δu = μ` weakly on `E` iff
`μ = 0`. -/
theorem exists_subharmonic_Linfty_iff_of_eq_two (hn : finrank ℝ E = 2) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u ∞ volume ∧ IsWeakLaplacian univ u μ) ↔ μ = 0 := by sorry

/-- **Lemma 3.2** (p. 575), for an arbitrary centre `a` (the paper: `a = 0`), without the
hypothesis that `μ` lives on `B(a, 8ε)`:
`∫_{B(a,ε)} (∫_{|x−y|≤ε} |x−y|^{2−n} dμ(y))^p dx`
`≤ C_p ∫_{B(a,3ε)} (sup_{0<r≤5ε} μ(B(x,r)) r^{2−n})^p dx`. -/
theorem lemma3_2 {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, ∀ (a : E) (ε : ℝ) (μ : Measure E),
      ∫⁻ x in ball a ε,
          (∫⁻ y in closedBall x ε, edist x y ^ (2 - (finrank ℝ E : ℝ)) ∂μ) ^ p ≤
        ENNReal.ofReal C * ∫⁻ x in ball a (3 * ε),
          (⨆ (r : ℝ) (_ : r ∈ Ioc 0 (5 * ε)),
            μ (ball x r) * ENNReal.ofReal r ^ (2 - (finrank ℝ E : ℝ))) ^ p := by sorry

/-- **Theorem 3.1** (p. 574). For a bounded `C²` domain `Ω ⊆ E`, `n = dim E ≥ 2`, a positive
measure `μ` on `Ω` (finite on the compact subsets of `Ω`) and `1 ≤ p < ∞`, the following are
equivalent: (a) there is a (subharmonic) `u ∈ L^p(Ω)` with `Δu = μ`; (b) `T_λ μ ∈ L^p(Ω)` for some
`0 < λ < 1`; (c) `μ*_λ ∈ L^p(Ω)` for some `0 < λ < 1`; and (b), (c) do not depend on `λ`. -/
theorem theorem3_1 (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) :
    List.TFAE
      [∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ,
       ∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞,
       ∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞,
       ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞,
       ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, localMaximal Ω lam μ x ^ p < ∞] := by sorry

/-- **Theorem 3.1, `p = 1`** (p. 574): (a) ⟺ (d) `∫_Ω δ(x)² dμ(x) < ∞`. -/
theorem theorem3_1_one (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u 1 (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ) ↔
      ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞ := by sorry

section Domain

variable {Ω : Set E}

/-- **Theorem 3.3** (p. 577). For a bounded `C²` domain there is `C` such that every test function
`Φ` on `Ω` satisfies `|Φ(x)| ≤ C δ(x)² ‖ΔΦ‖_∞` for `x ∈ Ω` (here `‖ΔΦ‖_∞ ≤ M`). -/
theorem theorem3_3 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) :
    ∃ C : ℝ, ∀ Φ : E → ℝ, IsTestFunction Ω Φ → ∀ M : ℝ, (∀ y, |Δ Φ y| ≤ M) →
      ∀ x ∈ Ω, |Φ x| ≤ C * bdist Ω x ^ 2 * M := by sorry

/-- **Theorem 3.4** (p. 580). For `1 < q < ∞` there is `M` (depending on `q` and `Ω`) such that
every test function `Φ` on `Ω` satisfies `∫_Ω |Φ|^q δ^{−2q} ≤ M ∫_Ω |ΔΦ|^q`. -/
theorem theorem3_4 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) {q : ℝ} (hq : 1 < q) :
    ∃ M : ℝ, ∀ Φ : E → ℝ, IsTestFunction Ω Φ →
      ∫⁻ x in Ω, ENNReal.ofReal (|Φ x| ^ q * bdist Ω x ^ (-2 * q)) ≤
        ENNReal.ofReal M * ∫⁻ x in Ω, ENNReal.ofReal (|Δ Φ x| ^ q) := by sorry

end Domain

/-- **Remark after Theorem 3.4** (p. 581): for `n = 2`, an equivalent condition to (b) is
`∫_Ω μ(B(x, λδ(x)))^{p−1} δ(x)² dμ(x) < ∞`; this holds for every fixed `λ ∈ (0, 1)`. -/
theorem remark3_4 (h2 : finrank ℝ E = 2) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ x in Ω, localPotential Ω lam μ x ^ p < ∞ ↔
      ∫⁻ x in Ω, μ (ball x (lam * bdist Ω x)) ^ (p - 1) * ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞ :=
  by sorry

/-- **Theorem 3.5** for a bounded `C²` domain `Ω` of `E` (`n = finrank ℝ E ≥ 2`): for `0 < λ < 1`
and `μ` finite on the compact subsets of `Ω`, there is a bounded `u` with `Δu = μ` weakly on `Ω` if
and only if `δ(y) dμ(y)` is a Carleson measure on `Ω` and
`∫₀^{λδ(x)} μ(B(x, r)) / r^{n−1} dr ≤ C` for all `x ∈ Ω` (condition (2)). -/
theorem theorem3_5 (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩ : IsC2Domain Ω) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    (∃ u : E → ℝ, (∃ C : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ C) ∧ IsWeakLaplacian Ω u μ) ↔
      IsCarlesonOn Ω (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)) ∧
        ∃ C : ℝ, ∀ x ∈ Ω,
          ∫⁻ r in Ioo 0 (lam * bdist Ω x),
              μ (ball x r) * ENNReal.ofReal r ^ (1 - (finrank ℝ E : ℝ)) ≤ ENNReal.ofReal C :=
  by sorry

/-- **Theorem 3.5** for the unit ball `B` of `E` (`n = finrank ℝ E ≥ 2`): for `0 < λ < 1` and `μ`
finite on the compact subsets of `B`, there is a bounded `u` with `Δu = μ` weakly on `B` if and
only if `δ(y) dμ(y)` is a Carleson measure on `B` and
`∫₀^{λδ(x)} μ(B(x, r)) / r^{n−1} dr ≤ C` for all `x ∈ B` (condition (2)). -/
theorem theorem3_5_ball (hn : 2 ≤ finrank ℝ E) {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ ball (0 : E) 1 → μ K < ∞) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    (∃ u : E → ℝ, (∃ C : ℝ, ∀ᵐ x ∂(volume.restrict (ball (0 : E) 1)), |u x| ≤ C) ∧
        IsWeakLaplacian (ball (0 : E) 1) u μ) ↔
      IsCarlesonOn (ball (0 : E) 1)
          (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) ∧
        ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
          ∫⁻ r in Ioo 0 (lam * bdist (ball (0 : E) 1) x),
              μ (ball x r) * ENNReal.ofReal r ^ (1 - (finrank ℝ E : ℝ)) ≤ ENNReal.ofReal C :=
  by sorry

/-- **§3.6: (3) holds iff `δ dμ` is a Carleson measure**, for a bounded `C²` domain `Ω`, any
`0 < λ < 1` and any measure `μ`. -/
theorem isCarlesonOn_iff_cond3_of_isC2Domain [Nontrivial E] {Ω : Set E} (hΩ : IsC2Domain Ω)
    {μ : Measure E} {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    IsCarlesonOn Ω (μ.withDensity fun y ↦ ENNReal.ofReal (bdist Ω y)) ↔
      ∃ C : ℝ, ∀ x ∈ Ω,
        ∫⁻ y in Ω \ ball x (lam * bdist Ω x),
            ENNReal.ofReal (bdist Ω x) * ENNReal.ofReal (bdist Ω y) *
              edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C :=
  by sorry

/-- **§3.6: (3) holds iff `δ dμ` is a Carleson measure** (unit ball, any `0 < λ < 1`, any
measure `μ`). -/
theorem isCarlesonOn_iff_cond3 [Nontrivial E] {μ : Measure E} {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    IsCarlesonOn (ball (0 : E) 1)
        (μ.withDensity fun y ↦ ENNReal.ofReal (bdist (ball (0 : E) 1) y)) ↔
      ∃ C : ℝ, ∀ x ∈ ball (0 : E) 1,
        ∫⁻ y in ball (0 : E) 1 \ ball x (lam * bdist (ball (0 : E) 1) x),
            ENNReal.ofReal (bdist (ball (0 : E) 1) x) *
              ENNReal.ofReal (bdist (ball (0 : E) 1) y) *
              edist x y ^ (-(finrank ℝ E : ℝ)) ∂μ ≤ ENNReal.ofReal C :=
  by sorry

/-- **Necessity of (2)** (any `Ω`, open or not): if `Δu = μ` weakly on `Ω` with `|u| ≤ M` a.e.,
then `∫₀^{λδ(x)} μ(B(x, t)) t^{1−n} dt ≤ C` for every `x ∈ Ω` (`C = 2M/c(√λ)`). -/
theorem exists_cond2_of_bounded [Nontrivial E] {Ω : Set E} {μ : Measure E}
    (hμ : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ∞) {u : E → ℝ} (hΔ : IsWeakLaplacian Ω u μ)
    {M : ℝ} (hM : ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ M) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ x ∈ Ω,
      ∫⁻ t in Ioo 0 (lam * bdist Ω x), μ (ball x t) * ENNReal.ofReal t ^ (1 - (finrank ℝ E : ℝ)) ≤
        ENNReal.ofReal C := by sorry

end MainGeneral

/-! ### §§4–5: the unit disc -/

section MainDisc

open scoped ComplexConjugate

/-- **Lemma 4.1** (p. 582). The kernel `|1 − z ζ̄|⁻²` defines a bounded integral operator on
`L^p(𝔻)`, `1 < p < ∞`: there is `C` with
`∫_𝔻 (∫_𝔻 |1 − z ζ̄|⁻² F(ζ) dA(ζ))^p dA(z) ≤ C ∫_𝔻 F^p dA` for every measurable `F ≥ 0`. -/
theorem lemma4_1 {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℂ → ℝ≥0∞, AEMeasurable F (volume.restrict disc) →
      ∫⁻ z in disc, (∫⁻ ζ in disc, ENNReal.ofReal (‖1 - z * conj ζ‖⁻¹ ^ 2) * F ζ) ^ p ≤
        ENNReal.ofReal C * ∫⁻ z in disc, F z ^ p := by sorry

/-- **The decomposition `v = ℙ[v] + 𝕂[Δv]`** (p. 582). Let `v ∈ L¹(𝔻)` with `Δv = μ ≥ 0` in the
sense of distributions, `μ` finite on compact subsets of `𝔻` (i.e. `v` is subharmonic).  Then
`∫_𝔻 (1 − |ζ|²)² dμ < ∞`, the integral defining `𝕂[μ](z)` converges absolutely for a.e. `z ∈ 𝔻`,
and `v = ℙ[v] + 𝕂[μ]` a.e. on `𝔻`. -/
theorem disc_decomposition {v : ℂ → ℝ} {μ : Measure ℂ} (hv : IntegrableOn v disc)
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) (hΔ : IsWeakLaplacian disc v μ) :
    ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞ ∧
      (∀ᵐ z ∂(volume.restrict disc), Integrable (discKernel z) (μ.restrict disc)) ∧
        ∀ᵐ z ∂(volume.restrict disc), v z = harmonicProj v z + discSolution μ z := by sorry

/-- **Theorem 4.2** (p. 583). Let `1 < p < ∞`, `λ > 0`, and `μ` a positive Borel measure with
`μ*_λ ∈ L^p(𝔻)`.  Then the integral defining `𝕂[μ](z)` converges absolutely for a.e. `z ∈ 𝔻`,
`𝕂[μ] ∈ L^p(𝔻)`, and `Δ 𝕂[μ] = μ` on `𝔻`. -/
theorem theorem4_2 {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam) {μ : Measure ℂ}
    (hμ : ∫⁻ z in disc, localMaximal disc lam μ z ^ p < ∞) :
    (∀ᵐ z ∂(volume.restrict disc), Integrable (discKernel z) (μ.restrict disc)) ∧
      MemLp (discSolution μ) (ENNReal.ofReal p) (volume.restrict disc) ∧
        IsWeakLaplacian disc (discSolution μ) μ := by sorry

/-- **Lemma 4.3** (p. 584). For `ζ, η ∈ 𝔻`,
`H(ζ, η) = ∫_𝔻 K(z, ζ) K(z, η) dA(z)
  = (16π)⁻¹ {|ζ − η|² log |(ζ − η)/(1 − ζ̄ η)|² + (1 − |ζ|²)(1 − |η|²)}`,
the Green function of the bilaplacian (with `K` normalized by `1/4π`). -/
theorem lemma4_3 {ζ η : ℂ} (hζ : ζ ∈ disc) (hη : η ∈ disc) :
    ∫ z in disc, discKernel z ζ * discKernel z η =
      (16 * Real.pi)⁻¹ *
        (‖ζ - η‖ ^ 2 * Real.log (‖ζ - η‖ ^ 2 / ‖1 - conj ζ * η‖ ^ 2) +
          (1 - ‖ζ‖ ^ 2) * (1 - ‖η‖ ^ 2)) := by sorry

/-- **Theorem 4.4** (p. 585), in the corrected form (README §1). Let `ν` be a positive measure on
`𝔻`, finite on compact subsets of `𝔻`, and `1 ≤ p < ∞`. Write
`(a_λ)`: `z ↦ (1 − |z|)^{−2} ν(D(z, λ(1 − |z|)))` belongs to `L^p(𝔻)`. Then
* `(a_λ)` for some `λ ∈ (0, 1)`, `(a_λ)` for all `λ ∈ (0, 1)`, and (b) "there is `u ∈ L^p(𝔻)`
  with `(1 − |z|²)² Δu = ν`" are equivalent;
* (e) `ν̃ ∈ L^p(𝔻)` implies them, and for `1 < p` they are equivalent to (e) (for `p = 1`,
  (a) ⇏ (e): `theorem4_4_e_one_counterexample`);
* they imply (c): `ν` is a Carleson measure for the Bergman space `L^q_a(𝔻)`,
  `1/p + 1/q = 1`. -/
theorem theorem4_4 {p : ℝ} (hp : 1 ≤ p) {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) :
    List.TFAE
        [∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
            (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞,
         ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
            (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞,
         ∃ u : ℂ → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict disc) ∧
           IsWeakLaplacian disc u
             ((ν.restrict disc).withDensity fun z ↦ (ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2))⁻¹)] ∧
      ((∫⁻ z in disc, berezin ν z ^ p < ∞) →
        ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
          (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞) ∧
      (1 < p →
        ((∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
            (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞) ↔
          ∫⁻ z in disc, berezin ν z ^ p < ∞)) ∧
      ∀ q : ℝ≥0∞, (ENNReal.ofReal p).HolderConjugate q →
        (∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
            (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞) →
          ∃ C : ℝ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f disc →
            ∫⁻ z in disc, ‖f z‖ₑ ∂ν ≤ ENNReal.ofReal C * eLpNorm f q (volume.restrict disc) :=
  by sorry

/-- **(a) ⇏ (e) for `p = 1`** (README §1, `fixed/SOURCE_DIFFERENCES.md` E-02): there is a finite
measure `ν` on `𝔻` satisfying (a) for every `λ`, (b) and (c) with `p = 1` (`q = ∞`), whose
Berezin symbol `ν̃` is not in `L¹(𝔻)`. -/
theorem theorem4_4_e_one_counterexample :
    ∃ ν : Measure ℂ, IsFiniteMeasure ν ∧ ν discᶜ = 0 ∧
      (∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
          ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2) < ∞) ∧
      (∃ u : ℂ → ℝ, MemLp u 1 (volume.restrict disc) ∧
        IsWeakLaplacian disc u
          ((ν.restrict disc).withDensity fun z ↦ (ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2))⁻¹)) ∧
      (∃ C : ℝ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f disc →
        ∫⁻ z in disc, ‖f z‖ₑ ∂ν ≤ ENNReal.ofReal C * eLpNorm f ⊤ (volume.restrict disc)) ∧
      ∫⁻ z in disc, berezin ν z = ∞ := by sorry

/-- **§4.4** (p. 585). For `0 < λ < 1`, `1 ≤ p` and a positive measure `μ` on `𝔻` (finite on
compact subsets of `𝔻`), `μ*_λ ∈ L^p(𝔻)` iff `∑_k 2^{−2k} ∑_{j=1}^{2^k} μ(T_{kj})^p < ∞`. -/
theorem dyadic_iff {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∫⁻ z in disc, localMaximal disc lam μ z ^ p < ∞ ↔
      ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        ∑ j ∈ Finset.Icc 1 (2 ^ k), μ (dyadicRegion k j) ^ p < ∞ := by sorry

/-- **Theorem 5.1, first part** (p. 586). `a` is the zero sequence of a function of `𝒜_p(𝔻)` iff
(6): `∑_k 2^{−2k} ∑_{j=1}^{2^k} n_{kj}^p < ∞`. -/
theorem theorem5_1_A {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) :
    (∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a) ↔ DyadicCondition p a := by sorry

/-- **Theorem 5.1, second part** (p. 586). `a` is the zero sequence of a function of `𝒲_p(𝔻)` iff
(7): `∑_k 2^{−(p+1)k} N_k^p < ∞`. -/
theorem theorem5_1_W {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (ha : ∀ i, a i ∈ disc)
    (hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite) :
    (∃ f : ℂ → ℂ, MemW p f ∧ IsZeroSeqOf f a) ↔ RadialCondition p a := by sorry

/-- **Theorem 5.2** (p. 588). Let `r_n ∈ [0, 1)` be radii with no accumulation point in `[0, 1)`
satisfying (7), and let `θ_n` be independent random variables, uniformly distributed on
`[0, 2π]`. Then almost surely `Z(w) = (r_n e^{iθ_n(w)})_n` is the zero sequence of a function of
`𝒜_p(𝔻)`.  (The paper's "increasing" is not needed.  No `[IsProbabilityMeasure P]` is assumed:
it follows from `hind`.) -/
theorem theorem5_2 {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω')
    {p : ℝ} (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hfin : ∀ s < 1, {n | r n ≤ s}.Finite) (h7 : RadialCondition p (fun n ↦ (r n : ℂ)))
    (θ : ℕ → Ω' → ℝ) (hind : ProbabilityTheory.iIndepFun θ P)
    (hunif : ∀ n, MeasureTheory.pdf.IsUniform (θ n) (Icc 0 (2 * Real.pi)) P) :
    ∀ᵐ w ∂P, ∃ f : ℂ → ℂ, MemA p f ∧
      IsZeroSeqOf f (fun n ↦ (r n : ℂ) * Complex.exp (θ n w * Complex.I)) := by sorry

/-- **Theorem 5.3** (p. 589). Every subsequence of a zero sequence of `ℬ_p(𝔻)` is a zero sequence
of `ℬ_p(𝔻)`. (For `p = 1` the paper's Schur argument fails; the proof uses `ℬ_1 = 𝒜_1` and
Theorem 5.1, NOTEBOOK E-08.) -/
theorem theorem5_3 {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (s : Set ι) :
    (∃ f : ℂ → ℂ, MemB p f ∧ IsZeroSeqOf f a) →
      ∃ g : ℂ → ℂ, MemB p g ∧ IsZeroSeqOf g (fun i : s ↦ a i) := by sorry

/-- **(7) is the necessary and sufficient condition on the radii for `𝒜_p`** (p. 588): there are
points `a_n` with `|a_n| = r_n` forming the zero sequence of some `f ∈ 𝒜_p(𝔻)` iff the radii
satisfy (7). -/
theorem radialCondition_iff_exists_memA {p : ℝ} (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n)
    (hr1 : ∀ n, r n < 1) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite) :
    RadialCondition p (fun n ↦ (r n : ℂ)) ↔
      ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ = r n) ∧ ∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a := by sorry

/-- **(7) is the necessary and sufficient condition on the radii for `ℬ_p`** (p. 588). -/
theorem radialCondition_iff_exists_memB {p : ℝ} (hp : 1 ≤ p) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n)
    (hr1 : ∀ n, r n < 1) (hfin : ∀ s < 1, {n | r n ≤ s}.Finite) :
    RadialCondition p (fun n ↦ (r n : ℂ)) ↔
      ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ = r n) ∧ ∃ f : ℂ → ℂ, MemB p f ∧ IsZeroSeqOf f a := by sorry

/-- **Subsequences of zero sequences of `𝒜_p`** (p. 589, "it is also clear that a subsequence of a
zero sequence of `𝒜_p(𝔻)` is also a zero sequence of `𝒜_p(𝔻)`"). -/
theorem zeroSeq_A_subtype {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a : ι → ℂ) (s : Set ι) :
    (∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a) →
      ∃ g : ℂ → ℂ, MemA p g ∧ IsZeroSeqOf g (fun i : s ↦ a i) := by sorry

/-- **Hyperbolic stability of the zero sequences of `𝒜_p`** (p. 589): if `(a_n)` is a zero
sequence of `𝒜_p(𝔻)`, `b_n ∈ 𝔻` and `|(a_n − b_n)/(1 − ā_n b_n)| < δ < 1` for all `n`, then
`(b_n)` is a zero sequence of `𝒜_p(𝔻)`. (`b_n ∈ 𝔻` is needed: with `b_n = 1/ā_n` the Lean
quotient is `0`.) -/
theorem zeroSeq_A_hyperbolic {ι : Type*} {p : ℝ} (hp : 1 ≤ p) {δ : ℝ} (hδ : δ < 1)
    (a b : ι → ℂ) (hb : ∀ i, b i ∈ disc) (hab : ∀ i, ‖(a i - b i) / (1 - conj (a i) * b i)‖ < δ) :
    (∃ f : ℂ → ℂ, MemA p f ∧ IsZeroSeqOf f a) → ∃ g : ℂ → ℂ, MemA p g ∧ IsZeroSeqOf g b := by sorry

end MainDisc
