# Formalization notebook

**Source:** J. Bruna and J. Ortega-Cerdà, *On `L^p`-solutions of the Laplace equation and zeros of holomorphic
functions*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **24** (1997), no. 3, 571–591 (MR1612330). Page numbers are the
journal's.

This notebook records what we noticed in the source while formalizing it: mistakes, gaps, clarifications,
simplifications and deliberate divergences.

**Status (2026-11-26).** The formalization is complete for the scope of `blueprint/README.md` §1. What is not
formalized is listed in the section "Not formalized".
- *Review and freeze.* Nine independent referee reports reviewed the blueprint (`blueprint/M00_*.md` …
  `blueprint/M17_*.md`): `reviews/rv1`–`rv8`, one per group of modules, and the reconciliation `rv9`. The fix
  passes applied their findings to the blueprint and the scaffold. The statements were then frozen (git tag
  `scaffold-reviewed`, `scripts/check_statements.py`).
- *Proofs.* The Lean library `BrunaOrtegaCerda` has no `sorry`. Every declaration named below is proved, so the formal
  proofs confirm the corrected statements of the entries that have a Lean name.
- *Comparator.* The 33 main results (`comparator/statements.lean`) are checked by `lake comparator` against the
  self-contained statement file `BrOCChallenge.lean`. The statements are the same, the only axioms are `propext`,
  `Quot.sound` and `Classical.choice`, and the Lean kernel accepts the solution (`comparator/README.md`).
- *December 2026.* Port to Lean v4.37.0-rc2 (note at the end of the log), and Theorem 3.5 for bounded `C²` domains
  (N-104, blueprint M18), which was listed as open before: two new main theorems.
- *Statement changes after the freeze.* The "Log of issues found during the Lean implementation" at the end (I-01–I-08)
  records every change. All of them are to helper lemmas, and all are approved (`APPROVED` in
  `scripts/check_statements.py`):
  - one helper was false as parsed, because of a Lean-precedence slip in the scaffold, not an error of the paper
    (I-01);
  - an unused hypothesis and an unnecessary one were dropped (I-02, I-03);
  - the final quality pass dropped unused instance arguments from four helpers (I-04, I-05, I-07) and removed a
    helper that restated a Mathlib lemma (I-06);
  - the helpers for Carleson measures on the ball were generalized to domains (I-08).

  No main statement changed. The implementation phase added no entry about the paper: the I-entries concern the
  formalization only.

**Verification.** The printed paper is authoritative: the Numdam scan `literature/ASNSP_1997_4_24_3_571_0.pdf`
(22 PDF pages, PDF page 1 is the Numdam cover, **PDF page N = journal page 569 + N**). Its OCR layer loses every
formula, so every claim about what the paper prints was checked against renders of the PDF pages. Quotations are taken
from the authors' AMS-TeX file `literature/brunadef2.tex` (1195 lines). A page-by-page comparison
(`fixed/SOURCE_DIFFERENCES.md`) found that the print is this TeX file after copy-editing, with two mathematical
differences (B-01, B-02, both TeX slips) and four citation differences (B-03–B-06); they are listed in the section
"Differences between the TeX file and the printed version". Every other entry is present in **both** versions. The
compiler of this notebook re-checked every E and T entry on the renders of PDF pp. 2–22 (2026-11-26; unbalanced
parentheses on 220 dpi crops).

**Entry types:**
- **E**: erratum (false as printed);
- **G**: gap, missing hypothesis or implicit step;
- **T**: typo or notational slip;
- **S**: simplification or strengthening (the paper is right; the formalization takes a shorter or more general route);
- **D**: formalization divergence (section "Formalization divergences").

**How to read an entry.**
- *Printed*: what the paper says, quoted from the TeX (= print), with the TeX line numbers.
- *Correct*: the correction or the missing argument. *Why*: the justification (a counterexample for E).
- *Status*: who checked it.
  - `E-xx`, `B-xx`: item of `fixed/SOURCE_DIFFERENCES.md` (§4: errors present in both versions; §2: differences
    between print and TeX).
  - `Mxx Nk-y` (or `Mxx` item `y`): the NOTEBOOK candidate of the blueprint module `blueprint/Mxx_*.md`, whose author
    checked the render.
  - `rvN` (`rvN Fk`): the referee report `reviews/rvN_*.md` (finding `Fk`), which re-checked the item against the
    render. Where a reviewer confirmed, rejected, reworded or reclassified a candidate, the reviewer's verdict is the
    one recorded here.
  - "render": re-checked by the compiler of this notebook on the PDF render.
  - "Added while compiling": found while compiling this notebook, checked against the TeX and the render, but not by
    a referee.
- *Lean*: the declaration(s) that formalize the corrected form, all proved (no `sorry`). The names were frozen at
  `scaffold-reviewed`, and only the approved changes I-01–I-08 were made afterwards. "—" when there is nothing to
  formalize.
- *TeX*: the minimal change to `literature/brunadef2.tex` for the corrected version. The file is AMS-TeX
  (`amsppt`: `\Bbb`, `\Cal`, `\proclaim`, `\roster`, `\cite{}`), and the replacements use that syntax. **Line numbers
  refer to the unmodified file.** Old strings are copied verbatim (`old` → `new`; inside an inline string, `\n` marks
  a line break of the TeX file); a line range is changed by exactly one entry, and entries touching the same lines say
  "see N-xx". Every old string was checked by script to occur at the stated lines. For structural changes the entry gives the
  replacement text. "none" means that the printed text is correct.

**Numbering.** N-01–N-83 follow the order of the paper (§1, §2, §3.1–3.6, §4, §4.1–4.4, §5, §5.1–5.3, references).
The formalization divergences continue with N-84–N-104. Refuted or withdrawn candidates are R-xx. The aliases of each
entry (its `E-xx`, `Nk-y`, review findings) are listed in its *Status*; duplicates across modules and reviews are
merged into one entry.

---

## Main errata at a glance

| Entry | Place | What |
|---|---|---|
| N-38, N-78 (E) | (4), p. 582; §5.3, p. 589 | The constant `1/2π` of the kernel `K` must be `1/4π` (standard Laplacian): with `1/2π`, `ℙ[v] + 𝕂[Δv] ≠ v` (`v = \|z\|²` at `0` gives `−1/2`) and Lemma 4.3 fails (`H = 4G`). The same `1/2π → 1/4π` in the two §5.3 displays, and the identity `Q[u] = ℙ[u] + ∫…dμ` lacks its constant `1/4π` altogether. |
| N-54 (E) | Theorem 4.4, p. 585 | False as printed. (d) fails for `ν = dA` (`T_ν = π·Id`, not compact, while (a), (b), (c), (e) hold). (a) ⇒ (e) fails at `p = 1` (`‖ν̃‖₁ ≃ ∫(1 + log(1/(1−\|w\|)))dν`, while (a) at `p = 1` is `ν(𝔻) < ∞`). (e) ⇒ (a) holds for all `p`. |
| N-50 (E) | §4.2, p. 584 | `H(ζ,η) ≃ (1−\|ζ\|²)(1−\|η\|²)²/\|1−ζ̄η\|²` misses a square (`ζ = η = r → 1`); the next display uses the correct, symmetric form. |
| N-65 (E) | Proof of Theorem 5.1, p. 587 | Jensen's comparison `N(r)(1−r) ≃ ∫₀^r log(r/\|ζ\|) dμ` fails in **both** directions; only the one-sided bound `N(r) log(R/r) ≤ ∫_{\|ζ\|<R} log(R/\|ζ\|) dμ`, `R > r`, holds, and it suffices. |
| N-32 (E) | Proof of Theorem 3.4, p. 580 | Wrong weight in the Taylor remainder: `t` must be `δ(x) − t`. Harmless (Hardy works with both). |
| N-26 (G) | §3.5, p. 579 | The cut-off `Φ((x−y)/(τδ(x)))` needs two derivatives of `δ`, which is only Lipschitz (it is not `C¹` across the medial axis, even for an ellipse): `ΔK(μ) = μ + R(μ)` with `R(μ)` a function is unjustified. Repaired with a regularized distance, or (Lean) with the cut-off at `τδ(y)`. |
| N-13 (E) | Proof of Lemma 3.2, p. 575 | The "equals" misses the boundary term `ε^{2−n}μ(B̄(x,ε))`, and `dμ̃(x,t)` should be `dμ̃(y,t)`. Harmless. |
| N-17 (G) | Covering argument of §3.2, p. 576 | Lemma 3.2 applied at the centre `x` with `ε = τδ(x)` does not give the printed bound: the radii `τδ(x')`, `5τδ(x')` at the integration point `x'` do not match. Fixed with two parameters (`σ = λ/8`, `τ = λ/16`). |
| N-81 (E) | Proof of Theorem 5.3, p. 589 | "Schur's lemma can be applied as well" fails at `p = 1` (the Berezin-type kernel is not bounded on `L¹`). Theorem 5.3 for `p = 1` holds by `ℬ₁ = 𝒜₁` and Theorem 5.1. |
| N-69 (G) | Proof of Theorem 5.1, p. 587 | The sufficiency of (7) "by Hardy's and Hölder's inequalities" fails at `p = 1` (Hardy's inequality fails). For `p = 1`, (7) = (6) and the first part of the theorem applies. |
| N-34 (E) | §3.6, p. 581 | For `n = 2`, `\|G_Ω(x,y)\| ∼ log(λδ(x)/\|x−y\|)` fails near `\|x−y\| = λδ(x)` (left side `≍ 1`, right side `→ 0`); read `1 + log`. Harmless. |
| N-74 (E) | Proof of Theorem 5.2, p. 588 | The moment bound `E(n_{kj}^p) ≲ Σ_{l=1}^p (2^{−k}N_k)^l` is meaningless for real `p`; the triple sum has a wrong exponent and the last `≲` misses a `+1`. Replaced by `E(n^p) ≤ C_p(1 + m^p)`. |
| N-02 (G) | §2, pp. 572–573 | The Liouville-type claims ("`h ≡ 0`", "`u ≤ 0`", uniqueness, "no subharmonic functions in `L^p(ℝ²)`") need `p < ∞`, although §1 announces `1 ≤ p ≤ ∞`; the constants are counterexamples at `p = ∞`. The final characterization survives at `p = ∞`. |

The only E entry not in the table, N-14 (`≃` should be `≲` in the proof of Lemma 3.2), is a harmless proof-level
error. The T entries include an undefined variable in the Berezin symbol (N-53), the wrong centre `D(2, ·)` (N-42), the
garbled set `E_w` (N-44), `Δμ = μ` for `Δu = μ` (N-08) and the inconsistent sign of `c₂` (N-03). Two slips are in the
TeX file only and are right in print (B-01 `K(μ)` for `R(μ)`, B-02 `\Bbb B_p`).

---

## 1. Introduction (pp. 571–572)

No entry of its own. The announcement "`for $1\le p\le\infty$`" (l. 26; also l. 63 and l. 192) is discussed in N-02,
and "a bounded `$\Cal C^\infty$` domain" (l. 49) in N-86 (D).

---

## 2. Subharmonic functions in `L^p(ℝⁿ)` (pp. 572–574)

### N-01 (T) — p. 572, l. 95: the dangling citation `[Hay]`
- **Printed** (l. 94–95): "`For general facts on subharmonic functions that we will use, see for instance \cite{Hay}.`"
- **Correct:** the reference list has no `[Hay]`. The intended entry is `[HK]` (Hayman–Kennedy, *Subharmonic
  functions*, l. 1139–1140), which is otherwise never cited.
- **Status:** E-24 (certain; formerly E-09); M11 N11-8; rv4 (render of pp. 590–591: no `[Hay]`, `[HK]` listed); render p. 572.
- **Lean:** —
- **TeX:** l. 95: `see for instance \cite{Hay}.` → `see for instance \cite{HK}.`

### N-02 (G) — pp. 572–573, l. 97–137: the Liouville-type claims of §2 need `p < ∞`
- **Printed** (l. 97–103): "`First note that if $h$ is harmonic in $L^p(\Bbb R^n)$, the mean-value property implies
  that $h\equiv 0$. Hence any subharmonic function $u$ in $L^p(\Bbb R^n)$ is completely determined by its laplacian
  … The sub-mean value property implies that any such $u$ is non-positive`". The paper announces
  "`for $1\le p\le\infty$`" in §1 (l. 26) and "`$1\le p\le\infty$`" in §3 (l. 192).
- **Correct:** these steps hold for `1 ≤ p < ∞`. At `p = ∞` the following claims fail, with the **constants** as
  counterexamples:
  - "`h` harmonic in `L^p` ⇒ `h ≡ 0`": `h ≡ 1`;
  - "any such `u` is non-positive": `u ≡ 1` (harmonic, hence subharmonic);
  - "completely determined by its laplacian" and "exactly those Newtonian potentials": `u ≡ −1` has `Δu = 0`, but
    the Newtonian potential of `0` is `0`;
  - "no non-zero subharmonic functions in `L^p(ℝ²)`": `u ≡ −1`.
- **What survives at `p = ∞`** (rv4 F5): the conclusion of §2 ("the question only makes sense for `n > 2` and is
  equivalent to `T₂μ ∈ L^p`", announced in §1 for `1 ≤ p ≤ ∞`), the exponent claim (trivially) and the converse
  (`T₂μ ∈ L^∞` ⇒ `c_n T₂μ` solves `Δu = μ`). A bounded subharmonic `u` with `Δu = μ` exists iff `μ = 0` (`n = 2`),
  iff `T₂μ` is bounded (`n ≥ 3`). The assumption `p < ∞` is needed by the paper's *argument* (`h_R → 0`), not by
  these conclusions.
- **Status:** M11 N11-1 (merges M02 N2-3); rv1 F3 (the first counterexample proposed in N2-3, `max(Γ, −1)`, was wrong,
  R-03); rv4 F5 (the wording "every claim fails at `p = ∞`" was too strong, R-07); render pp. 571–574.
- **Lean:** claims 1–5 use `p : ℝ` with `MemLp u (ENNReal.ofReal p)`, which excludes `p = ∞`: `harmonic_Lp_eq_zero`,
  `weakHarmonic_Lp_ae_eq_zero`, `subharmonic_Lp_unique`, `subharmonic_Lp_nonpos`, `subharmonic_Lp_plane`,
  `IsWeakLaplacian.ae_eq_zero_of_memLp`. The `p = ∞` case of the conclusion: `exists_subharmonic_Linfty_iff`,
  `exists_subharmonic_Linfty_iff_of_eq_two`.
- **TeX:**
  - l. 97: `First note that if $h$ is harmonic in $L^p(\Bbb` → `First note that if $1\le p<\infty$ and $h$ is
    harmonic in $L^p(\Bbb`
  - l. 136–137: `R^n)$. We use the notation` → `R^n)$. (For $p=\infty$ the first steps above fail, since the
    constants are bounded and harmonic, but the conclusion remains true: a bounded subharmonic function $u$ with
    $\Delta u=\mu$ exists if and only if $\mu=0$ when $n=2$, and if and only if $T_2\mu$ is bounded when $n>2$.)
    We use the notation`

### N-03 (T) — p. 572, l. 110–115, and p. 578, l. 397–402: the sign of `c₂` is used inconsistently
- **Printed:** §2 (l. 110–113) defines `G_R = c_n{|x−y|^{2−n} − R^{n−2}|y|^{2−n}|x−y'|^{2−n}}` (`n > 2`) and
  `G_R = c_2\log\frac{|x-y'|\,|y|}{R|x-y|}` (`n = 2`), with `u = h_R + ∫ G_R dμ` and `u ≤ h_R` (l. 105, 115). §3.4
  (l. 397–402): "`$G(x,y)=c_n |x-y|^{2-n}$ if $n\ge 3$, $G(x,y)=c_2\log |x-y|$ in $\Bbb R^2$, so that
  $$\Phi(x)=\int_{\Omega}G(x,y)\Delta\Phi (y)\,dA(y).$$`". The constants are never given.
- **Correct:** for `|x|, |y| < R` both brackets of `G_R` are `≥ 0`, so `G_R ≤ 0` forces `c_n = −1/((n−2)σ_n) < 0`
  and `c₂ = −1/(2π)`. §3.4 forces `c₂ = +1/(2π)` (and the same `c_n < 0`). So only `c₂` clashes; for `n ≥ 3` the
  two uses agree. §3.3 (l. 315) uses the positive Green function `G_r` of the ball, which is consistent on its own.
- **Status:** E-19 (certain, harmless); M01 N1-1; M11 N11-4 (parts 1–2); M08 item 4; M10 N10-6; rv1 (pp. 572–573,
  578), rv4 (both brackets `≥ 0`), rv8 (p. 578), rv6; render pp. 572, 578.
- **Lean:** the formalization fixes one convention, `fundSol` (`ΔΓ = δ₀`; `Γ = (2π)⁻¹ log‖x‖` for `n = 2`), and
  writes `−u = newtonConst · T₂μ` with `newtonConst = 1/((n−2)σ_n) > 0` (`subharmonic_Lp_ae_eq_integral_fundSol`).
  See N-89 (D).
- **TeX:**
  - l. 115: `with $y'=yR^2|y|^{-2}$.` → `with $y'=yR^2|y|^{-2}$, $c_n=-1/((n-2)\sigma_n)$ and $c_2=-1/(2\pi)$,
    $\sigma_n$ the area of the unit sphere, so that $G_R\le0$.`
  - l. 399: `$G(x,y)=c_2\log |x-y|$ in $\Bbb R^2$,` → `$G(x,y)=\frac{1}{2\pi}\log |x-y|$ in $\Bbb R^2$,`
  - l. 463 (`c_2\log (x-y)`): see N-28.

### N-04 (G) — p. 573, l. 124–130: "exactly those Newtonian potentials" — the converse is not argued
- **Printed:** "`there are no non-zero subharmonic functions in $L^p(\Bbb R^2)$ and that for $n>2$ they are exactly
  those Newtonian potentials $$u(x)=c_n\int_{\Bbb R^n}|x-y|^{2-n}\,d\mu (y)$$ belonging to $L^p(\Bbb R^n)$.`"
- **Correct:** the argument shows only that every subharmonic `L^p` function is such a potential. The converse — a
  Newtonian potential in `L^p` is subharmonic with laplacian `μ` — needs:
  - σ-finiteness (indeed local finiteness) of `μ`, from `T₂μ(x₀) < ∞` at one point
    (`μ(B(x₀, R)) ≤ R^{n−2} T₂μ(x₀)`);
  - integrability of `T₂μ · |ΔΦ|`, from `T₂μ ∈ L^p ⊂ L¹_loc`;
  - Fubini with the representation formula `Φ = Γ * ΔΦ`.
- **Status:** M11 N11-5; rv4 (all three ingredients confirmed; the σ-finiteness from `T₂μ(x₀) < ∞` verified, rv4
  §1.4).
- **Lean:** `subharmonic_Lp_of_rieszPotential`, `measure_lt_top_of_rieszPotential_lt_top`, used for
  `exists_subharmonic_Lp_iff`.
- **TeX:** l. 130: `belonging to $L^p(\Bbb R^n)$.` → `belonging to $L^p(\Bbb R^n)$. (Conversely, such a potential
  is subharmonic with $\Delta u=\mu$: being finite at some point, it forces $\mu$ to be locally finite, and Fubini's
  theorem with $\Phi=c_n\int|\cdot-y|^{2-n}\Delta\Phi(y)\,dA(y)$, $\Phi$ a test function, gives
  $\int u\Delta\Phi=\int\Phi\,d\mu$.)`

### N-05 (T) — p. 573, l. 143–148: `c_n` denotes another constant in the display of `μ*_α`
- **Printed:** "`$$\mu_{\alpha}^*(x)=\sup_{t>0}\frac{\mu(B(x,t))}{|B(x,t)|^{1-\frac{\alpha}{n}}}=
  c_n\sup_{t>0}t^{\alpha-n}\mu(B(x,t)).$$ Note that $\mu_{\alpha}^*$ is pointwise dominated by $T_{\alpha}\mu$.`"
- **Correct:** here `c_n = |B(0,1)|^{α/n−1}`, which depends on `α` and is unrelated to the Newtonian constant `c_n`
  of l. 111 and l. 128. With this constant, `μ*_α ≤ |B(0,1)|^{α/n−1} T_α μ`; "dominated" holds up to that constant,
  which exceeds `1` in high dimension (added while compiling: `|B(0,1)| → 0` as `n → ∞`). Harmless.
- **Status:** M04 item 3; M11 N11-4 (part 3); rv2, rv4 (both checked on the render of p. 573); render p. 573.
- **Lean:** `fracMaximal` is the second form without the constant, and `fracMaximal_le_rieszPotential` holds with
  constant `1`.
- **TeX:**
  - l. 145: `c_n\sup_{t>0}t^{\alpha-n}\mu(B(x,t)).` → `|B(0,1)|^{\frac{\alpha}{n}-1}\sup_{t>0}t^{\alpha-n}\mu(B(x,t)).`
  - l. 148: `Note that $\mu_{\alpha}^*$ is pointwise dominated by $T_{\alpha}\mu$.` → `Note that
    $\mu_{\alpha}^*\le|B(0,1)|^{\frac{\alpha}{n}-1}T_{\alpha}\mu$ pointwise.`

### N-06 (S) — Theorem 2.1, p. 573, l. 153–157: `n > 2` is not needed; any positive Borel measure
- **Printed:** "`Let $\mu$ be a positive measure in $\Bbb R^n$, $n>2$, $1<p<\infty$ and $\alpha$ such that
  $0<\alpha<n$.`"
- **Correct:** the proof uses only `0 < α < n` (`T_αμ = (n−α)∫_{Γ(x)} t^{−n} dμ̃` needs `α < n`;
  `μ̃(Q(B)) ≃ μ(B)|B|^{α/n}` needs `α > 0`), so the theorem holds in every dimension `n ≥ 1`. The hypothesis comes
  from the context (`α = 2`). No local finiteness is needed either: if `μ(B) = ∞` for some ball, then `μ*_α ≡ ∞` and
  `T_αμ ≥ μ*_α`, so both sides fail; otherwise `μ` is σ-finite.
- **Status:** M04 items 1–2; rv2.
- **Lean:** `theorem2_1` (no dimension hypothesis beyond `0 < α < n`, no finiteness hypothesis on `μ`).
- **TeX:** l. 154: `$\Bbb R^n$, $n>2$, $1<p<\infty$` → `$\Bbb R^n$, $1<p<\infty$` (optional).

### N-07 (G) — Theorem 2.1, p. 574, l. 177–181: `C(μ̃) ∼ μ*_α`: centred versus uncentred
- **Printed:** "`In our case $\tilde\mu (Q(B))\simeq \mu(B)|B|^{\alpha/n}$, whence $C(\tilde\mu)(x)\sim
  \mu_{\alpha}^*(x)$.`"
- **Correct:** `C(μ̃)` is an uncentred supremum over balls `B ∋ x` and `μ*_α` a centred one. The step needs
  `B ⊂ B(x, 2r)` for a ball `B` of radius `r` containing `x`; explicitly
  `C(μ̃)(x) ≤ 2^{n−α}/(α|B(0,1)|) · sup_t t^{α−n}μ(B(x,t))` (with `Q(B) = B × (0, r]`,
  `∫₀^r t^{α−1}dt = r^α/α`). Only this
  direction is used: the other half of the theorem is the trivial `μ*_α ≲ T_αμ`.
- **Status:** M04 item 4; rv2.
- **Lean:** `carlesonFn_rieszLift_le` (with tents, `tent_ball_subset`; see N-91).
- **TeX:** l. 179–181: `In our case $\tilde\mu (Q(B))\simeq \mu(B)|B|^{\alpha/n}$,\nwhence\n$C(\tilde\mu)(x)\sim
  \mu_{\alpha}^*(x)$.\qed` → `In our case $\tilde\mu (Q(B))\simeq \mu(B)|B|^{\alpha/n}$, and a ball $B$ of radius
  $r$ containing $x$ lies in $B(x,2r)$, whence $C(\tilde\mu)(x)\lesssim \mu_{\alpha}^*(x)$; together with
  $\mu_{\alpha}^*\lesssim T_{\alpha}\mu$ this proves the theorem.\qed`

---

## 3. Subharmonic functions in `L^p(Ω)`: statement (p. 574)

### N-08 (T) — p. 574, l. 190: "`Δμ = μ`"
- **Printed** (l. 188–190): "`such that the Poisson equation $$\Delta \mu=\mu$$`".
- **Correct:** `Δu = μ`.
- **Status:** E-05 (certain); M09 item 9; rv8 (render p. 574); render p. 574.
- **Lean:** `theorem3_1` (`IsWeakLaplacian Ω u μ`).
- **TeX:** l. 190: `\Delta \mu=\mu` → `\Delta u=\mu`.

The formal statement of Theorem 3.1 (distributional `Δu = μ`, local finiteness, "for some/for every `λ`") is
N-84, N-85, N-93 (D).

---

## 3.2 (b) ⇒ (c), the case `p = 1`, Lemma 3.2 and (c) ⇒ (b) (pp. 575–576)

### N-09 (S) — p. 575, l. 227–236: the case `p = 1` with explicit constants
- **Printed:** "`An application of Fubini's theorem shows that up to constants the integral in (d) is the $L^1$-norm
  of $T_{\lambda}\mu$, using that $\delta(x)\simeq\delta(y)$ whenever $|x-y|\le \lambda \delta(x)$.`"
- **Correct (explicit):**
  - `(σ_n/2)(λ/(1+λ))² ∫δ² dμ ≤ ∫_Ω T_λμ ≤ (σ_n/2)(λ/(1−λ))² ∫δ² dμ`;
  - `(λ(1+2λ)/(1+λ))^{2−n} (λ/(1+λ))ⁿ |B(0,1)| ∫δ² dμ ≤ ∫_Ω μ*_λ`.

  They follow from `B(y, λ/(1+λ)·δ(y)) ⊂ {x : |x−y| < λδ(x)} ⊂ B(y, λ/(1−λ)·δ(y))` and
  `∫_{B(y,R)}|x−y|^{2−n}dx = (σ_n/2)R²`. Only the upper bound uses `λ < 1`.
- **Status:** M06 §8.4; rv2 (inequalities confirmed; the justification first proposed for the role of `λ < 1` was
  rejected, R-02).
- **Lean:** `section32_one` (via `lintegral_lintegral_ball_swap`, `setOf_dist_lt_subset_ball`).
- **TeX:** none.

### N-10 (T) — p. 575, l. 233: an unbalanced parenthesis
- **Printed:** "`\mu_\lambda^*(x)\gtrsim \mu(B(x,\lambda\delta(x)) \delta(x)^{2-n}.`" (also in print, 220 dpi crop).
- **Correct:** `μ*_λ(x) ≥ μ(B(x, λδ(x))) (λδ(x))^{2−n} ≥ μ(B(x, λδ(x))) δ(x)^{2−n}`; the constant is `1`, since
  `λ^{2−n} ≥ 1`.
- **Status:** E-23 (certain); M06 §8.5; rv2; render p. 575.
- **Lean:** `measure_ball_mul_le_localMaximal`.
- **TeX:** l. 233: `\mu_\lambda^*(x)\gtrsim \mu(B(x,\lambda\delta(x))` → `\mu_\lambda^*(x)\ge
  \mu(B(x,\lambda\delta(x)))`. (Apply at l. 233 only: the old string also occurs inside l. 524.)

### N-11 (S) — Lemma 3.2, p. 575, l. 241–242: the hypothesis "`μ` on `B(0, 8ε)`" is not needed
- **Printed:** "`For a positive measure $\mu$ on $B(0,8\varepsilon)$ and $1<p<\infty$`".
- **Correct:** the left side of (1) only involves `μ|_{B(0,2ε)}` (`|x| < ε`, `|x−y| ≤ ε` ⇒ `|y| < 2ε`), and the right
  side is monotone in `μ`. So (1) holds for every positive measure, every centre and every dimension. The radius `8ε`
  only serves to keep `μ` inside `Ω` in §3.2 (N-19).
- **Status:** M04 item 6; rv2.
- **Lean:** `lemma3_2` (no support, sign or dimension hypothesis; arbitrary centre `a`).
- **TeX:** none (the replacement of N-17 keeps the hypothesis and restricts `μ`).

### N-12 (T) — p. 575, l. 245–246 (and §§3.3–3.5): `dA` is Lebesgue measure in `ℝⁿ`
- **Printed:** (1) integrates `dA(x)` over `B(0,ε) ⊂ ℝⁿ`; `dA` is never defined (in §4 it is area measure on the
  disc).
- **Correct:** `dA` is Lebesgue measure in `ℝⁿ` in §3. Harmless.
- **Status:** M04 item 10; rv2; render p. 575.
- **Lean:** `volume` (README §2.1).
- **TeX:** l. 206: `$B(x,r)$ being the ball of radius $r$ centered at $x$.` → `$B(x,r)$ being the ball of radius
  $r$ centered at $x$, and $dA$ denoting Lebesgue measure in $\Bbb R^n$.`

### N-13 (E) — proof of Lemma 3.2, p. 575, l. 252–263: the "equals" misses a boundary term
- **Printed:** "`The inner integral of the left-hand side equals $$(n-2)\int^{\varepsilon}_0
  t^{1-n}\mu(B(x,t))\,dt.$$ We consider … $d\tilde\mu(x,t)=\1_{B(0,2\varepsilon)}(x)\,d\mu(x)\otimes
  \1_{(0,\varepsilon)}(t)t\,dt$, so that the previous integral equals $$\int_{\Gamma(x)}t^{-n}d\tilde\mu(x,t)
  =A(\tilde\mu)(x),\quad x\in B(0,\varepsilon).$$`"
- **Correct:**
  - `∫_{|x−y|≤ε} |x−y|^{2−n} dμ(y) = (n−2)∫₀^ε t^{1−n}μ(B(x,t)) dt + ε^{2−n}μ(B̄(x,ε))`: the boundary term is
    missing.
  - `dμ̃(x,t)` should be `dμ̃(y,t)` (`x` is the vertex of the cone).
  - "The previous integral" is `∫₀^ε t^{1−n}μ(B(x,t)) dt`, and for `|x| < ε` it does equal `∫_{Γ(x)} t^{−n} dμ̃`
    (`B(x,t) ⊂ B(0,2ε)` for `t < ε`, so the cut-off `1_{B(0,2ε)}` does not matter). The factor `n − 2` stands
    outside it and is harmless for "LHS of (1) `≲ ‖A(μ̃)‖_p^p`".
  - The boundary term is absorbed: `ε^{2−n}μ(B̄(x,ε)) ≤ 2^{n−2} sup_{r≤5ε} μ(B(x,r)) r^{2−n}` (take `r = 2ε`).
- **Why:** `|x−y|^{2−n} = ε^{2−n} + (n−2)∫_{|x−y|}^ε t^{1−n}dt` for `|x−y| ≤ ε`; integrate in `μ`. For `n = 2` the
  printed right side is `0` while the left side is `μ(B̄(x,ε))`.
- **Status:** E-16 (certain), with the rewording of rv2 F9 (`SOURCE_DIFFERENCES` still says that the factor `n − 2`
  is missing from the identification; rv2 rejects that reading, R-08); M04 item 5; render p. 575.
- **Lean:** `lintegral_closedBall_le_coneIntegral` (an inequality, all `n`), `boundary_le_truncMaximal`.
- **TeX:**
  - l. 255: `(n-2)\int^{\varepsilon}_0 t^{1-n}\mu(B(x,t))\,dt.` →
    `(n-2)\int^{\varepsilon}_0 t^{1-n}\mu(B(x,t))\,dt+\varepsilon^{2-n}\mu(\bar B(x,\varepsilon)).`
  - l. 256–257: `$$\nWe consider in the half-space` → `$$\nThe last term is at most
    $2^{n-2}\sup_{r\le 5\varepsilon}\mu(B(x,r))r^{2-n}$ (take $r=2\varepsilon$), so its contribution to the
    left-hand side of (1) is bounded by the right-hand side. We consider in the half-space`
  - l. 260: `so that the previous integral equals` → `so that $\int^{\varepsilon}_0 t^{1-n}\mu(B(x,t))\,dt$ equals`
  - l. 262: `\int_{\Gamma(x)}t^{-n}d\tilde\mu(x,t)=A(\tilde\mu)(x)` → `\int_{\Gamma(x)}t^{-n}d\tilde\mu(y,t)=A(\tilde\mu)(x)`

### N-14 (E) — proof of Lemma 3.2, p. 575, l. 267–270: "`≃`" should be "`≲`"
- **Printed:** "`Now, for $|x|\le 3\varepsilon$ $$C(\tilde \mu)(x)\simeq\sup_{r\le
  5\varepsilon}\frac{\mu(B(x,r))}{r^{n-2}},$$`"
- **Correct:** only `≲` holds, and only `≲` is used.
- **Why:** `μ = δ_{x₀}` with `|x₀| = 5ε/2` (allowed: `μ` lives on `B(0, 8ε)`). The cut-off `1_{B(0,2ε)}` kills `x₀`,
  so `μ̃ = 0` and `C(μ̃) ≡ 0`, while at `x = x₀` (`|x₀| ≤ 3ε`) the supremum is `≥ r^{2−n} > 0`. Harmless.
- **Status:** M04 item 8; rv2 (counterexample valid under the paper's hypothesis); render p. 575.
- **Lean:** `carlesonFn_localLift_le` (constant `5ⁿ/|B(0,1)|`).
- **TeX:** l. 269: `C(\tilde \mu)(x)\simeq\sup_{r\le 5\varepsilon}` → `C(\tilde \mu)(x)\lesssim\sup_{r\le 5\varepsilon}`

### N-15 (S) — proof of Lemma 3.2, p. 575, l. 271–281: the tail estimate is unnecessary
- **Printed:** "`For $|x|>3\varepsilon$, $$C(\tilde\mu)(x)\lesssim\frac{\mu(B(0,2\varepsilon))\varepsilon^2}{|x|^n}$$
  and hence … \lesssim \varepsilon^{n-p(n-2)}\mu(B(0,2\varepsilon))^p,$$`".
- **Correct:** `μ̃` lives on `B(0,2ε) × (0,ε)`, inside the tent over `B(0,3ε)`; for a measure `ν` living on the tent
  over `U`, `‖A(ν)‖_{L^p(ℝⁿ)} ≲ ‖C(ν)‖_{L^p(U)}` (the nontangential maximal function of `F·1_{tent(U)}` vanishes off
  `U`). So `C(μ̃)` is never needed off `B(0,3ε)`. This explains the radii `2ε`, `ε`, `3ε`. The printed tail estimate is
  correct (`np > n`).
- **Status:** M04 item 7; M03 S (localization); rv2.
- **Lean:** `lintegral_coneIntegral_rpow_le` (localized to `U`), `lintegral_coneIntegral_mul_le`.
- **TeX:** none.

### N-16 (G) — proof of Lemma 3.2, p. 575, l. 281: "which is also bounded by the right hand side"
- **Printed:** "`which is also bounded by the right hand side.\qed`"
- **Correct:** for `|x| < 3ε`, `B(0,2ε) ⊂ B(x,5ε)`, hence `μ(B(0,2ε)) ≤ (5ε)^{n−2} sup_{r≤5ε} μ(B(x,r)) r^{2−n}`;
  raising to the power `p` and integrating over `B(0,3ε)` gives
  `ε^{n−p(n−2)} μ(B(0,2ε))^p ≤ 5^{p(n−2)}/(3ⁿ|B(0,1)|) · RHS`. This is where `5ε = 3ε + 2ε` comes from.
- **Status:** M04 item 9; rv2.
- **Lean:** the same inclusion in `carlesonFn_localLift_le`, `truncMaximal_eq_top`.
- **TeX:** l. 281: `which is also bounded by the right hand side.\qed` → `which is also bounded by the right hand
  side, because $B(0,2\varepsilon)\subset B(x,5\varepsilon)$ for $|x|<3\varepsilon$, so that
  $\mu(B(0,2\varepsilon))\le(5\varepsilon)^{n-2}\sup_{r\le5\varepsilon}\mu(B(x,r))r^{2-n}$ there.\qed`

### N-17 (G) — p. 576, l. 284–297: the radii in the covering argument do not match
- **Printed:** "`writing $B_x$ for $B(x,\tau\delta(x))$, $B'_x$ for $B(x,3\tau\delta(x))$,
  $$\int_{\Omega}T^p_{\tau}\mu(x)\,dA(x)\le\sum^N_{i=1}\sum_{B_x\in B_i}\int_{B_x} T^p_{\tau}\mu(x)\,dA(x)$$ which by
  Lemma~3.2 is dominated by $$\sum^N_{i=1}\sum_{B_x\in B_i}\int_{B'_x}\mu^{*p}_{5\tau}(x)\,dA(x).$$`"
- **The gap:** Lemma 3.2 with centre `x` and `ε = τδ(x)` does not give this term by term.
  - For `x' ∈ B_x`, `T_τμ(x')` integrates over `|x'−y| < τδ(x')`, and `δ(x')` can be as large as `(1+τ)δ(x)`; the
    inner integral of (1) only covers `|x'−y| ≤ τδ(x)`.
  - For `x' ∈ B'_x`, the right side of (1) has `sup_{r≤5τδ(x)}`, while `μ*_{5τ}(x')` is `sup_{r≤5τδ(x')}`, and only
    `δ(x') ≥ (1−3τ)δ(x)` is known.
  - The notation adds to the confusion: in the display `x` is both the centre of `B_x` and the integration variable.
- **Correct:** use a covering parameter `σ` and a potential parameter `τ` with `τ(1+σ) ≤ σ` (then
  `B(x', τδ(x')) ⊂ B̄(x', σδ(a))` for `x' ∈ B(a, σδ(a))`) and `5σ ≤ λ(1−3σ)` (then `5σδ(a) ≤ λδ(x')` on
  `B(a, 3σδ(a))`); e.g. `σ = λ/8`, `τ = λ/16`. The result is `∫_Ω (T_{λ/16}μ)^p ≤ C ∫_Ω (μ*_λ)^p`. The paper's
  conclusion ("`μ*_λ ∈ L^p` implies `T_τμ ∈ L^p` for `τ` small enough") is unaffected. No counterexample to the
  displayed inequality is claimed: this is a gap in the derivation.
- **Status:** E-21 (listed as "suspected" in `SOURCE_DIFFERENCES`; upgraded to "certain: gap in the derivation,
  conclusion true" by rv2); M06 §8.1 (with the notation remark of rv2); render p. 576.
- **Lean:** `lintegral_ball_localPotential_rpow_le` (the corrected radii), `lintegral_localPotential_rpow_le`
  (`τ = λ/16`), `lintegral_localPotential_rpow_lt_top_of_localMaximal`.
- **TeX:** l. 284–309 (from `Assume $\tau< 1/8$` to `L^p(\Omega)$ for $\tau$ small enough.`) are replaced by the
  following text, which also contains the corrections of N-18 and N-19 (composed while compiling; constants as in
  M06 §8.1–8.2):
  ```tex
  Fix $0<\lambda<1$, let $\sigma=\lambda/8$, $\tau=\lambda/16$, and consider $\Omega$
  covered by the family of balls $\{B(a,\sigma\delta(a)),\,a\in\Omega\}$. By Besicovitch
  covering lemma (see \cite{Fed 2.8.14} for instance), there is a finite set of families
  $B_1,\ldots,B_N$ of balls in the covering whose total union is also $\Omega$ and such
  that each family consists of disjoint balls. Write $B_a$ for $B(a,\sigma\delta(a))$ and
  $B'_a$ for $B(a,3\sigma\delta(a))$. If $x\in B_a$ then $\delta(x)\le(1+\sigma)\delta(a)$,
  hence $\tau\delta(x)\le\sigma\delta(a)$ because $\tau(1+\sigma)\le\sigma$; if $x\in B'_a$
  then $\delta(x)\ge(1-3\sigma)\delta(a)$, hence $5\sigma\delta(a)\le\lambda\delta(x)$
  because $5\sigma\le\lambda(1-3\sigma)$. Therefore Lemma~3.2, applied with centre $a$,
  $\varepsilon=\sigma\delta(a)$ and the restriction of $\mu$ to
  $B(a,8\sigma\delta(a))\subset\Omega$ (which does not change the left-hand side of (1)
  and does not increase its right-hand side), gives
  $$
  \int_{\Omega}T^p_{\tau}\mu(x)\,dA(x)\le\sum^N_{i=1}\sum_{B_a\in
  B_i}\int_{B_a} T^p_{\tau}\mu(x)\,dA(x)\le C_p\sum^N_{i=1}\sum_{B_a\in B_i}
  \int_{B'_a}\mu^{*p}_{\lambda}(x)\,dA(x).
  $$
  For each family $B_i$, the balls $B'_a$ cover each point of $\Omega$ at most
  $(44/5)^n$ times. Indeed, if $y\in B'_a$ then $\delta(a)\le m\delta(y)$ with
  $m=(1-3\sigma)^{-1}$ and $\delta(y)\le(1+3\sigma)\delta(a)$, so the balls $B_a\in B_i$
  such that $y\in B'_a$ are disjoint, have radius at least
  $\sigma\delta(y)/(1+3\sigma)$, and are all contained in $B(y,4\sigma m\delta(y))$;
  comparing volumes, there are at most $(4(1+3\sigma)/(1-3\sigma))^n\le(44/5)^n$ of them.
  It follows that the last expression is bounded by
  $$
  C(n,p)\int_{\Omega}\mu_{\lambda}^{*p}(x)\,dA(x).
  $$
  Therefore, $\mu^*_{\lambda}\in L^p(\Omega)$ implies $T_{\lambda/16}\mu\in L^p(\Omega)$.
  ```

### N-18 (G) — p. 576, l. 298–303: bounded overlap "depending only on `n`": the justification gives a `τ`-dependent bound
- **Printed:** "`the balls $B'_x$ cover each point of $\Omega$ at most a finite number (depending only on $n$) of
  times. Indeed, if $y\in B'_x$ then $m^{-1}\delta(y)\le\delta(x)\le m\delta(y)$ for some constant $m=m(\tau)$,
  whence the balls $B_x\in B_i$, such that $y\in B'_x$ have volume $\simeq \delta(y)^n$, are disjoint and are all
  of them in the ball $B(y,(3\tau+m)\delta(y))$, and the claim follows.`"
- **Correct:** the claim is right; the printed facts hold (`m = (1−3τ)⁻¹`), but the containing ball
  `B(y, (3τ+m)δ(y))` is too large by a factor `≈ 1/(4τ)` and gives only the count `(m(3τ+m)/τ)ⁿ`, unbounded as
  `τ → 0`. With `B_x ⊂ B(y, 4τδ(x)) ⊂ B(y, 4τmδ(y))` the count is `(4(1+3τ)/(1−3τ))ⁿ ≤ (44/5)ⁿ` for `τ < 1/8`.
  Harmless, since the final constant is `C(p, τ)` anyway.
- **Status:** M05 §7 item 3 and M06 §8.2, merged into one entry by rv2 F8; render p. 576.
- **Lean:** `tsum_indicator_ball_le` (`κ = 3`).
- **TeX:** see N-17 (the replacement contains the corrected count).

### N-19 (G) — p. 576, l. 284 with l. 242: where `τ < 1/8` comes from
- **Printed:** "`Assume $\tau< 1/8$`" (l. 284); Lemma 3.2 assumes "`$\mu$ on $B(0,8\varepsilon)$`" (l. 242).
- **Correct:** applying Lemma 3.2 on `B_x` with `ε = τδ(x)` requires `μ` to live on `B(x, 8τδ(x))`, which lies in
  `Ω` iff `8τ ≤ 1`. One replaces `μ` by `μ|_{B(x,8τδ(x))}`: the left side of (1) does not change (it only sees
  `B(x,2ε)`), and the right side does not increase. The paper does not say this. (With Lemma 3.2 for every
  measure, N-11, no restriction is needed; `3τ < 1` is still needed for `B'_x ⊂ Ω`.)
- **Status:** M06 §8.3; rv2.
- **Lean:** `lemma3_2` (no support hypothesis).
- **TeX:** see N-17 (the replacement restricts `μ` explicitly).

---

## 3.3 (a) ⇒ (b) (pp. 576–577)

### N-20 (T) — p. 577, l. 349–353: the Hölder display misses a constant
- **Printed:** "`$$\int_{\Omega}\left|\frac{1}{\delta(x)^n}\int_{B_x}u(y)\,dA(y)\right|^p\,dA(x)\le
  \int_{\Omega}\frac{1}{\delta(x)^n}\int_{B_x}|u(y)|^p\,dA(y)\,dA(x).$$`"
- **Correct:** with `B_x = B(x, τδ(x))`, `|B_x| = |B(0,1)|τⁿδ(x)ⁿ`, Jensen gives
  `|δ^{−n}∫_{B_x}u|^p ≤ (|B(0,1)|τⁿ)^{p−1} δ^{−n}∫_{B_x}|u|^p`. The factor exceeds `1` e.g. for `n = 2`,
  `τ > π^{−1/2}`, `p > 1`. Harmless.
- **Status:** E-22 (certain, trivial); M07 N7-2; rv6 (render p. 577: no constant); render p. 577.
- **Lean:** `enorm_mollify_rpow_le` (with the constant, and the height of the mollifier).
- **TeX:** l. 352: `\int_{\Omega}\frac{1}{\delta(x)^n}\int_{B_x}|u(y)|^p\,dA(y)\,dA(x).` →
  `(|B(0,1)|\tau^n)^{p-1}\int_{\Omega}\frac{1}{\delta(x)^n}\int_{B_x}|u(y)|^p\,dA(y)\,dA(x).`

### N-21 (G) — p. 577, l. 354–355: the constants of the Fubini step
- **Printed:** "`If $y\in B_x$, then $\delta(x)\simeq \delta(y)$ and Fubini theorem finishes the proof that (a)
  implies (b).`"
- **Correct:** with `τ = √λ`: `y ∈ B_x` implies `δ(y)/(1+τ) ≤ δ(x) ≤ δ(y)/(1−τ)`, and
  `{x : y ∈ B_x} ⊂ B(y, τδ(y)/(1−τ))`, so `∫_{x : y ∈ B_x} (τδ(x))^{−n} dx ≤ |B(0,1)|((1+τ)/(1−τ))ⁿ`. Not an
  error; recorded for the constants.
- **Status:** M07 N7-3; rv6.
- **Lean:** `bdist_comparable`, `setOf_dist_lt_subset_ball`, `lintegral_indicator_bdist_rpow_le`.
- **TeX:** l. 354: `If $y\in B_x$, then $\delta(x)\simeq \delta(y)$ and Fubini theorem finishes` → `If $y\in B_x$,
  then $\delta(y)/(1+\tau)\le\delta(x)\le\delta(y)/(1-\tau)$, so that $\{x:y\in B_x\}\subset
  B(y,\frac{\tau}{1-\tau}\delta(y))$, and Fubini theorem finishes`

### N-22 (S) — §3.3, p. 576–577: no property of `Ω` is used
- **Printed:** §3.3 proves (a) ⇒ (b) for the smooth bounded domain of §3.
- **Correct:** the argument uses neither smoothness, nor boundedness, nor openness of `Ω`; points with `δ(x) = 0` have
  `T_λμ(x) = 0`. It holds for every `λ ∈ (0, 1)`.
- **Status:** M07 N7-4; rv6 §1.1.
- **Lean:** `section33` (no hypothesis on `Ω`; README §5).
- **TeX:** none.

The averaged Green formulas of §3.3 and the positivity of the two kernels were checked and are correct (section
"Claims checked and found correct"); the formal route is N-90 (D).

---

## 3.4 (d) ⇒ (a) for `p = 1`, Theorem 3.3 (pp. 577–579)

### N-23 (G) — p. 578, l. 392–394: "`σ` must be in fact absolutely continuous"
- **Printed:** "`This means that $\Delta\sigma=\mu$ in the weak sense, and then $\sigma$ must be in fact absolutely
  continuous $d\sigma=u\,dx$, with $\|u\|_1\le CM$ and $\Delta u=\mu$.`"
- **Correct:** the step uses, without saying so, that a measure (or distribution) whose laplacian is a positive measure
  is a locally integrable function: near each point, `σ` minus the Newtonian potential of a compactly supported piece
  of `μ` is weakly harmonic, hence smooth (Weyl's lemma), and Newtonian potentials of finite measures are
  `L¹_loc`.
- **Status:** M08 item 1 (the G part; its D part is N-95); rv8 (render p. 578).
- **Lean:** not needed: the solution is the explicit `u = Sμ` (`IsReflection.isWeakLaplacian_solMeasure`,
  `IsReflection.integrable_solMeasure`, `section34`), N-95.
- **TeX:** l. 393–394: `be in fact absolutely continuous $d\sigma=u\,dx$,` → `be in fact absolutely continuous (near
  each point, $\sigma$ minus the Newtonian potential of the restriction of $\mu$ to a small ball is weakly harmonic,
  hence smooth by Weyl's lemma), $d\sigma=u\,dx$,`

### N-24 (G) — p. 579, l. 442–445: the remark on more general domains needs `|z − x| ≲ δ(x)`
- **Printed:** "`The same proof will go through if for any point $x$ close to the boundary, we can find a point $z$
  outside the open set $\Omega$, such that the distance of $z$ to the boundary of $\Omega$ is comparable to
  $|z-x|$.`"
- **Correct:** the proof of Theorem 3.3 also needs `|z − x| ≲ δ(x)`. With `L = |x − z|` and `dist(z, ∂Ω) ≳ L` the
  argument gives `|Φ(x)| ≲ L²‖ΔΦ‖_∞`, not `δ(x)²‖ΔΦ‖_∞` (the unit disc, `x` near `∂𝔻` and `|z| = 10` satisfy the
  printed condition). Since `z ∉ Ω`, `|z − x| ≥ δ(x)` is automatic; the intended condition is
  `dist(z, ∂Ω) ≃ |z − x| ≃ δ(x)`, which a uniform exterior cone condition provides.
- **Status:** M05 §7 item 4; rv2 (confirmed: `L²‖ΔΦ‖_∞`).
- **Lean:** — (remark not formalized, README §4). For `C²` domains, `IsC2Domain.exists_reflection` gives
  `|z − x| = 2δ(x)`, `dist(z, Ω) ≥ δ(x)`.
- **TeX:** l. 444–445: `is comparable to\n$|z-x|$.` → `is comparable to\n$|z-x|$, and $|z-x|\lesssim\delta(x)$.`

### N-25 (T) — p. 579, l. 446: "has let us known"
- **Printed:** "`H.\ Shapiro \cite{Sha}, has let us known that it is possible`".
- **Correct:** "has let us know".
- **Status:** E-23 (certain); render p. 579.
- **Lean:** —
- **TeX:** l. 446: `has let us known` → `has let us know`.

---

## 3.5 (b) ⇒ (a) for `p > 1`, Theorem 3.4 (pp. 579–581)

### N-26 (G) — p. 579, l. 451–479: the cut-off at the scale `τδ(x)` needs two derivatives of `δ`
- **Printed:** "`$$K(\mu)(x)=\int_{\Bbb R^n}\Phi\left(\frac{x-y}{\tau\delta(x)}\right) K(x,y)\,d\mu(y).$$ … In any
  event, $$\Delta K(\mu)=\mu+R(\mu)$$ with $$R(\mu)(x)=\int_{\Bbb R^n}\left\{2\nabla_x
  \Phi\left(\frac{x-y}{\tau\delta(x)}\right) \cdot\nabla_x K(x,y)+\Delta_x\Phi\left(\frac{x-y}{\tau\delta(x)}\right)
  K(x,y)\right\}\,d\mu(y).$$`"
- **The gap:** `R(μ)` requires two derivatives of `x ↦ Φ((x−y)/(τδ(x)))`, i.e. of `δ`. But `δ` is only
  1-Lipschitz: for a bounded `C²` (even `C^∞`) domain it is `C²` only in a neighbourhood `{δ < R}` of `∂Ω`, and in
  general `∇δ` jumps across the medial axis. Then `D²δ`, hence `Δ_x[Φ((x−y)/(τδ(x)))]`, has a singular part there,
  and "`ΔK(μ) = μ + R(μ)` with `R(μ)` a function" is not justified.
- **Why:** the ellipse `x₁²/a² + x₂²/b² < 1`, `a > b`. On the segment `{(t,0) : |t| < a − b²/a}` each point has the
  two closest boundary points `(x₀, ±y₀)`, so `∂₂δ(t, 0±) = ∓ν₂` (`ν₂ > 0` the second component of the outer normal
  at `(x₀, y₀)`), and `∂₂²δ` contains `−2ν₂ dt ⊗ δ₀(x₂)`; the cut-off is not `C¹` at the points of the segment where
  `∇Φ ≠ 0`. Numerically (`a = 2`, `b = 1`): `∂₂δ(0.5, ±10⁻³) = ∓0.985`. For a ball, `δ = R − |x|` and `Δδ` is
  locally integrable, so the gap is invisible there.
- **Correct (TeX repair):** use a regularized distance `δ̃ ∈ C^∞(Ω)` with `cδ ≤ δ̃ ≤ δ` and `|∇^kδ̃| ≤ C_kδ^{1−k}`
  (Stein's regularized distance, normalized by a constant; the locator [Ste, Ch. VI] is from memory and must be
  verified) in the cut-off. Then
  `x ↦ Φ((x−y)/(τδ̃(x)))` is smooth with `|∇_x| ≲ δ(x)^{−1}`, `|∇_x²| ≲ δ(x)^{−2}`, it equals `1` near `x = y`, and
  its support lies in `|x−y| ≤ τδ(x)`; so `ΔK(μ) = μ + R(μ)` holds in the sense of distributions (Fubini), and the
  pointwise bounds of `K(μ)` and `δ²R(μ)` by `T_λμ` (`n > 2`), resp. by `μ(B(x,τδ(x))) + Ψ(x)` (`n = 2`), hold as
  stated, with constants depending on `c`. (This repair was suggested by rv8; the details were checked while
  compiling.)
- **Lean route:** the cut-off at the scale `τδ(y)` of the integration variable,
  `K(μ)(x) = ∫_Ω ψ((x−y)/(τδ(y))) Γ_{τδ(y)}(x−y) dμ(y)`; for fixed `y` this is an explicit function of `x` with
  `Δ_x = δ_y + r(·, y)`, `r` smooth and supported in `τδ(y)/2 ≤ |x−y| ≤ τδ(y)`; the bounds hold when
  `τ/(1−τ) < λ`, since `{|x−y| < τδ(y)} ⊂ B(x, τ/(1−τ)·δ(x))` (README §2.7).
- **Status:** M09 item 1; rv8 (confirmed, with the ellipse computation, and the suggestion of a regularized
  distance); render p. 579.
- **Lean:** `approxKernel`, `remKernel`, `integral_approxKernel_mul_laplacian`, `exists_abs_remKernel_le`,
  `section35`.
- **TeX:**
  - l. 452: `on $|y|<1/2$, $0\le \Phi\le 1$; with $0<\tau<1/3$, $0<\tau<\lambda$ small` → `on $|y|<1/2$,
    $0\le \Phi\le 1$; let $\tilde\delta\in C^\infty(\Omega)$ be a regularized distance, $c\,\delta\le\tilde\delta
    \le\delta$ and $|\nabla^k\tilde\delta|\le C_k\delta^{1-k}$, $k=1,2$ (see \cite{Ste, Chapter~VI}); with
    $0<\tau<1/3$, $0<\tau<\lambda$ small`
  - l. 455: `K(\mu)(x)=\int_{\Bbb R^n}\Phi\left(\frac{x-y}{\tau\delta(x)}\right)` →
    `K(\mu)(x)=\int_{\Bbb R^n}\Phi\left(\frac{x-y}{\tau\tilde\delta(x)}\right)`
  - l. 476: `\Phi\left(\frac{x-y}{\tau\delta(x)}\right) \cdot\nabla_x` →
    `\Phi\left(\frac{x-y}{\tau\tilde\delta(x)}\right) \cdot\nabla_x`
  - l. 477: `K(x,y)+\Delta_x\Phi\left(\frac{x-y}{\tau\delta(x)}\right)` →
    `K(x,y)+\Delta_x\Phi\left(\frac{x-y}{\tau\tilde\delta(x)}\right)`
  - l. 479–480: `$$\nWe claim now that` → `$$\n(With $\delta$ in place of $\tilde\delta$ this would require two derivatives
    of $\delta$, which is only Lipschitz in $\Omega$. Since $\tilde\delta\le\delta$, both integrands vanish unless
    $|x-y|\le\tau\delta(x)$, and the derivatives of the cut-off are $O(\delta(x)^{-1})$ and $O(\delta(x)^{-2})$.)
    We claim now that`

### N-27 (S) — p. 579, l. 459–468: the correction `H(x, y)` for `n = 2` is left unspecified
- **Printed:** "`if $n=2$ we need to modify it by a function $H(x,y)$ … where $H(x,y)$ is harmonic in $x$, equal to
  $G(x,y')$ for $y$ close to $\partial\Omega$, $y'$ being the symmetric of $y$ with respect to $\partial\Omega$, as
  in the previous paragraph.`"
- **Correct:** `H` is not specified for `y` away from `∂Ω` (nor is its measurability in `y`). A correction constant
  in `x` does the job for every `y`: `H(x,y) = (2π)⁻¹ log(τδ(y))`, i.e. `K(x,y) = (2π)⁻¹ log(|x−y|/(τδ(y)))`. It
  is harmonic in `x`. With the Lean cut-off at `τδ(y)` (support `|x−y| < τδ(y)`) it is `≤ 0` on the support, and the
  bound of `K(μ)` by the logarithmic potential is exact (M09 item 2). With the cut-off of the TeX repair of N-26
  (support `|x−y| ≤ τδ(x)`) one has `|K(x,y)| ≤ (2π)⁻¹(log(τδ(x)/|x−y|) + log(1/(1−τ)))`, since
  `(1−τ)δ(x) ≤ δ(y) ≤ (1+τ)δ(x)`; this is what the subsequent estimate by `Ψ` uses (checked while compiling).
- **Status:** M09 item 2; rv8 (render p. 579: "unspecified elsewhere").
- **Lean:** `fundSolLoc`, `approxKernel`, `abs_approxKernel_le_of_two`.
- **TeX:** l. 465–467: `where $H(x,y)$ is harmonic in $x$, equal to $G(x,y')$ for $y$ close to\n$\partial\Omega$,
  $y'$ being the symmetric of $y$ with respect to\n$\partial\Omega$, as in the previous paragraph.` → `where
  $H(x,y)=\frac{1}{2\pi}\log(\tau\delta(y))$ is constant, hence harmonic, in $x$.`

### N-28 (T) — p. 579, l. 463: "`c₂ log(x − y)`"
- **Printed:** "`$$K(x,y)=G(x,y)-H(x,y)=c_2\log (x-y)-H(x,y)$$`".
- **Correct:** `log|x − y|`; and by N-03 the constant here is `+1/(2π)`.
- **Status:** E-10 (certain); M09 item 3; rv8 (render p. 579); render p. 579.
- **Lean:** `fundSol` (`n = 2`).
- **TeX:** l. 463: `K(x,y)=G(x,y)-H(x,y)=c_2\log (x-y)-H(x,y)` → `K(x,y)=G(x,y)-H(x,y)=\frac{1}{2\pi}\log |x-y|-H(x,y)`

### N-29 (T) — p. 580, l. 497–503: "a computation in polar coordinates as in the previous section"
- **Printed:** "`and a computation in polar coordinates as in the previous section gives
  $$\int_{B(y,\varepsilon\delta(y))}\left(\log\frac{\varepsilon\delta(y)}{|x-y|}\right)^p \,dA(x)\simeq\delta(y)^2.$$`"
- **Correct:** no such computation appears earlier. Exactly,
  `∫_{B(y,r)} (log(r/|x−y|))^p dA(x) = 2πΓ(p+1)2^{−p−1} r²` (substitute `|x−y| = re^{−s}`).
- **Status:** E-23 (certain); M01 N1-5; M09 item 4; rv1, rv8 (constant checked numerically); render p. 580.
- **Lean:** `lintegral_ball_log_rpow`, `lintegral_logKernel_rpow`.
- **TeX:** l. 498–499: `and a computation in polar\ncoordinates as in the previous section gives` → `and a
  computation in polar\ncoordinates gives (in fact the integral equals $2\pi\Gamma(p+1)2^{-p-1}(\varepsilon\delta(y))^2$)`

### N-30 (T) — p. 580, l. 516: an unbalanced parenthesis
- **Printed:** "`\mu(B(y,\varepsilon\delta(y))^{p-1}\,d\mu(y)`" (also in print, 220 dpi crop).
- **Correct:** `μ(B(y, εδ(y)))^{p−1}`.
- **Status:** E-23 (certain); render p. 580.
- **Lean:** —
- **TeX:** l. 516: `\mu(B(y,\varepsilon\delta(y))^{p-1}` → `\mu(B(y,\varepsilon\delta(y)))^{p-1}`

The printed `f (= R(μ))` of p. 580 is correct; the TeX has `K(μ)` (B-01, section "Differences between the TeX file
and the printed version").

### N-31 (T) — Theorem 3.4, p. 580, l. 540: "for any test function in `Ω`"
- **Printed:** "`such that for any test function in $\Omega$`".
- **Correct:** "for any test function `Φ` in `Ω`".
- **Status:** E-23 (certain); M08 item 10; rv8 (render p. 580); render p. 580.
- **Lean:** `theorem3_4`.
- **TeX:** l. 540: `that for any test function in $\Omega$` → `that for any test function $\Phi$ in $\Omega$`

### N-32 (E) — proof of Theorem 3.4, p. 580, l. 553: wrong weight in the Taylor remainder
- **Printed:** "`$$|\Phi(x)|\le \int_0^{\delta(x)}|\nabla^2\Phi (p(x)+tn(x))|t\,dt$$`".
- **Correct:** with `t` measured from the boundary point `p(x)` and `Φ = ∂_nΦ = 0` at `p(x)`, Taylor's formula gives
  `Φ(x) = ∫₀^{δ(x)} (δ(x) − t) ∂²_nΦ(p(x) + tn(x)) dt`: the weight is `δ(x) − t`, not `t`. Hardy's inequality works
  with either weight, so the theorem is unaffected.
- **Why:** a 1-D profile `Φ = φ(x_n)` near the normal segment with `φ'' = 1` on `[η, δ/2]` and `0` elsewhere on
  `[0, δ]`: as `η → 0`, `φ(δ) → 3δ²/8` while `∫ t|φ''| → δ²/8`.
- **Status:** E-15 (certain); M08 item 6; rv8 (render p. 580, counterexample recomputed); render p. 580.
- **Lean:** not used: `theorem3_4` is proved by a weighted Schur test (N-96).
- **TeX:** l. 553: `|\nabla^2\Phi (p(x)+tn(x))|t\,dt` → `|\nabla^2\Phi (p(x)+tn(x))|(\delta(x)-t)\,dt`

### N-33 (S) — the remark after Theorem 3.4, p. 581, l. 570–574: the range of `λ`
- **Printed:** "`We remark that along the proof we have seen that for $n=2$ an equivalent condition to (b) is
  $$\int_{\Omega}\mu(B(x,\lambda\delta(x)))^{p-1}\delta(x)^2\,d\mu(x)<+\infty.$$`"
- **Correct:** both directions are indeed contained in §3.5.
  - The converse is one line: the kernel of `Ψ` is `≥ log 2` on `B(x, τδ(x)/2)`, so
    `μ(B(x, τδ(x)/2)) log 2 ≤ Ψ(x)`, and `J(ε) < ∞ ⇒ Ψ ∈ L^p ⇒ T_{τ/2}μ ∈ L^p`, which is (b).
  - The paper's second step uses the same radius `ε` for both balls, so it gives (b) ⇒ `J(ε) < ∞` only for
    `2ε/(1−ε) < 1`, i.e. `ε < 1/3`. For `λ ∈ [1/3, 1)` one runs it with `B(y, ηδ(y))`, `η = (1−λ)/4`, in the inner
    integral, so that `B(y, λδ(y)) ⊂ B(x, (η+λ)/(1−η)·δ(x))` with `(η+λ)/(1−η) < 1`.

  With the independence of `λ` in Theorem 3.1, the remark holds for every fixed `λ ∈ (0, 1)`.
- **Status:** M09 item 5, downgraded from G to "S/clarification" by rv8 F4 (the original claim that the converse is
  not derived in the paper was overstated, R-06).
- **Lean:** `remark3_4`; `lintegral_measure_ball_rpow_mul_sq_le` (general `η`), `lintegral_localPotential_rpow_le_of_two`.
- **TeX:** l. 574–576: `$$\n\n\subheading{3.6}` → `$$\nThis holds for every fixed $0<\lambda<1$: the converse
  implication follows from $\mu(B(x,\tau\delta(x)/2))\log2\le\Psi(x)$, and for $1/3\le\lambda<1$ the second step
  above is run with the balls $B(y,\eta\delta(y))$, $\eta=(1-\lambda)/4$, in the inner integral, so that
  $B(y,\lambda\delta(y))\subset B(x,\frac{\eta+\lambda}{1-\eta}\delta(x))$ with $\frac{\eta+\lambda}{1-\eta}<1$.\n\n
  \subheading{3.6}`

---

## 3.6 The case `p = ∞`, Theorem 3.5 (p. 581)

### N-34 (E) — p. 581, l. 593–595: the `n = 2` estimate of the Green function near the diagonal
- **Printed:** "`|G_{\Omega}(x,y)|&\sim |x-y|^{2-n}\left(\log\frac{\lambda\delta(x)}{|x-y|}\text{ if }n=2\right),
  &\,&|x-y|\le \lambda\delta(x)`" (first line of the `\alignat2` display).
- **Correct:** for `n = 2`, `|G_Ω(x,y)| ≃ 1 + log(λδ(x)/|x−y|)` (equivalently `log(2δ(x)/|x−y|)`, constants depending
  on `λ`). For `n ≥ 3` the printed `|x−y|^{2−n}` is right.
- **Why:** near `|x−y| = λδ(x)` the right side tends to `0`, while `|G_Ω| ≃ δ(x)δ(y)/|x−y|² ≃ λ^{−2}` there. On the
  unit disc, `x = 0`, `|y| = λ`: `|G(0,y)| = (2π)⁻¹ log(1/λ) > 0 = log(λδ(x)/|x−y|)`. In general, on the unit ball,
  `−G(x,y) = σ_n⁻¹ ∫_{|x−y|}^{[x,y]} s^{1−n}ds` with `[x,y]² = |x−y|² + (1−|x|²)(1−|y|²)`, and at `|x−y| = λδ(x)`,
  `|G| ≥ (4π)⁻¹ log(1 + (1−λ)/λ²)`. Harmless: condition (2) still suffices, since it bounds
  `μ(B(x, λδ(x)/2))` and a covering bounds `μ(B(x, λδ(x)))`.
- **Status:** E-20 (certain, harmless); M10 N10-1; rv6 (render p. 581; the `x = 0` counterexample); render p. 581.
- **Lean:** `exists_enorm_ballGreen_le_near` (the upper bound `|G| ≤ C∫_{|x−y|}^{λδ(x)} s^{1−n}ds` on
  `|x−y| < (λ/2)δ(x)`), `ofReal_neg_ballGreen_eq`.
- **TeX:** l. 594: `|x-y|^{2-n}\left(\log\frac{\lambda\delta(x)}{|x-y|}\text{ if` →
  `|x-y|^{2-n}\left(1+\log\frac{\lambda\delta(x)}{|x-y|}\text{ if`

### N-35 (S) — p. 581, l. 608–616: "for this part an equivalent condition is (2)"
- **Printed:** "`using the estimate for $G_{\Omega}(x,y)$ in $B(x,\lambda\delta(x))$ it is easy to check that for
  this part an equivalent condition is`" (2).
- **Correct:** by N-34 the near part of `G[μ]` also contains `δ(x)^{2−n}μ(B(x, λδ(x)))` (resp. `μ(B(x, λδ(x)))`),
  which (2) controls only through a covering. The formalization splits at `|x−y| = (λ/2)δ(x)` instead: on
  `B(x, (λ/2)δ(x))` the kernel is at most a constant times `∫_{|x−y|}^{λδ(x)} s^{1−n}ds`, so the near part is
  `≲ (2)` by the layer-cake identity; the annulus `(λ/2)δ ≤ |x−y| < λδ` goes into the far part, controlled by (3) at
  `λ/2`, hence by the Carleson condition. No covering is needed.
- **Status:** M10 N10-2; rv6 §2.3.
- **Lean:** `theorem3_5_ball` (route: `exists_lintegral_ball_enorm_ballGreen_le`,
  `exists_lintegral_compl_ball_enorm_ballGreen_le`).
- **TeX:** none.

### N-36 (G) — p. 581, l. 630–632: "A simple doubling argument" for (3) ⟺ Carleson
- **Printed:** "`A simple doubling argument (see details in \cite{Gar} for the unit disk) shows that (3) holds if and
  only if $d\nu=\delta(y)d\mu(y)$ is a Carleson measure.`"
- **Correct:** true, but the argument is more than doubling.
  - Carleson ⇒ (3): dyadic annuli around `x`, and `B(x,t) ⊂ B(ξ, (1 + λ⁻¹)t)` for `t ≥ λδ(x)`, `ξ` a nearest
    boundary point.
  - (3) ⇒ Carleson: (3) at `x = ξ − r n(ξ)` (`n` the outer normal) excludes `B(x, λδ(x))` and so does not control
    `ν(B(x, λr))`. One needs (3) at a second point `x' = ξ − κr n(ξ)`, `κ = (1−λ)/(1+λ)`, for which
    `B(x, λr) ⊂ Ω ∖ B(x', λδ(x'))`.
  - Large `r` needs `ν(Ω) < ∞`, which also follows from (3) alone (on the ball: (3) at the centre bounds
    `ν(B ∖ B(0,λ))`, and (3) at a point of depth `κ/2` bounds `ν(B(0,λ))`), with no local finiteness of `μ`.
- **Status:** M10 N10-4 (with the addition of rv6 F7); rv6 §2.6.
- **Lean:** `isCarlesonOn_iff_cond3_of_isC2Domain` (`IsCarlesonOn.cond3`, `isCarlesonOn_of_cond3`), on bounded `C²`
  domains, for every `μ`; `isCarlesonOn_iff_cond3` is the unit ball. On a domain the points are `x = ξ − r n(ξ)` and
  `x' = ξ − κr n(ξ)` for `r ≤ R`, the radius of the interior ball condition; the same two points for `r = R` give
  `ν(Ω) < ∞` (`withDensity_le_of_cond3_of_ball_subset`).
- **TeX:** l. 632: `Carleson measure. In conclusion one has` → `Carleson measure. (For the converse, (3) at
  $x=\xi-r\,n(\xi)$, $\xi\in\partial\Omega$, does not control $\nu(B(x,\lambda r))$; one uses (3) also at
  $x'=\xi-\kappa r\,n(\xi)$, $\kappa=\frac{1-\lambda}{1+\lambda}$, for which $B(x,\lambda r)\cap
  B(x',\lambda\delta(x'))=\emptyset$, and (3) at two interior points gives $\nu(\Omega)<\infty$.) In conclusion one
  has`

The routes of the formal proof of Theorem 3.5 (no Green decomposition) are N-97 (D) for the unit ball and N-104 (D) for
bounded `C²` domains.

---

## 4. The unit disc: introduction (p. 582)

### N-37 (S) — p. 582, l. 642–648: `μ*_λ` in §4
- **Printed:** "`$$\mu_{\lambda}^*(z)=\mu (B(z,\lambda(1-\vert z\vert ))),\quad z\in\Bbb D$$`".
- **Correct:** this is the `μ*_λ` of §3 in dimension 2: `r^{n−2} = 1` and the supremum over `r ≤ λδ(z)` is attained
  at `r = λδ(z)`, with `δ(z) = 1 − |z|` on `𝔻`. No change.
- **Status:** M12 N12-10; rv3.
- **Lean:** `Disc.localMaximal_disc_eq`, `bdist_disc`.
- **TeX:** none.

---

## 4.1 The solution operator `𝕂`, Lemma 4.1, Theorem 4.2 (pp. 582–583)

### N-38 (E) — (4), p. 582, l. 667: the constant of `K` is `1/4π`, not `1/2π`; Lemma 4.3 depends on it
- **Printed:** "`$$K(z,\zeta)=\frac{1}{2\pi}\left\{\log \left\vert\frac{\zeta-z}{1-\overline{\zeta}z}\right\vert^2+
  \frac{(1-|\zeta|^2)(1-|z|^2)}{|1-\overline{\zeta}z|^2}+\vert z\vert^2\left(\frac{1-\vert\zeta\vert^2}{\vert
  1-\overline{\zeta}z\vert}\right)^2\right\}.\tag"(4)"$$`", with the decomposition `v = ℙ[v] + 𝕂[Δv]` (l. 657) and,
  in Lemma 4.3, "`$K(z,\zeta)=\Delta_zG(z,\zeta)$`" (l. 793).
- **Correct:** with the standard Laplacian (`Δ log|z| = 2πδ₀`, the paper's own convention `μ = 2πΣδ_{a_n}`), the
  decomposition holds only with `1/4π`. Then `Δ_z K(·,ζ) = δ_ζ` exactly, `Δ_ζ K(z,ζ) = −π⁻¹P(z,ζ)` off `z`, and
  `K = Δ_z G` for the biharmonic Green function `G` of Lemma 4.3, so `H = G`. With the printed `1/2π`,
  `K_printed = 2Δ_zG`, `Δ_z K_printed = 2δ_ζ` and `H = ∫ K K dA = 4G`: **Lemma 4.3 is false as printed**, and true
  after the fix. The projection `ℙ` (kernel `π⁻¹{(1−ζ̄z)⁻² + (1−ζz̄)⁻² − 1}`) is correct. Estimate (5), Theorems 4.2,
  5.1, 5.3 and every `≲` argument are unaffected.
- **Why:** `v = |z|²` at `z = 0`: `v(0) = 0`, `Δv = 4`, `ℙ[v] ≡ π⁻¹∫_𝔻|ζ|²dA = 1/2`, and
  `(2π)⁻¹∫_𝔻(log|ζ|² + 1 − |ζ|²)·4 dA = −1`, so the printed formula gives `−1/2 ≠ 0`; with `1/4π` it gives `0`.
  Symbolic: `simplify(Δ_z G − K_(4)/2) = 0` (sympy). Numerical: `ℙ[v] + ½𝕂_(4)[Δv] = v` to `10⁻⁶` for
  `v = |z|², x⁴, |z|⁴, |z|⁴ + x³` at several points; quadrature of `∫K(·,ζ)K(·,η)dA` gives `H/G = 1.0000` with
  `1/4π`.
- **Status:** E-01 (certain: hand, sympy and scipy checks); M12 N12-1; M13 N13-1; rv3 (own symbolic and numerical
  checks); render p. 582 (and p. 584). The §5.3 displays are N-78.
- **Lean:** `discKernel` (`Defs.lean`, `(4π)⁻¹`), `disc_decomposition`, `isWeakLaplacian_discKernel`, `lemma4_3`
  (`H = G`).
- **TeX:** l. 667: `K(z,\zeta)=\frac{1}{2\pi}\left\{\log` → `K(z,\zeta)=\frac{1}{4\pi}\left\{\log`. Lemma 4.3 then
  needs no change. (Do **not** change the `\frac{1}{2\pi}` of l. 334, which is correct.)

### N-39 (G) — p. 582, l. 681–684: the decomposition for subharmonic `v ∈ L¹(𝔻)`: what it needs and what it gives
- **Printed:** "`A regularization argument shows then that the decomposition $v=\Bbb P[v]+\Bbb K[\mu]$ with
  $\mu=\Delta v$, holds for an arbitrary subharmonic function $v\in L^1(\Bbb D)$. Hence $\Bbb K[\mu]$ is the solution
  of $\Delta u=\mu$ with minimal $L^2(\Bbb D)$-norm (see \cite{And, p.~147}, \cite{Pas} for all these facts).`"
- **Correct:** the decomposition is only referred to [And], [Pas]. Implicit and needed:
  - `∫_𝔻 (1−|ζ|²)² dμ < ∞` (for `𝕂[μ]` to make sense), which follows from `v ∈ L¹`;
  - the integral defining `𝕂[μ](z)` converges absolutely only for a.e. `z` (it diverges at every atom of `μ`), so the
    decomposition holds a.e.;
  - `𝕂[μ]` is in general only `L¹_loc(𝔻)` (as p. 587 says), not `L¹`:
    `∫_𝔻 |K(z,ζ)| dA(z) ≍ (1−|ζ|²)² log(e/(1−|ζ|²))`. So in `v = ℙ[v] + 𝕂[μ]` neither term need be in `L¹(𝔻)` — which
    is why the case `p = 1` needs `ℙ₀`, `𝕂₀`.

  A proof is in blueprint M12 §§3–5 (flat test functions, the regularized kernel, Lebesgue points).
- **Status:** M12 N12-3 and N12-5 (merged here); rv3 (the `L¹_loc` remark is at l. 959).
- **Lean:** `disc_decomposition`, `ae_integrable_discKernel`, `lintegral_lt_top_of_ae_integrable`,
  `discSolution_minimal`.
- **TeX:** l. 683: `$v\in L^1(\Bbb D)$. Hence` → `$v\in L^1(\Bbb D)$ (then $\int_{\Bbb
  D}(1-|\zeta|^2)^2\,d\mu(\zeta)<+\infty$, the integral defining $\Bbb K[\mu](z)$ converges absolutely for almost
  every $z$, and the decomposition holds almost everywhere; neither term need be in $L^1(\Bbb D)$). Hence`

### N-40 (S) — Lemma 4.1, p. 582, l. 688–696: the weighted Schur test
- **Printed:** "`This is an easy consequence of Schur's lemma (see \cite{Rudin, Prop.~1.4.10} for details).`"
- **Correct:** the unweighted Schur test fails (`∫_𝔻 |1−zζ̄|⁻² dA(ζ) = π|z|⁻² log(1/(1−|z|²))` is unbounded). Schur's
  test with `h(ζ) = (1−|ζ|)^{−1/(2pq)}` and the Forelli–Rudin bound
  `∫_𝔻 (1−|ζ|)^{−s}|1−zζ̄|⁻² dA(ζ) ≤ 2π/(s(1−s))·(1−|z|)^{−s}` (`0 < s < 1`, used with `s = 1/(2p)`, `s = 1/(2q)`)
  works.
- **Status:** M12 N12-7; rv3.
- **Lean:** `lemma4_1`, `schur_test_weighted`, `lintegral_inv_normSq_mul_rpow_le`.
- **TeX:** l. 694–695: `This is an easy consequence of Schur's lemma (see \cite{Rudin,\nProp.~1.4.10} for
  details).\qed` → `This is an easy consequence of Schur's lemma with the test function
  $h(\zeta)=(1-|\zeta|)^{-1/(2pq)}$, $\frac1p+\frac1q=1$, and the estimate $\int_{\Bbb
  D}(1-|\zeta|)^{-s}|1-z\overline{\zeta}|^{-2}\,dA(\zeta)\le\frac{2\pi}{s(1-s)}(1-|z|)^{-s}$, $0<s<1$ (see
  \cite{Rudin, Prop.~1.4.10} for details).\qed`

### N-41 (G) — p. 582, l. 698: "The lemma implies that the projection `ℙ` is bounded"
- **Printed:** "`The lemma implies that the projection $\Bbb P$ is bounded in $L^p(\Bbb D)$,`".
- **Correct:** the step needs `|(1−ζ̄z)⁻² + (1−ζz̄)⁻² − 1| ≤ 6|1−zζ̄|⁻²` on `𝔻 × 𝔻` (`|1−zζ̄| ≤ 2`).
- **Status:** M12 N12-8; rv3.
- **Lean:** `abs_harmonicBergmanKernel_le`, `harmonicProj_bounded`.
- **TeX:** l. 698: `The lemma implies that the projection $\Bbb P$ is bounded in $L^p(\Bbb D)$,` → `Since the kernel
  of $\Bbb P$ is bounded by $6\pi^{-1}|1-z\overline{\zeta}|^{-2}$ (because $|1-z\overline{\zeta}|\le2$), the lemma
  implies that the projection $\Bbb P$ is bounded in $L^p(\Bbb D)$,`

The "solution in `L^p` iff `𝕂[μ] ∈ L^p`" of l. 699–700 is formalized with an explicit convergence clause (N-98, D).

### N-42 (T) — proof of Theorem 4.2, p. 583, l. 714: "`D(2, ε(1−|z|))`"
- **Printed:** "`\int_{D(2,\varepsilon(1-|z|))}\log\left|\frac{1-\overline{\zeta}z}{\zeta-z}\right|\,d\mu(\zeta)`".
- **Correct:** `D(z, ε(1−|z|))`: the logarithmic part of (5) is large only near `ζ = z`.
- **Status:** E-11 (certain); M13 N13-2; rv3 (visible as `D(2, …)` on the render); render p. 583.
- **Lean:** `enorm_discKernel_le_split`, `theorem4_2`.
- **TeX:** l. 714: `\int_{D(2,\varepsilon(1-|z|))}` → `\int_{D(z,\varepsilon(1-|z|))}`

### N-43 (G) — proof of Theorem 4.2, p. 583, l. 719–720: "`u₁` is estimated as `Ψ` was in Section 3.5"
- **Printed:** "`The term $u_1$ is estimated as $\Psi$ was in section~3.5, choosing $\varepsilon$ in a suitable way.`"
- **Correct:** the §3.5 argument has to be run twice, with `δ(z) = 1 − |z|`, the radius `ε(1−|z|)` and the inclusions
  `D(z, εδ(z)) ⊂ D(ζ, ε₂δ(ζ))` for `ζ ∈ D(z, εδ(z))`, `ε₂ = 2ε/(1−ε)`, and
  `D(ζ, ε₂δ(ζ)) ⊂ D(w, 2ε₂/(1−ε₂)·δ(w))` for `w ∈ D(ζ, ε₂δ(ζ))`; any `ε` with `2ε₂/(1−ε₂) ≤ λ` works, e.g. `ε = λ/8`
  (`λ ≤ 1/2`). Also needed, and not stated: `∫_{D(a,R)} (1 + log(R/|z−a|))^p dA ≤ 2π(1+2p)^p R²`, and the
  constant `4/(πε²)` of the sub-mean-value step (`(1−|ζ|²)² ≤ 4(1−|ζ|)²`).
- **Status:** M13 N13-4; rv3.
- **Lean:** `lintegral_u1_le`, `lintegral_inner_u1_le`, `setLIntegral_one_add_log_rpow_le`,
  `ball_subset_ball_of_norm_sub_lt`.
- **TeX:** l. 719–720: `choosing\n$\varepsilon$ in a suitable way.` → `choosing\n$\varepsilon$ in a suitable way:
  the argument is run twice, with $\delta(z)=1-|z|$ and the inclusions
  $D(z,\varepsilon\delta(z))\subset D(\zeta,\varepsilon_2\delta(\zeta))$ for $\zeta\in D(z,\varepsilon\delta(z))$,
  $\varepsilon_2=\frac{2\varepsilon}{1-\varepsilon}$, and $D(\zeta,\varepsilon_2\delta(\zeta))\subset
  D(w,\frac{2\varepsilon_2}{1-\varepsilon_2}\delta(w))$ for $w\in D(\zeta,\varepsilon_2\delta(\zeta))$; it suffices
  that $\frac{2\varepsilon_2}{1-\varepsilon_2}\le\lambda$, e.g. $\varepsilon=\lambda/8$ if $\lambda\le1/2$.`

### N-44 (T) — proof of Theorem 4.2, p. 583, l. 733: the definition of `E_w`
- **Printed:** "`with $E_w=\{\zeta=w\in D(\zeta,\varepsilon(1-|\zeta|))\}$`".
- **Correct:** `E_w = {ζ ∈ 𝔻 : w ∈ D(ζ, ε(1−|ζ|))}`, the section used in Fubini. With it,
  `E_w ⊂ D(w, ε/(1−ε)·(1−|w|))`, so `ε/(1−ε) ≤ λ` suffices for `E_w ⊂ D(w, λ(1−|w|))`.
- **Status:** E-12 (certain); M13 N13-3; rv3; render p. 583.
- **Lean:** `measure_Ew_le_localMaximal`.
- **TeX:** l. 733: `E_w=\{\zeta=w\in D(\zeta,\varepsilon(1-|\zeta|))\}` → `E_w=\{\zeta\in\Bbb D:w\in
  D(\zeta,\varepsilon(1-|\zeta|))\}`

### N-45 (S) — Theorem 4.2, p. 583, l. 706–709: any `λ > 0`, no local finiteness, a stronger conclusion
- **Printed:** "`Assume $1<p<\infty$ and let $\mu$ be a positive Borel measure such that $\mu_{\lambda}^*\in L^p(\Bbb
  D)$. Then $\Bbb K[\mu]\in L^p(\Bbb D)$.`"
- **Correct:** the statement holds for every `λ > 0` (`μ*_λ` increases with `λ`; reduce to `λ ≤ 1/2`). No assumption
  that `μ` is locally finite or carried by `𝔻` is needed (local finiteness follows from `μ*_λ < ∞` a.e.). The proof
  gives the stronger `∫|K(z,ζ)| dμ(ζ) ∈ L^p`, hence absolute convergence a.e., and `Δ𝕂[μ] = μ`.
- **Status:** M13 N13-5; rv3 §1.5.
- **Lean:** `theorem4_2`, `theorem4_2_abs`, `measure_lt_top_of_ae_localMaximal_lt_top`.
- **TeX:** none.

### N-46 (T) — p. 583, l. 762: "from which if follows"
- **Printed:** "`from which if follows that $\Bbb K_0[\mu]\in L^1(\Bbb D)$`".
- **Correct:** "from which it follows".
- **Status:** E-23 (certain); M12 N12-12 (M13's N13-11 was the same item, withdrawn); rv3; render p. 583.
- **Lean:** — (the `p = 1` remark is not formalized, section "Not formalized").
- **TeX:** l. 762: `from which if follows` → `from which it follows`

---

## 4.2 The case `p = 2`: Lemma 4.3 (p. 584)

### N-47 (T) — p. 584, l. 769–770: `H(ζ, y)` and `∫_D`
- **Printed:** "`$$\int_D \Bbb K[\mu]^2(z)\,dA(z)=\int_{\Bbb D}\int_{\Bbb D}H(\zeta,y)\,d\mu(\zeta)\,d\mu(\eta)$$`".
- **Correct:** `H(ζ, η)` and `∫_𝔻`.
- **Status:** E-13 (certain); M13 N13-7; rv3; render p. 584.
- **Lean:** `energy_identity`.
- **TeX:** l. 769: `\int_D \Bbb K[\mu]^2(z)\,dA(z)` → `\int_{\Bbb D} \Bbb K[\mu]^2(z)\,dA(z)`; l. 770:
  `D}H(\zeta,y)\,d\mu(\zeta)\,d\mu(\eta)` → `D}H(\zeta,\eta)\,d\mu(\zeta)\,d\mu(\eta)`

### N-48 (G) — p. 584, l. 769–776: the interchange `∫𝕂[μ]² dA = ∬ H dμ dμ` is not absolutely convergent
- **Printed:** the identity of N-47, stated without justification.
- **Correct:** the formal interchange of `∫ dA` with `∬ dμ dμ` is not justified by absolute convergence:
  `∫ |K(z,ζ)||K(z,η)| dA(z)` carries an extra logarithmic factor when `ζ, η` are far apart hyperbolically. The identity
  holds whenever `Δu = μ` has an `L²` solution (equivalently `∬ G dμ dμ < ∞`), by truncation `μ_r = μ|_{|ζ|≤r}`,
  Fatou's lemma, and the pairing `∫ K(·,η) u dA = ∫ G(η,·) dμ`.
- **Status:** M13 N13-6; rv3 (confirmed numerically, rv3 §0).
- **Lean:** `energy_identity`, `energy_identity_lintegral`, `energy_restrict_closedBall`, `ae_tendsto_discSolution_restrict`.
- **TeX:** l. 776–777: `$$\nNext lemma is essentially known` → `$$\n(The interchange of the integrals is justified by
  applying it to $\mu_r=\mu|_{\{|\zeta|\le r\}}$ and letting $r\to1$, with Fatou's lemma and the identity $\int_{\Bbb
  D}K(z,\eta)u(z)\,dA(z)=\int_{\Bbb D}H(\eta,\zeta)\,d\mu(\zeta)$ for an $L^2$ solution $u$ of $\Delta u=\mu$; it is
  not absolutely convergent in general.) Next lemma is essentially known`

### N-49 (S) — proof of Lemma 4.3, p. 584, l. 793–794: "by Green's theorem"
- **Printed:** "`We will prove that $K(z,\zeta)=\Delta_zG(z,\zeta)$. Then, by Green's theorem, $$\align
  H(\zeta,\eta)&=\int_{\Bbb D}\Delta_zG(z,\zeta)\Delta_zG(z,\eta)\,dA(z)=\int_{\Bbb
  D}G(z,\zeta)\Delta^2_zG(z,\eta)\,dA(z)=`" …
- **Correct:** Green's theorem needs a regularization at the poles: `|z−η|² log|z−η|²` is not `C²` at `z = η`. The
  formal proof regularizes `G(·, η)` near `η`. (The printed "`G(ζ,·)` vanishes to first order on `∂𝔻`" is standard
  wording for the Dirichlet data `G = ∂_nG = 0` of the biharmonic problem, i.e. `0 ≤ G(z,η) ≤ π⁻¹(1−|z|)²`; it is not
  a typo, R-04.)
- **Status:** M13 N13-9 (second half only; reclassified S/G by rv3, recorded here as S); rv3.
- **Lean:** `regGreen`, `isFlat_regGreen`, `integral_discKernel_mul_eq_integral_green`, `lemma4_3`.
- **TeX:** l. 794: `by Green's theorem,` → `by Green's theorem (applied to a regularization of $G(\cdot,\eta)$, which
  is not of class $C^2$ at $\eta$),`

### N-50 (E) — p. 584, l. 820–821: the two-sided estimate of `H` misses a square
- **Printed:** "`$$H(\zeta,\eta)\simeq \frac{(1-|\zeta|^2)(1-|\eta|^2)^2}{|1-\overline{\zeta}\eta|^2}.$$`"
- **Correct:** `(32π)⁻¹A ≤ H ≤ (16π)⁻¹A` with `A = (1−|ζ|²)²(1−|η|²)²/|1−ζ̄η|²`. This is what the next display
  (l. 826) uses, and it is the only symmetric form, while `H` is symmetric.
- **Why:** at `ζ = η = r → 1`, `H = (1−r²)²/(16π)` while the printed form is `1−r²`. Proof of the correct form:
  `H = (16π)⁻¹|1−ζ̄η|² f(t)`, `t = 1 − |(ζ−η)/(1−ζ̄η)|² = (1−|ζ|²)(1−|η|²)/|1−ζ̄η|²`,
  `f(t) = (1−t)log(1−t) + t ∈ [t²/2, t²]` on `[0,1]`. Numerically (mpmath, 20 000 pairs) `16πH/A ∈ [1/2, 1]`.
- **Status:** E-04 (certain); M13 N13-8; rv3 (`16πG/A ∈ [1/2, 1]`); render p. 584.
- **Lean:** `biharmonicGreen_comparable`, `l2_criterion`.
- **TeX:** l. 821: `\frac{(1-|\zeta|^2)(1-|\eta|^2)^2}{|1-\overline{\zeta}\eta|^2}.` →
  `\frac{(1-|\zeta|^2)^2(1-|\eta|^2)^2}{|1-\overline{\zeta}\eta|^2}.`

### N-51 (S) — p. 584, l. 829–830: "Its equivalence with the condition `μ*_λ ∈ L²(𝔻)` can be checked directly"
- **Correct:** one direction is Theorem 4.2 with `p = 2`; the other follows from
  `|{z : ζ, η ∈ D(z, λ(1−|z|))}| ≤ C_λ (1−|ζ|²)²(1−|η|²)²/|1−ζ̄η|²` (`λ < 1` needed, so that the discs lie in `𝔻`).
- **Status:** M13 N13-10; rv3 §1.8 (the geometric bound re-derived).
- **Lean:** `l2_criterion_localMaximal`, `volume_setOf_mem_ball_le`.
- **TeX:** l. 830: `can be checked directly as well.` → `can be checked directly as well (one direction is Theorem
  4.2 with $p=2$, the other follows from $|\{z:\zeta,\eta\in D(z,\lambda(1-|z|))\}|\lesssim
  \frac{(1-|\zeta|^2)^2(1-|\eta|^2)^2}{|1-\overline{\zeta}\eta|^2}$).`

The normalization of Lemma 4.3 (`H = 4G` with the printed `K`) is part of N-38.

---

## 4.3 Toeplitz operators, Carleson measures: Theorem 4.4 (p. 585)

### N-52 (T) — p. 585, l. 843: the normalization of the Bergman kernel
- **Printed:** "`Here $B(z,w)=(1-z\overline{w})^{-2}$ is the Bergman kernel for $\Bbb D$.`"
- **Correct:** with the unnormalized area measure `dA` used throughout the paper, the Bergman kernel is
  `π⁻¹(1−zw̄)⁻²`. The printed `T_ν` is `π` times the usual Toeplitz operator, which is why `T_{dA} = π·Id` in N-54.
  It affects only (d).
- **Status:** M14 N14-10 (new in rv7); rv7; render p. 585.
- **Lean:** — ((d) is not formalized).
- **TeX:** l. 843: `is the Bergman kernel for $\Bbb D$.` → `is $\pi$ times the Bergman kernel for $\Bbb D$.`

### N-53 (T) — p. 585, l. 846–847: the Berezin symbol has an undefined `ζ`
- **Printed:** "`$$\tilde\nu(z)=\int_{\Bbb D}\frac{(1-|\zeta|^2)^2}{|1-z\overline{w}|^4}\,d\nu(w).$$`"
- **Correct:** the integration variable is `w`, so `ζ` is free. The Berezin symbol is
  `ν̃(z) = ∫_𝔻 (1−|z|²)²/|1−zw̄|⁴ dν(w)` (up to the constant `1/π`). Reading `ζ = w` instead gives a different
  function; the choice matters for (e) at `p = 1` (N-54).
- **Status:** E-03 (certain); M14 N14-2; rv7 (render l. 847); render p. 585.
- **Lean:** `berezin` (`Defs.lean`, with `ζ` read as `z`).
- **TeX:** l. 847: `D}\frac{(1-|\zeta|^2)^2}{|1-z\overline{w}|^4}\,d\nu(w).` →
  `D}\frac{(1-|z|^2)^2}{|1-z\overline{w}|^4}\,d\nu(w).`

### N-54 (E) — Theorem 4.4, p. 585, l. 850–871: false as printed, because of (d), and of (e) at `p = 1`
- **Printed:** "`For a finite Borel measure $d\nu$ in $\Bbb D$ and $1\le p<\infty$, the following statements are
  equivalent:`" (a) `(1−|z|)^{−2}ν(D(z, λ(1−|z|))) ∈ L^p(𝔻)`; (b) a subharmonic `u ∈ L^p` with `(1−|z|²)²Δu = ν`;
  (c) `ν` is a Carleson measure for `L^q_a`; (d) `T_ν ∈ S_p`; (e) `ν̃ ∈ L^p(𝔻)`. "`The equivalence between (a) and
  (b) is our Theorem~3.1. The equivalence between (a) and (c) can be found in \cite{Lue1} and the equivalence between
  (a), (d) and (e) in \cite{Lue2} and \cite{Zhu}.`"
- **Correct:**
  - (a) ⟺ (b) for `1 ≤ p < ∞` (Theorem 3.1), and (a) ⟺ (c) ([Lue1]; (a) ⇒ (c) is proved here, N-56);
  - (e) ⇒ (a) for every `p ≥ 1`, by `(1−|z|)^{−2}ν(D(z, λ(1−|z|))) ≤ 81ν̃(z)` (`λ ≤ 1`);
  - (a) ⇒ (e) for `1 < p < ∞`, but **not** for `p = 1`;
  - (d) is **not** equivalent to the others for any `p`.
- **Why:**
  - (d): `ν = dA|_𝔻` (finite). (a): `(1−|z|)^{−2}ν(D(z, λ(1−|z|))) = πλ²`; (b): `u = −¼ log(1−|z|²)`; (c) holds;
    (e): `ν̃` is bounded. But `T_ν f = πf` on `L²_a` (expand `(1−zw̄)⁻² = Σ(m+1)z^m w̄^m`:
    `∫ w^n(1−zw̄)⁻² dA(w) = πz^n`), and `π·Id` is not compact, so it lies in no `S_p`.
  - (e) at `p = 1`: `∫_𝔻 (1−|z|²)²|1−zw̄|⁻⁴ dA(z) = 2πΣ_n (n+1)/((n+2)(n+3))|w|^{2n} ≍ 1 + log(1/(1−|w|))`, so
    `ν̃ ∈ L¹` iff `∫ log(1/(1−|w|)) dν < ∞`, while (a) at `p = 1` only says `ν(𝔻) < ∞` (N-57). Formalized
    counterexample: `ν = Σ_k 2^{−k}δ_{1−e^{−2^k}/2}` satisfies (a) for all `λ`, (b), (c), and `∫_𝔻 ν̃ dA = ∞` (each
    atom contributes `≥ 2/81`).
  - For `1 < p < ∞`, (a) ⟺ (e) holds because the Berezin transform is bounded on `L^p(dA)`.
  - What [Lue2], [Zhu] presumably characterize is `T_ν ∈ S_p` by (a) in `L^p(𝔻, dA/(1−|z|²)²)`, the Möbius-invariant
    measure. This is recalled from memory in `SOURCE_DIFFERENCES` E-02 and was **not checked against those sources**;
    the TeX below therefore does not state it.
- **Status:** E-02 (certain); M14 N14-1 and N14-11 (the true half (e) ⇒ (a) for all `p`, rv7 F1); README §1; rv7;
  render p. 585.
- **Lean:** `theorem4_4` (TFAE of (a) for some `λ`, (a) for all `λ`, (b); (e) ⇒ (a) for `1 ≤ p`; (a) ⟺ (e) for
  `1 < p`; (a) ⇒ (c)), `theorem4_4_ea`, `theorem4_4_e_one_counterexample`. (d) and (c) ⇒ (a) are cited results, not
  formalized.
- **TeX:** l. 850–871 (from `\proclaim{Theorem 4.4}` to `(a), (d) and (e) in \cite{Lue2} and \cite{Zhu}.`) are
  replaced by (this also contains N-55 and N-56):
  ```tex
  \proclaim{Theorem 4.4}
  For a finite Borel measure $d\nu$ in $\Bbb D$ and $1\le p<\infty$, the
  following statements are equivalent:
  \roster
  \item"(a)" For some (equivalently, for every) $0<\lambda <1$, the function
  $z\mapsto (1-|z|)^{-2}\nu(D(z,\lambda(1-|z|)))$ belongs to $L^p(\Bbb D)$.
  \item"(b)" There is a subharmonic function $u\in L^p(\Bbb D)$ such that
  $(1-|z|^2)^2 \Delta u=\nu$.
  \item"(c)" The measure $\nu$ is a Carleson measure for the Bergman space
  $L_a^q(\Bbb D)$ with $q$ the conjugate exponent of $p$, that is
  $$
  \int_{\Bbb D}|f|\,d\nu\le C\|f\|_q,\quad f\in L^q_a(\Bbb D).
  $$
  \endroster
  Moreover the condition
  \roster
  \item"(e)" $\tilde\nu\in L^p(\Bbb D)$
  \endroster
  implies (a), (b), (c), and for $1<p<\infty$ it is equivalent to them.
  \endproclaim

  The equivalence between (a) and (b) is our Theorem~3.1. The equivalence
  between (a) and (c) can be found in \cite{Lue1} and the equivalence between
  (a) and (e), $1<p<\infty$, in \cite{Lue2} and \cite{Zhu}. That (e) implies (a)
  follows from $(1-|z|)^{-2}\nu(D(z,\lambda(1-|z|)))\le 81\,\tilde\nu(z)$. For $p=1$,
  (a) does not imply (e): (a) only says that $\nu(\Bbb D)<\infty$, while
  $\int_{\Bbb D}\tilde\nu\,dA\simeq\int_{\Bbb D}\bigl(1+\log\frac{1}{1-|w|}\bigr)\,d\nu(w)$.
  The membership of $T_\nu$ in the Schatten class $S_p$ is not equivalent to
  (a)--(c): for $\nu=dA$ the operator $T_\nu$ is $\pi$ times the identity of
  $L^2_a(\Bbb D)$, which is not compact; see \cite{Lue2} and \cite{Zhu} for the
  trace ideal criterion.
  ```

### N-55 (G) — Theorem 4.4 (a), p. 585, l. 854–855: "For `0 < λ < 1`" is ambiguous
- **Printed:** "`\item"(a)" For $0<\lambda <1$, the function …`".
- **Correct:** "for some" and "for every" `λ` are both meant; they are equivalent by the independence of `λ` in
  Theorem 3.1.
- **Status:** M14 N14-4 (line numbers corrected by rv7 F6); rv7.
- **Lean:** `theorem4_4` (both readings in the TFAE list).
- **TeX:** see N-54 ("For some (equivalently, for every)").

### N-56 (S) — p. 585, l. 869–871: the cited equivalences used here are proved
- **Printed:** (a) ⟺ (c) and (a) ⟺ (e) are cited ([Lue1], [Lue2], [Zhu]).
- **Correct:** (a) ⇒ (c), (a) ⇒ (e) for `1 < p` and (e) ⇒ (a) for all `p` are proved from Lemma 4.1 (via
  `ν̃ ≤ 4∫(1−|ζ|²)²|1−ζ̄z|⁻² dμ_ν`), the pointwise bound `ν_λ ≤ 81ν̃` and the sub-mean-value property, with explicit
  constants. (c) ⇒ (a) is not formalized.
- **Status:** M14 N14-7; rv7.
- **Lean:** `theorem4_4_ac`, `theorem4_4_ae`, `theorem4_4_ea`, `bergmanRatio_le_berezin`, `berezin_le_u2`,
  `lintegral_enorm_le_bergmanRatio`.
- **TeX:** see N-54 (the `81` bound).

### N-57 (S) — Theorem 4.4 (a), p. 585, l. 854–856: at `p = 1`, (a) means `ν(𝔻) < ∞`
- **Correct:** `πλ²/(1+2λ)²·ν(𝔻) ≤ ∫_𝔻 (1−|z|)^{−2}ν(D(z, λ(1−|z|))) dA ≤ π(1+λ)²λ²/(1−λ)²·ν(𝔻)`. In particular (a)
  at `p = 1` holds for every finite `ν`, which is the source of the failure of (a) ⇒ (e) at `p = 1` (N-54).
- **Status:** M14 N14-9; rv7.
- **Lean:** `lintegral_bergmanRatio_le`, `measure_disc_lt_top_of_bergmanRatio`.
- **TeX:** none.

The hypotheses on `ν` and the form of (b) in the formalization are N-100 (D). The lost parenthesis of the printed
label "e)" is print-only (section "Differences between the TeX file and the printed version").

---

## 4.4 The dyadic form (p. 585)

### N-58 (S) — p. 585, l. 881–882: "using the independence in `λ`" is not needed
- **Printed:** "`Then using the independence in $\lambda$, the statement $\mu^*_{\lambda}\in L^p(\Bbb D)$ amounts to say
  that $$\sum^{\infty}_{k=0}2^{-2k}\sum^{2^k}_{j=1}n^p_{kj}<+\infty.$$`"
- **Correct:** for every fixed `λ ∈ (0, 1)`, `μ*_λ ∈ L^p ⟺ Σ 2^{−2k}Σ_j μ(T_{kj})^p < ∞`, with constants depending
  on `λ`, by packing (at most `3364/(1−λ)²` regions meet `D(z, λ(1−|z|))`), Tonelli and Hölder. The appeal to the
  independence of `λ` suggests comparing `μ(D(z, λ(1−|z|)))` with a single `μ(T_{kj})`, which is impossible for
  `λ < 1` (`diam T_{kj} ≈ 2π·2^{−k} > 2λ(1−|z|)`); neighbouring regions are needed.
- **Status:** M14 N14-5; rv7.
- **Lean:** `dyadic_iff` (`lintegral_localMaximal_rpow_le_dyadic`, `dyadic_le_lintegral_localMaximal`).
- **TeX:** l. 882: `using the independence in $\lambda$, the statement` → `for every fixed $0<\lambda<1$ (compare
  $\mu(D(z,\lambda(1-|z|)))$ with the masses of the boundedly many $T_{kj}$ that meet $D(z,\lambda(1-|z|))$), the
  statement`

### N-59 (G) — p. 585, l. 876–881: the origin and local finiteness
- **Printed:** "`Let us call $T_{kj}$, $k=0,1,\ldots$; $j=1,\ldots,2^k$ the usual dyadic regions … and let $n_{kj}$
  denote the mass $\mu(T_{kj})$ of $\mu$ in $T_{kj}$.`"
- **Correct:** the regions cover `𝔻 ∖ {0}` only (`T_{01}` is the punctured disc of radius `1/2`). The equivalence
  needs `μ` finite on compact subsets of `𝔻`: for `μ = ∞·δ₀` the dyadic sum is `0` and `μ*_λ = ∞` on
  `D(0, λ/(1+λ))`. Implicit in "positive (Radon) measure"; minor.
- **Status:** M14 N14-6; rv7.
- **Lean:** `dyadic_iff` (hypothesis `hμ`).
- **TeX:** l. 881: `of $\mu$ in $T_{kj}$. Then` → `of $\mu$ in $T_{kj}$ (these regions cover $\Bbb
  D\setminus\{0\}$, and $\mu$ is finite on compact subsets of $\Bbb D$). Then`

---

## 5. Zeros of holomorphic functions: the classes (p. 586)

### N-60 (G) — p. 586, l. 906–910: "`𝒜₁ = 𝒲₁`" and "`log⁺` can be replaced by `|log|`"
- **Printed:** "`Note that $\Cal A_1(\Bbb D)=\Cal W_1(\Bbb D)$, because as a consequence of the submean value property
  the negative part of a subharmonic function is controlled by the positive part in $L^1$. By the same reason
  $\log^+|f|$ can be replaced by $|\log |f||$ in the definition of $\Cal W_p(\Bbb D)$.`"
- **Correct:** the "negative part controlled by the positive part" is Jensen's lower bound
  `(2π)⁻¹∫₀^{2π} log|f(re^{it})| dt ≥ m log r + log|c|` for `f(z) = cz^m + ⋯`; the sub-mean-value property at `0`
  alone fails when `f(0) = 0`. The `|log|` version of `𝒲_p` also needs `∫₀¹ (log(1/r))^p dr < ∞`.
- **Status:** M15 N15-11; rv7.
- **Lean:** `memW_iff_abs_log`, `memA_one_iff_memW_one`, `MemW.memA_one`, `exists_circleAverage_log_norm_ge`.
- **TeX:** l. 907: `because as a consequence of the submean value property` → `because as a consequence of Jensen's
  formula, $\frac{1}{2\pi}\int_0^{2\pi}\log|f(re^{it})|\,dt\ge m\log r+\log|c|$ if $f(z)=cz^m+\cdots$,`; l. 909:
  `By the same reason $\log^+|f|$ can be replaced by $|\log |f||$` → `By the same reason, and since
  $\int_0^1(\log\frac1r)^p\,dr<\infty$, $\log^+|f|$ can be replaced by $|\log |f||$`

### N-61 (S) — p. 586, l. 912–916: "`f` vanishes exactly at `Z` ⟺ `Δ log|f| = μ`"
- **Correct:** formalized in both directions; the converse (every `u ∈ L¹_loc(𝔻)` with `Δu = μ` is `log|f|` for an
  `f` vanishing exactly at `Z`) gives `log|f| = u` a.e.
- **Status:** M15 N15-12; rv7.
- **Lean:** `IsZeroSeqOf.isWeakLaplacian_log_norm`, `exists_isZeroSeqOf_log_norm_ae_eq`.
- **TeX:** none.

The conventions of the formal classes (`f` holomorphic, `f ≢ 0`) are N-101 (D).

---

## 5.1 Theorem 5.1 (pp. 586–588)

### N-62 (T) — p. 586, l. 920–921: `n_{jk}` for `n_{kj}`
- **Printed:** "`we call $n_{jk}$ the number of points of $Z$ in the dyadic region $T_{kj}$, and
  $N_k=\displaystyle\sum^{2^k}_{j=1}n_{jk}$`".
- **Correct:** `n_{kj}` (`k` the generation, `j` the angle), as in (6), §4.4 and Theorem 5.2.
- **Status:** E-07 (certain, notational); M15 N15-1; rv7; render p. 586.
- **Lean:** `dyadicCount`, `annulusCount`, `DyadicCondition`.
- **TeX:** l. 920: `we call $n_{jk}$ the number` → `we call $n_{kj}$ the number`; l. 921:
  `N_k=\displaystyle\sum^{2^k}_{j=1}n_{jk}` → `N_k=\displaystyle\sum^{2^k}_{j=1}n_{kj}`

### N-63 (S) — proof of Theorem 5.1, p. 587, l. 936: the `𝒜_p` part
- **Printed:** "`The first part is the restatement of Theorem~3.1 in subsection~4.4.`"
- **Correct:** it also uses `μ(T_{kj}) = 2πn_{kj}` (a constant `(2π)^p` in (6)) and both directions of
  `Δ log|f| = μ` (N-61).
- **Status:** M15 N15-13; rv7.
- **Lean:** `dyadicCondition_iff_zeroMeasure`, `dyadicCondition_of_memA`, `exists_memA_of_dyadicCondition`,
  `theorem5_1_A`.
- **TeX:** none.

### N-64 (G) — proof of Theorem 5.1, p. 587, l. 939: "assume without loss of generality that `f(0) = 1`"
- **Correct:** if `f(z) = cz^m + ⋯` with `m ≥ 1`, one divides by `cz^m`. This removes the zeros at the origin and
  changes `∫₀^{2π} log⁺|f(re^{it})| dt` by at most `2π(m log(1/r) + |log|c||)`; harmless because (7) ignores the
  origin and `∫₀¹ (log(1/r))^p dr < ∞`.
- **Status:** M15 N15-3; rv7.
- **Lean:** `exists_jensen` (Jensen's formula with the trailing coefficient, `m log R + C`), `radialCondition_of_memW`.
- **TeX:** l. 939: `and assume without loss of generality that $f(0)=1$.` → `and assume without loss of generality
  that $f(0)=1$ (if $f(z)=cz^m+\cdots$, replace $f$ by $f/(cz^m)$: this removes the zeros at the origin, which lie
  in no annulus of (7), and changes $\int_0^{2\pi}\log^+|f(re^{it})|\,dt$ by at most $2\pi(m\log\frac1r+|\log|c||)$,
  which is harmless since $\int_0^1(\log\frac1r)^p\,dr<\infty$).`

### N-65 (E) — proof of Theorem 5.1, p. 587, l. 940–950: Jensen's comparison fails in both directions
- **Printed:** "`By Jensen's formula, for $r$ close to 1 $$N(r)(1-r)\simeq \int^r_0 \log\frac{r}
  {|\zeta|}\,d\mu(\zeta)=\int^{2\pi}_0\log |f(re^{i\theta})|\,d\theta$$ and hence, $$\int^1_0 N(r)^p
  (1-r)^p\,dr<+\infty$$ which is easily seen to be equivalent to (7).`"
- **Correct:** the equality holds (with `f(0) = 1`), but the two-sided `≃` fails in **both** directions. What holds
  and suffices is the one-sided bound with a larger radius:
  `N(r) log(R/r) ≤ ∫_{|ζ|<R} log(R/|ζ|) dμ = ∫₀^{2π} log|f(Re^{iθ})| dθ ≤ ∫₀^{2π} log⁺|f(Re^{iθ})| dθ` for
  `r < R < 1`. Averaging over `R` in a dyadic interval above `r` then gives (7) directly, which also replaces the
  unexplained "easily seen to be equivalent to (7)" (the passage from a circle-wise bound to the `dr`-integral needs
  either the monotonicity of the circle means or this averaging).
- **Why:**
  - `≲` fails: one zero on `|ζ| = r`; the right side is `0` (`log(r/|ζ|) = 0`), the left side `2π(1−r)`.
  - `≳` fails: one zero at `a = 10⁻³` and `r → 1`; the right side is `≈ 2π·6.9`, the left side `2π(1−r) → 0`.
- **Status:** E-17 (certain; `SOURCE_DIFFERENCES` gives only the first direction); M15 N15-2, strengthened by rv7 G9;
  render p. 587.
- **Lean:** `radialCondition_of_memW` (route: `R` in a dyadic interval above `r`, blueprint M15 §6.1).
- **TeX:** l. 940–950 (from `Set $\mu=2\pi` to `which is easily seen to be equivalent to (7).`) are replaced by
  (composed while compiling; checked: `log(R/r) ≥ R − r > 2^{−k−2}` and `N(r) ≥ 2πN_k` for `r = 1 − 2^{−k−1}`):
  ```tex
  Set $\mu=2\pi\displaystyle\sum_n\delta_{a_n}$, $N(r)=\mu\{|z|\le r\}$, and
  $F(R)=\int^{2\pi}_0\log^+ |f(Re^{i\theta})|\,d\theta$. By Jensen's formula, for
  $0<r<R<1$
  $$
  N(r)\log\frac{R}{r}\le\int_{|\zeta|<R}\log\frac{R}{|\zeta|}\,d\mu(\zeta)
  =\int^{2\pi}_0\log |f(Re^{i\theta})|\,d\theta\le F(R).
  $$
  (The two-sided estimate $N(r)(1-r)\simeq\int_{|\zeta|<r}\log\frac{r}{|\zeta|}\,d\mu(\zeta)$
  fails in both directions.) Take $r=1-2^{-k-1}$, so that $N(r)\ge2\pi N_k$, and
  $R\in I_k=(1-2^{-k-2},1-2^{-k-3})$, so that $\log\frac Rr\ge2^{-k-2}$. Averaging over
  $R\in I_k$ and using Holder's inequality,
  $$
  \bigl(2^{-k}N_k\bigr)^p\le\Bigl(\frac{2}{\pi}\,2^{k+3}\int_{I_k}F(R)\,dR\Bigr)^p
  \le\Bigl(\frac{2}{\pi}\Bigr)^p2^{k+3}\int_{I_k}F(R)^p\,dR,
  $$
  and since the intervals $I_k$ are disjoint,
  $$
  \sum^{\infty}_{k=0}2^{-(p+1)k}N_k^p\le8\Bigl(\frac{2}{\pi}\Bigr)^p\int^1_0F(R)^p\,dR<+\infty,
  $$
  which is (7).
  ```

### N-66 (S) — proof of Theorem 5.1, p. 587, l. 957–965: "(7) implies this"
- **Printed:** "`whenever $\mu$ satisfies $$\int_{\Bbb D}(1-|\zeta|)^2\,d\mu(\zeta)<+\infty,\text{ or
  }\sum_k2^{-2k}N_k<+\infty,$$ and that (7) implies this`".
- **Correct:** true for `p ≥ 1` (`2^{−2k}N_k ≤ 2^{−k}(1 + (2^{−k}N_k)^p)`). The equivalence of the two displayed
  conditions, and the whole sufficiency, need finitely many zeros at the origin (the origin lies in no `T_{kj}` or
  annulus); this is implied by the standing hypothesis "no accumulation points in `𝔻`" (with multiplicities, a point
  repeated infinitely often is an accumulation point of the sequence). A precision, not a gap.
- **Status:** M15 N15-7, reclassified from G to S by rv7 G9.
- **Lean:** `radialCondition_one_of_radialCondition`, `lintegral_one_sub_sq_zeroMeasure_lt_top_iff`.
- **TeX:** l. 964: `and that (7) implies this` → `and that (7) implies this (since
  $2^{-2k}N_k\le2^{-k}(1+(2^{-k}N_k)^p)$)`

### N-67 (S) — proof of Theorem 5.1, p. 587, l. 966–975: the constants of the sufficiency
- **Printed:** "`Moreover (4) implies $$u^+(z)\lesssim \int_{\Bbb D}\frac{(1-|\zeta|^2)^2}{|1-\overline{\zeta}z|^2}
  \,d\mu(\zeta)$$ because $\log s +1-s\le 0$ for $s\le 1$. Then $$\int^{2\pi}_0 u^+(re^{it})\,dt\lesssim \int_{\Bbb
  D}\frac{(1-|\zeta|^2)^2}{(1-r|\zeta|)}\,d\mu(\zeta).$$`"
- **Correct:** with the corrected `K` (N-38), `K(z,ζ) ≤ (2π)⁻¹(1−|ζ|²)²/|1−ζ̄z|²` on `𝔻 × 𝔻`, and the circle average
  is exact: `∫₀^{2π} |1−ζ̄re^{it}|⁻² dt = 2π/(1−r²|ζ|²) ≤ 2π/(1−r|ζ|)`.
- **Status:** M15 N15-5 (the constant part; its diagonal remark is D, N-99, rv7 G9).
- **Lean:** `discKernel_le_poisson`, `lintegral_circle_inv_normSq`, `ofReal_discSolution_le`.
- **TeX:** none.

### N-68 (S) — proof of Theorem 5.1, p. 587, l. 976–985: a dyadic route for the sufficiency
- **Correct:** instead of the distribution function `N(t)`, the formula with `∫₀^r N + N(r)(1−r) + (1−r)⁻¹∫_r^1
  N(t)(1−t)dt` and the continuous Hardy inequality, the formalization discretizes at the dyadic radii
  `r ∈ [1−2^{−m}, 1−2^{−m−1})` and proves two discrete Hardy inequalities for `x_k = 2^{−k}N_k` (left, `p ≥ 1`;
  right, `p > 1`); (7) reads `Σ 2^{−k}x_k^p < ∞`. This avoids `N(t)`, integration by parts in `t`, and
  measurability issues.
- **Status:** M15 N15-14; rv7.
- **Lean:** `tsum_kernel_le_dyadic`, `lintegral_circle_discSolution_le_dyadic`, `hardy_left`, `hardy_right`,
  `exists_memW_of_radialCondition`.
- **TeX:** none.

### N-69 (G) — proof of Theorem 5.1, p. 587, l. 980–985: the sufficiency of (7) fails as argued at `p = 1`
- **Printed:** "`$$\int^{2\pi}_0 u^+(re^{it})\,dt\lesssim \int^r_0 N(t)\,dt+N(r)(1-r)+\frac{1}{1-r}\int^1_r
  N(t)(1-t)\,dt$$ and the result follows using Hardy's and Holder's inequalities.`"
- **Correct:** for `p = 1`, `∫₀¹ (1−r)⁻¹∫_r^1 N(t)(1−t) dt dr = ∫₀¹ N(t)(1−t) log(1/(1−t)) dt`, which (7) at `p = 1`
  (`⟺ ∫ N(t)(1−t) dt < ∞`) does not control: Hardy's inequality for the averaging operator fails at `p = 1`.
  Already the pointwise bound `u⁺ ≲ u₂` loses a logarithm at `p = 1`
  (`∫_𝔻 (1−|ζ|²)²|1−ζ̄z|⁻² dA(z) ≍ (1−|ζ|)² log(1/(1−|ζ|))`). The statement is true: for `p = 1`, (7) coincides with
  (6), and `𝒜₁ ⊂ 𝒲₁` (the paper's own `𝒲₁ = 𝒜₁`).
- **Why:** discrete form: `x_k = 2^k/(k+1)²` has `Σ 2^{−k}x_k < ∞`, but `Σ_m 2^{−m}Σ_{k'} 2^{−k'}x_{m+k'} =
  Σ_n 1/(n+1) = ∞`.
- **Status:** M15 N15-4; rv7 (the discrete counterexample verified).
- **Lean:** `dyadicCondition_one_iff_radialCondition_one`, `theorem5_1_W` (case `p = 1` via `theorem5_1_A`,
  `MemA.memB`, `MemB.memW`).
- **TeX:** l. 985: `and the result follows using Hardy's and Holder's inequalities.\qed` → `and for $p>1$ the result
  follows using Hardy's and Holder's inequalities. (For $p=1$ Hardy's inequality fails, since the last term gives
  $\int_0^1N(t)(1-t)\log\frac{1}{1-t}\,dt$; but for $p=1$ conditions (6) and (7) coincide, and the first part of the
  theorem gives $f\in\Cal A_1(\Bbb D)\subset\Cal W_1(\Bbb D)$ with zero sequence $Z$.)\qed`

### N-70 (G) — p. 588, l. 999: "The only way to have equality above is that all `n_{kj}` are equal"
- **Correct:** true for `p > 1` (strict convexity); for `p = 1` equality always holds.
- **Status:** M15 N15-8 (proposed as T/G); rv7. Recorded as G (implicit hypothesis `p > 1`).
- **Lean:** `annulusCount_rpow_le`, `dyadicCount_eq_of_rpow_eq` (`1 < p`).
- **TeX:** l. 999: `The only way to have equality above` → `For $p>1$ the only way to have equality above`

### N-71 (S) — p. 588, l. 1000–1001: "Only in this case conditions (6), (7) are the same"
- **Correct:** the sufficient direction holds (angularly uniform ⇒ (6) ⟺ (7)). The converse ("only") is a heuristic,
  not a theorem: a sequence can be non-uniform on finitely many annuli, or non-uniform with both series convergent.
- **Status:** M15 N15-9; rv7.
- **Lean:** `dyadicCondition_iff_radialCondition_of_uniform`.
- **TeX:** l. 1000: `Only in this case` → `In this case`

### N-72 (S) — p. 588, l. 1001–1004: "(7) is the necessary and sufficient condition on a sequence of radii"
- **Printed:** "`In particular, (7) is the necessary and sufficient condition on a sequence of radii $r_n$ for the
  existence of $f\in \Cal A_p(\Bbb D)$ (or $f\in \Cal B_p(\Bbb D)$) with zeros $a_n$, $r_n=|a_n|$.`"
- **Correct:** necessity holds for `ℬ_p` (hence `𝒜_p`), since `ℬ_p ⊂ 𝒲_p`. Sufficiency: the paper's intended route
  is deterministic — spread the points of each annulus evenly in angle, so that `n_{kj} ≤ 2^{−k}N_k + 1` and (6)
  follows from (7). The formalization takes the shorter route through Theorem 5.2 on `⊗ Unif[0, 2π]` (announced by
  the paper: "Next we will make this even more precise").
- **Status:** M15 N15-10 and M16 N16-5 (merged); rv5 (the deterministic route), rv7.
- **Lean:** `radialCondition_radii_of_memB`, `radialCondition_iff_exists_memA`, `radialCondition_iff_exists_memB`,
  `exists_memA_of_radialCondition`.
- **TeX:** l. 1004: `$r_n=|a_n|$. Next we will` → `$r_n=|a_n|$ (for the sufficiency, place the points of each
  annulus evenly in angle, so that $n_{kj}\le2^{-k}N_k+1$). Next we will`

---

## 5.2 Theorem 5.2 (p. 588)

### N-73 (S) — p. 588, l. 1007: "a fixed increasing sequence of radii"
- **Correct:** Theorem 5.2 does not need "increasing": only `0 ≤ r_n < 1` and no accumulation in `[0, 1)`. The
  latter is needed: the origin is in no dyadic region, so `r ≡ 0` satisfies (7).
- **Status:** M16 N16-3; rv5.
- **Lean:** `theorem5_2` (hypotheses `hr0`, `hr1`, `hfin`).
- **TeX:** l. 1007: `Let $\{r_n\}$ be a fixed increasing sequence of radii.` → `Let $\{r_n\}\subset[0,1)$ be a fixed
  sequence of radii with no accumulation point in $[0,1)$.`

### N-74 (E) — proof of Theorem 5.2, p. 588, l. 1028–1036: the moment bound
- **Printed:** "`Then $E(n_{kj}^p)\lesssim \displaystyle\sum^p_{l=1}(2^{-k}N_k)^l$ and $$\multline E(X)\lesssim
  \sum^{\infty}_{k=0}\sum^{2^k}_{j=1}\sum^p_{l=1} (2^{-k})^{l+1} N_k^l\simeq\\ \simeq \sum^{p}_{l=1}\int^1_0
  N(r)^l(1-r)^l\,dr\lesssim\int^1_0N(r)^p(1-r)^p\,dr<+\infty.\qed`"
- **Correct:**
  - (i) For real `p ≥ 1`, `Σ_{l=1}^p` is meaningless.
  - (ii) `2^{−2k}(2^{−k}N_k)^l = (2^{−k})^{l+2}N_k^l`; the exponent `l+1` is right only after summing over the `2^k`
    values of `j`, while `Σ_j` is still written.
  - (iii) `Σ_l ∫(N(1−r))^l ≲ ∫(N(1−r))^p` needs a `+1`.

  Correction used: for `n ∼ B(N, q)` with mean `m`, `E(n^p) ≤ (1 + ⌈p⌉!)e²(1 + m^p)` (exponential moment at
  `t = 1/max(1, m)`), hence `E(X) ≤ C_p Σ_k (2^{−k} + 2^{−(p+1)k}N_k^p) < ∞` directly from (7). This differs from
  E-14's proposal `E(n^p) ≤ C_p(m + m^p)` (Lyapunov interpolation); both suffice, ours because
  `Σ_k 2^{−2k}·2^k < ∞` absorbs the constant `1`.
- **Status:** E-14 (certain); M16 N16-1; rv5 (all three points confirmed; the difference of corrections noted); render
  p. 588.
- **Lean:** `lintegral_rpow_sum_le`, `mgf_sum_le`, `lintegral_dyadicCount_rpow_le`, `lintegral_dyadicSum_lt_top`,
  `theorem5_2`.
- **TeX:** l. 1029–1036 (from `$E(n_{kj}^p)\lesssim` to the closing `$$` of the display) are replaced by (l. 1028 ends
  with `Then` and is kept):
  ```tex
  for a variable $n$ with law $B(N,q)$ and mean $m=Nq$ one has
  $E(e^{tn})=(1+q(e^t-1))^N\le e^{m(e^t-1)}$; with $s=\max(1,m)$ and $t=1/s$
  this gives $E(e^{n/s})\le e^{e-1}$, and since $y^p\le1+\lceil p\rceil!\,e^y$
  for $y\ge0$,
  $$
  E(n^p)\le s^p\bigl(1+\lceil p\rceil!\,e^{e-1}\bigr)\le C_p(1+m^p).
  $$
  Hence
  $$
  E(X)\le C_p\sum^{\infty}_{k=0}2^{-2k}\,2^k\bigl(1+(2^{-k}N_k)^p\bigr)
  =C_p\sum^{\infty}_{k=0}\bigl(2^{-k}+2^{-(p+1)k}N_k^p\bigr)<+\infty.\qed
  $$
  ```

---

## 5.3 Hyperbolic stability, Theorem 5.3 (pp. 588–589)

### N-75 (G) — p. 589, l. 1040–1048: hyperbolic stability "is immediate from the characterization in Theorem 5.1"
- **Printed:** "`It is immediate from the characterization in Theorem~5.1 that those of $\Cal A_p(\Bbb D)$ are {\it
  hyperbolically stable}, in the sense that whenever $\{a_n\}$ is such a sequence, and $$\left|\frac{a_n-b_n}{1-
  \overline{a}_nb_n}\right|<\delta,\quad 0<\delta<1$$ then $\{b_n\}$ is also a zero sequence of $\Cal A_p(\Bbb D)$.`"
- **Correct:** the needed geometric fact — a pseudo-hyperbolic `δ`-neighbourhood of `T_{kj}` meets at most `M(δ)`
  regions `T_{k'j'}`, all with `|k − k'| < K(δ)` — and the convexity / exchange-of-sums argument are not given.
  Points `a_n = 0` lie in no `T_{kj}`; they affect only finitely many generations. `0 < δ` is not needed. That
  `b_n ∈ 𝔻` is automatic on paper (`|a − b| ≥ |1 − āb|` when `|b| ≥ 1`); the Lean statement assumes it because
  division by zero is `0` there (added while compiling).
- **Status:** M17 N17-6 (proposed as G/S; recorded as G); rv5 §1.5.
- **Lean:** `zeroSeq_A_hyperbolic`, `DyadicCondition.of_pseudoHyp_lt`, `exists_card_nearSet_le`.
- **TeX:** l. 1041–1042: `It is immediate from\nthe characterization in Theorem~5.1 that` → `It follows from\nthe
  characterization in Theorem~5.1 that`; l. 1048: `then $\{b_n\}$ is also a zero sequence of $\Cal A_p(\Bbb D)$. It
  is also` → `then $\{b_n\}$ is also a zero sequence of $\Cal A_p(\Bbb D)$ (the pseudo-hyperbolic
  $\delta$-neighbourhood of $T_{kj}$ meets at most $M(\delta)$ regions $T_{k'j'}$, all with $|k-k'|<K(\delta)$, so
  (6) for $\{b_n\}$ follows from (6) for $\{a_n\}$ by convexity). It is also`

### N-76 (T) — p. 589, l. 1051: "this later property"
- **Printed:** "`this later property can still be proved using an idea from \cite{Lue3}`".
- **Correct:** "this latter property".
- **Status:** E-23 (certain); M17 N17-7; rv5; render p. 589.
- **Lean:** —
- **TeX:** l. 1051: `this later property` → `this latter property`

The TeX-only `\Bbb B_p` of Theorem 5.3 (l. 1056) is B-02 (section "Differences between the TeX file and the printed
version").

### N-77 (G) — proof of Theorem 5.3, p. 589, l. 1059–1063: `u ∈ L¹(𝔻)` is an unstated step
- **Printed:** "`We will show that if $\mu$ is a positive Borel measure on $\Bbb D$ for which there is $u$, $u^+\in
  L^p(\Bbb D)$, with $\Delta u=\mu$, … Recall from subsection~4.1 the decomposition $v=\Bbb P[v]+\Bbb K[\Delta v]$`".
- **Correct:** the decomposition `u = ℙ[u] + 𝕂[Δu]` used next requires `u ∈ L¹(𝔻)`. This follows from `u⁺ ∈ L^p` and
  `Δu ≥ 0` (the circle means of a subharmonic function increase, the remark of p. 586), so the gap is an unstated step,
  not a missing hypothesis.
- **Status:** M17 N17-5 (its second half, the diagonal of `K`, is D, N-99); rv5 (addition).
- **Lean:** `exists_isWeakLaplacian_posPart_memLp` (hypothesis `IntegrableOn u disc`), `theorem5_3`.
- **TeX:** l. 1062: `and $v^+\in L^p(\Bbb D)$. Recall` → `and $v^+\in L^p(\Bbb D)$. Note that $u\in L^1(\Bbb D)$,
  since the circle means of the subharmonic function $u$ increase and $u^+\in L^1(\Bbb D)$. Recall`

### N-78 (E) — p. 589, l. 1066, 1073, 1084: the constants of §5.3
- **Printed:**
  - (i) "`$$v(0)=\frac{1}{\pi}\int_{\Bbb D}v(\zeta)\,dA(\zeta)+\frac{1}{2\pi}\int_{\Bbb D} \{\log |\zeta|^2+1-
    |\zeta|^2\}\Delta v(\zeta)\,dA(\zeta).$$`";
  - (ii) "`$$u(z)=Q [u](z)+\frac{1}{2\pi}\int_{\Bbb D}\left\{\log \left|\frac{\zeta-z}{1-\overline{\zeta}z}\right|^2+
    \cdots\right\}\,d\mu(\zeta)$$`";
  - (iii) "`$$Q[u](z)=\Bbb P[u](z)+\int_{\Bbb D}|z|^2\left(\frac{1-|\zeta|^2}{|1-\overline{\zeta}z|}\right)^2
    \,d\mu(\zeta).$$`"
- **Correct:** (i) and (ii) need `1/4π` (consequence of N-38). (iii) has **no constant at all**; the correct identity
  is `Q[u](z) = ℙ[u](z) + (4π)⁻¹∫|z|²(…)² dμ` (with the printed normalization of (4) it would be `1/2π`, but then
  `ℙ[u] + 𝕂[μ] ≠ u`).
- **Why:** (i) at `v = |z|²`: `1/2 − 1 ≠ 0` as printed, `1/2 − 1/2 = 0` corrected. (iii): subtract
  `u = Q[u] + (4π)⁻¹∫{log + (1−s)}dμ` from `u = ℙ[u] + 𝕂[μ]`. Symbolic check: `Δ_ζψ_z = π⁻¹(q − P)` for
  `ψ_z(ζ) = (4π)⁻¹|z|²(1−|ζ|²)²/|1−ζ̄z|²`.
- **Status:** E-01 and E-18 (certain); M17 N17-1; rv5 (all three confirmed; numerical check of `(4π)⁻¹` in (iii));
  render p. 589.
- **Lean:** `psiKernel`, `qOp`, `discKernel_eq_add_psiKernel`, `harmonicProj_add_integral_psiKernel`,
  `ae_eq_qOp_add_integral`.
- **TeX:**
  - l. 1066: `v(0)=\frac{1}{\pi}\int_{\Bbb D}v(\zeta)\,dA(\zeta)+\frac{1}{2\pi}\int_{\Bbb` →
    `v(0)=\frac{1}{\pi}\int_{\Bbb D}v(\zeta)\,dA(\zeta)+\frac{1}{4\pi}\int_{\Bbb`
  - l. 1073: `u(z)=Q [u](z)+\frac{1}{2\pi}\int_{\Bbb D}` → `u(z)=Q [u](z)+\frac{1}{4\pi}\int_{\Bbb D}`
  - l. 1084: `Q[u](z)=\Bbb P[u](z)+\int_{\Bbb` → `Q[u](z)=\Bbb P[u](z)+\frac{1}{4\pi}\int_{\Bbb`

### N-79 (T) — proof of Theorem 5.3, p. 589, l. 1090–1093: `ℙ[u]` for `ℙ[u](z)`; `≲` is `≤`
- **Printed:** "`$$v(z)\lesssim \int_{\Bbb D}|z|^2\left(\frac{1-|\zeta|^2}{|1-\overline{\zeta}z|}\right)^2\,d\nu(\zeta)+
  \Bbb P[u]$$ and therefore $v(z)\lesssim Q[u](z)$.`"
- **Correct:** the last term is `ℙ[u](z)`. Since `ℙ[u](z)` may be negative, `≲` with an additive term is not
  meaningful; in fact `v(z) ≤ (4π)⁻¹∫|z|²(…)² dν + ℙ[u](z) ≤ Q[u](z)` (because `log s + 1 − s ≤ 0` and `ν ≤ μ`), with
  `≤` and the constant of N-78.
- **Status:** M17 N17-8 (new in rv5); rv5; render p. 589.
- **Lean:** `ae_discSolution_add_harmonicProj_le_qOp`, `discKernel_le_psiKernel`.
- **TeX:** l. 1090: `v(z)\lesssim \int_{\Bbb D}|z|^2` → `v(z)\le \frac{1}{4\pi}\int_{\Bbb D}|z|^2`; l. 1091:
  `\right)^2\,d\nu(\zeta)+\Bbb P[u]` → `\right)^2\,d\nu(\zeta)+\Bbb P[u](z)`; l. 1093: `and therefore
  $v(z)\lesssim Q[u](z)$.` → `and therefore $v(z)\le Q[u](z)$.`

### N-80 (S) — proof of Theorem 5.3, p. 589, l. 1095–1098: no separate Schur test for `Q`
- **Correct:** `((1−|z|²)/|1−ζ̄z|²)² ≤ 4|1−zζ̄|⁻²` on `𝔻 × 𝔻` (since `|1−ζ̄z| ≥ 1−|z|` and `1−|z|² ≤ 2(1−|z|)`), so
  `Q[u⁺] ≤ (4/π)T(u⁺)` with `T` the operator of Lemma 4.1, and Lemma 4.1 gives the bound for `p > 1`.
- **Status:** M17 N17-4; rv5.
- **Lean:** `qKernel_le`, `ofReal_qOp_le`, `lemma4_1`.
- **TeX:** see N-81.

### N-81 (E) — proof of Theorem 5.3, p. 589, l. 1098–1099: "Schur's lemma can be applied as well" fails at `p = 1`
- **Printed:** "`But Schur's lemma can be applied as well to the kernel above, and since $u^+\in L^p(\Bbb D)$ we obtain
  that $v^+\in L^p(\Bbb D)$, as required.`"
- **Correct:** true only for `p > 1`. For `p = 1` the theorem holds anyway: `ℬ₁ = 𝒜₁` (`𝒜₁ ⊂ ℬ₁ ⊂ 𝒲₁ = 𝒜₁`), and by
  Theorem 5.1 the zero sets of `𝒜₁` are given by (6) with `p = 1`, which is inherited by subsequences.
- **Why:** the kernel `((1−|z|²)/|1−ζ̄z|²)²` is `π` times the Berezin kernel, and
  `∫_𝔻 (1−|z|²)²|1−ζ̄z|⁻⁴ dA(z) ≍ 1 + log(1/(1−|ζ|²))` is unbounded, so the operator is not bounded on `L¹`.
- **Status:** E-08 (certain gap; statement unchanged); M17 N17-2; rv5; render p. 589.
- **Lean:** `theorem5_3` (case `p = 1` via `memB_one_of_memB`, `MemW.memA_one`, `zeroSeq_A_subtype`; case `p > 1` via
  `exists_isWeakLaplacian_posPart_memLp`).
- **TeX:** l. 1098–1099: `But Schur's lemma can be applied as well to the kernel above, and since\n$u^+\in L^p(\Bbb
  D)$ we obtain that $v^+\in L^p(\Bbb D)$, as required.\qed` → `If $p>1$, since
  $\left(\frac{1-|z|^2}{|1-\overline{\zeta}z|^2}\right)^2\le\frac{4}{|1-z\overline{\zeta}|^2}$, Lemma~4.1 and
  $u^+\in L^p(\Bbb D)$ give $v^+\in L^p(\Bbb D)$, as required. (Schur's lemma does not apply for $p=1$, since
  $\int_{\Bbb D}\frac{(1-|z|^2)^2}{|1-\overline{\zeta}z|^4}\,dA(z)$ grows like $\log\frac{1}{1-|\zeta|}$.) If $p=1$,
  then $\Cal B_1(\Bbb D)=\Cal A_1(\Bbb D)$, and condition (6) of Theorem~5.1 is inherited by subsequences.\qed`

---

## References (pp. 590–591)

### N-82 (T) — p. 590, l. 1121: "Coiffman"
- **Printed:** "`\ref\key CMS\by R.\ R.\ Coiffman, Y.\ Meyer and E.\ M.\ Stein`".
- **Correct:** Coifman.
- **Status:** E-24 (certain); M03 T; rv2 (render p. 590); render p. 590.
- **Lean:** —
- **TeX:** l. 1121: `R.\ R.\ Coiffman` → `R.\ R.\ Coifman`

### N-83 (T) — pp. 590–591: other reference data (unverified)
None of these was checked against MathSciNet or the publishers; they are listed so that the corrected version can
verify them, and no TeX change should be made until then.
- `[Zhu]` (l. 1178): printed "Operator theory in the function spaces"; the title is probably "Operator theory in
  function spaces" (from memory).
- `[And]` (l. 1105): "Bull. Soc. Math. France 109 (1985), 135–154"; the journal could be *Bull. Sci. Math.* (2) 109
  (not verified).
- `[Ber]`: no year; the volume differs between print and TeX (B-03).
- `[Lue3]` (l. 1153–1154) "To appear in Complex Variables" and `[Sha]` (l. 1171–1172) "In preparation": status at the
  time of printing; update only with verified data.
- **Status:** E-24 (suspected items); render pp. 590–591.
- **Lean:** —
- **TeX:** none until verified.

The dangling `[Hay]` is N-01.

---

## Formalization divergences

### N-84 (D) — `Δu = μ` is distributional; "subharmonic `u ∈ L^p`"
- **What we do:** `IsWeakLaplacian Ω u μ`: `u ∈ L¹_loc(Ω)` and `∫ u ΔΦ = ∫ Φ dμ` for every test function
  `Φ ∈ C_c^∞(Ω)`, the pairing `∫ Φ dμ` being a Bochner integral. "There is a subharmonic `u ∈ L^p(Ω)` with `Δu = μ`"
  becomes `∃ u, MemLp u p (volume.restrict Ω) ∧ IsWeakLaplacian Ω u μ`; "bounded subharmonic" (Theorem 3.5) becomes
  `|u| ≤ C` a.e. Pointwise values of `u` are never used; mean-value inequalities hold at a.e. `x` (Lebesgue points),
  and for the `L^∞` condition (2) "for all `x`" lower semicontinuity upgrades a.e. to everywhere.
- **Why it is no loss:** since `μ ≥ 0`, such a `u` has a subharmonic representative (Weyl's lemma), and `L^p` does not
  see null sets.
- **Status:** README §2.3; M00 N0-1; M02 N2-2; M09 item 7; M10 N10-5; rv1, rv6, rv8.
- **Lean:** `IsWeakLaplacian`, `IsTestFunction` (`Defs.lean`), `IsWeakLaplacian.exists_harmonic_ae_eq`,
  `forall_le_of_ae_le_of_lowerSemicontinuous`.

### N-85 (D) — "a positive measure on `Ω`" is local finiteness on `Ω`
- **What we do:** statements that conclude something about `μ` assume
  `hμ : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞`. Mass outside `Ω` is invisible to every statement, so `μ Ωᶜ = 0` is not
  assumed (decision of 2026-11-26). Proofs pass to `μ|_Ω`, σ-finite under `hμ`.
- **Why:** the Bochner convention makes `IsWeakLaplacian Ω 0 (∞ • δ_a)` true, so without `hμ` a measure with
  `T₂μ ≡ ∞` would have the solution `u = 0`. The paper's "positive Borel measure on `Ω`" (a Riesz measure, hence
  Radon) contains `hμ`. It is not needed (and not assumed) for Theorem 2.1, Lemma 3.2, the first claims of §2
  (Liouville, `u ≤ 0`, uniqueness), the converse of N-04, Theorem 4.2 and (3) ⇒ Carleson.
- **Status:** README §2.4; M00 N0-1 (= M02 N2-4, merged by rv1); M11 N11-3; M12 N12-9; M06 §8.6; M14 N14-3 (part);
  rv1 F1, rv4 (the `∞ • δ₀` example checked in Lean).
- **Lean:** the hypothesis `hμ` of `theorem3_1`, `theorem3_1_one`, `theorem3_5_ball`, `exists_subharmonic_Lp_iff`,
  `disc_decomposition`, `dyadic_iff`, `theorem4_4`, …; `sigmaFinite_restrict`.

### N-86 (D) — "smooth bounded domain" is a bounded `C²` domain; no tubular neighbourhood
- **What we do:** `IsC2Domain Ω`: bounded, `Ω = {ρ < 0}` with `ρ ∈ C²(E)` and `Dρ ≠ 0` on `{ρ = 0}`; no
  connectedness. Instead of the tubular neighbourhood with a `C^∞` projection (p. 578, l. 409–414) we prove the
  uniform two-sided ball condition by a Taylor estimate and derive only what is used: a closest point exists, the
  outer normal of the exterior ball at `p(x)` is `(p(x) − x)/δ(x)`, the closest-point map is 2-Lipschitz on
  `{δ ≤ R/2}`, and `z(x) = 2p(x) − x` satisfies `|x − z| = 2δ(x)`, `dist(z, Ω) ≥ δ(x)`, `z` measurable.
- **Why it is no loss:** §3 uses only these properties; the paper's `C^∞` (l. 49) and "smooth" (l. 186) are stronger.
- **Status:** README §2.6; M00 N0-2; M05 §7 item 1; rv1, rv2.
- **Lean:** `IsC2Domain`, `IsC2Domain.exists_hasUniformBalls`, `sub_eq_bdist_smul_of_disjoint`,
  `HasUniformBalls.dist_le_two_mul`, `IsC2Domain.exists_reflection`, `isC2Domain_ball`, `isC2Domain_disc`.

### N-87 (D) — `δ(x) = dist(x, Ωᶜ)`
- **What we do:** `bdist Ω = infDist · Ωᶜ`, instead of `dist(x, ∂Ω)`. They coincide on `Ω` for open `Ω`. The value is
  `0` off `Ω` (and everywhere when `Ω = univ`).
- **Status:** M00 N0-4; rv1.
- **Lean:** `bdist`, `bdist_disc`, `bdist_ball`.

### N-88 (D) — maximal functions and potentials: open balls, `ℝ≥0∞`, measurability
- **What we do:**
  - `μ*_α`, `μ*_λ` use open balls and drop the constant of p. 573 (N-05); the suprema over `r ≤ λδ(x)` are over
    `r ∈ (0, λδ(x)]`. With open balls `μ*_λ` is not equal to the closed-ball version but comparable after changing
    `λ` (closed with `λ` ≤ open with `λ' > λ` ≤ closed with `λ'`), which is harmless since Theorem 3.1 quantifies
    over `λ`.
  - `T_α`, `T_λ`, `μ*_α`, `μ*_λ`, counts and sums are `ℝ≥0∞`-valued; for `f : E → ℝ≥0∞`, "`f ∈ L^p(Ω)`" is
    `∫⁻ x in Ω, f x ^ p < ∞` with `p : ℝ`. `edist x y ^ (2 − n)` is `∞` at `y = x` for `n > 2` and `1` for `n = 2`.
  - The paper integrates `μ*_λ` and `T_λμ` without comment on measurability. `μ*_λ` is lower semicontinuous for every
    Borel measure, hence measurable; `T_λμ` appears only inside Tonelli and monotonicity arguments.
- **Status:** README §2.5; M00 N0-3 (with the wording of rv1 F8); M06 §8.6; rv1, rv2.
- **Lean:** `fracMaximal`, `localMaximal`, `rieszPotential`, `localPotential`, `lowerSemicontinuous_localMaximal`,
  `measurable_localMaximal`.

### N-89 (D) — the fundamental solution: sign convention and construction
- **What we do:**
  - One convention: `Γ = fundSol` with `ΔΓ = δ₀`, i.e. `c₂ = +1/2π` and `c_n = −1/((n−2)σ_n)` (the §3.4 convention;
    the paper's §2 uses `c₂ < 0`, N-03). The Green function of the ball has the same sign: `G ≤ 0`,
    `Δ_xG(·, y) = δ_y`, and the solution of Theorem 3.5 is `u = +G[μ] ≤ 0`. §3.6 uses only `|G_Ω|`.
  - `Γ` is obtained from smooth radial regularizations `Γ_ε` (`ΔΓ_ε = η_ε`, radial ODE in `t = ‖x‖²`), and the
    representation `Φ = Γ * ΔΦ` from Green's identity and `‖Γ_ε − Γ‖₁ → 0`, instead of Green's theorem on
    `E ∖ B(x, ε)`; no surface measure on spheres.
  - The mollifier is our own radial profile, not Mathlib's `ContDiffBump`, which is defined through `Nonempty.some`
    and is not provably radial.
- **Status:** README §2.7; M01 N1-1 (= E-19), N1-2, N1-3; M10 N10-6; rv1, rv6.
- **Lean:** `fundSol`, `newtonConst`, `subharmonic_Lp_ae_eq_integral_fundSol`, `ballGreenPotential`.

### N-90 (D) — mean-value inequalities without Green functions of balls
- **What we do:** the Green decomposition in balls (§2: `u = h_R + ∫G_R dμ` with least harmonic majorants; §3.3: sphere
  means, `G_r`, the two averaged kernels) is replaced by smooth radial averages `u * η_R` and the radial test functions
  `ψ_{r,R} = Γ_R − Γ_r`, `Δψ_{r,R} = η_R − η_r`. This gives the mollified Green identity
  `u * η_R − u * η_r = ∫ ψ_{r,R}(· − y) dμ(y)` and, as `r → 0` (Lebesgue differentiation),
  `u * η_R(x) − u(x) = ∫ ψ_{0,R}(x − y) dμ(y)` for a.e. `x`. The kernel `ψ_{0,R} = Γ_R − Γ` has the two properties
  used by the paper's kernels: `≥ 0`, and `≳ ρ^{2−n}` on `ρ ≤ τR` (`≳ log(τR/ρ)` for `n = 2`). In §2,
  `h_R ↔ u * η_R` and `−G_R(x, ·) ↔ ψ_{0,R}(x − ·)`; `h → 0` becomes `|u * η_R(x)| ≤ ‖η_R‖_{p'}‖u‖_p = O(R^{−n/p})`.
- **Why it is no loss:** the paper's averaged formulas are correct (section "Claims checked and found correct"); the
  route only avoids the Riesz decomposition and boundary values of subharmonic functions.
- **Status:** README §2.7; M02 N2-1, N2-2; M07 N7-1; M11 N11-2; rv1, rv4, rv6.
- **Lean:** `twoRadiiKernel`, `meanValueKernel`, `IsWeakLaplacian.ae_mollify_sub_eq_lintegral`,
  `exists_le_meanValueKernel_rpow`, `exists_ae_localPotential_le`.

### N-91 (D) — the result of [CMS, §6] is proved, with tents instead of Carleson windows
- **What we do:** "By [CMS, §6], `A(μ̃)` belongs to `L^p`, `1 < p`, simultaneously with `C(μ̃)`" (p. 574, l. 171–173;
  p. 575, l. 265–267) is not in Mathlib. We prove the direction used,
  `∫ A(ν)^p ≤ C ∫ C(ν)^p` for every s-finite `ν ≥ 0` on `E × (0, ∞)`, `1 < p < ∞`, by Vitali, the tent estimate
  `ν(T̂(O)) ≤ 5ⁿ ∫_O C(ν)`, the Carleson embedding, the Hardy–Littlewood maximal theorem in `L^{p'}` and duality; the
  converse is not needed (for the paper's `μ̃` it is the trivial `μ*_α ≤ T_αμ`). `C(ν)` is defined with the tent
  `T̂(B) = {(y,t) : B(y,t) ⊆ B}` instead of the window `Q(B)`; `T̂(B(c,r)) ⊆ B(c,r) × (0, r]`, so our `C` is smaller
  and the inequality stronger. (The paper itself notes that its `A`, `C` differ from those of [CMS].) The localized
  form is N-15.
- **Status:** README §2.7; M03 (D route, D definition); rv2.
- **Lean:** `carlesonFn`, `tent_ball_subset`, `lintegral_coneIntegral_rpow_le`, `lintegral_le_carlesonFn_mul_nontangential`.

### N-92 (D) — the statements of §2
- **What we do:** a general finite-dimensional inner product space `E` with its Lebesgue measure, `finrank ℝ E = 2` or
  `3 ≤ finrank ℝ E`. "`u ≤ 0`", "`u = 0`" and the representation hold a.e. "The question only makes sense for `n > 2`"
  (l. 134–137; announced on p. 571) is `exists_subharmonic_Lp_iff_of_eq_two` (`∃ u ⟺ μ = 0`) and
  `div_lt_of_lintegral_rieszPotential_rpow_lt_top`. Claims 1–5 use `p : ℝ` (so `p < ∞`, N-02), and the `p = ∞` case
  of claim 5 is stated separately. The combination with Theorem 2.1 (`α = 2`) is
  `exists_subharmonic_Lp_iff_fracMaximal`.
- **Status:** M11 N11-9; rv4.
- **Lean:** the declarations named above; `subharmonic_Lp_plane`, `subharmonic_Lp_newtonian`.

### N-93 (D) — the statement of Theorem 3.1
- **What we do:** (a) is `∃ u ∈ L^p(Ω), IsWeakLaplacian Ω u μ` (N-84), "positive measure on `Ω`" is `hμ` (N-85), and
  "conditions (b), (c) do not depend on `λ`" (l. 223) is encoded by listing (b) and (c) "for some `λ`" and "for all
  `λ ∈ (0, 1)`" in one TFAE. (b) ⇒ (a) is proved by the route of §3.5 for all `1 ≤ p < ∞` (the paper: "when `p > 1`",
  l. 450–451; for `p = 1` it uses (d) and §3.4, which is also formalized): Hölder is trivial and the solution operator
  is bounded on `L¹` by Tonelli.
- **Status:** README §5; M09 items 6–7; rv8.
- **Lean:** `theorem3_1`, `theorem3_1_one`, `section35` (`1 ≤ p`), `section34`.

### N-94 (D) — the statements of Theorems 3.3 and 3.4
- **What we do:** Theorem 3.3: `‖ΔΦ‖_∞` is written as a bound hypothesis `∀ y, |ΔΦ y| ≤ M`. Theorem 3.4: the
  inequality is stated with `lintegral`s in `ℝ≥0∞`, so that it also asserts finiteness. Both for bounded `C²` domains
  (N-86).
- **Status:** M08 item 9; rv8.
- **Lean:** `theorem3_3`, `theorem3_4`.

### N-95 (D) — duality replaced by explicit solution operators
- **What we do:** the duality arguments of §3.4 (Hahn–Banach on `C_c(Ω)`, Riesz representation, "`σ` must be
  absolutely continuous", N-23) and of §3.5 ("In the same way as before it is enough to prove the dual statement",
  l. 535–536) are replaced by the explicit operators `Sμ(y) = ∫_Ω k(x, y) dμ(x)` and `Sf(y) = ∫_Ω k(x, y) f(x) dx`,
  where `k(x, y) = Γ(x − y) − 1_{δ(x) ≤ R₁} h_x(y)` and `h_x` is the second-order Taylor polynomial of `Γ(· − y)` at the
  reflected point `z(x)` (the paper's own kernel of the proof of Theorem 3.3). They solve `Δ(Sμ) = μ`, `Δ(Sf) = f`
  weakly by Fubini and the representation formula, with `‖Sμ‖₁ ≲ ∫δ² dμ` and `‖Sf‖_p ≲ ‖δ²f‖_p` (`1 ≤ p < ∞`), the
  bounds dual to Theorems 3.3 and 3.4. The solution of §3.5 is `u = K(μ) − S(R(μ))` (with the printed `f (= R(μ))`,
  B-01).
- **Status:** README §2.7; M08 items 1 (D part), 7; M09 item 8; rv8.
- **Lean:** `reflKernel`, `solMeasure`, `solFun`, `IsReflection.isWeakLaplacian_solMeasure`,
  `IsReflection.integrable_solMeasure`, `exists_solution_of_memLp`.

### N-96 (D) — Theorem 3.4 by a weighted Schur test
- **What we do:** the paper uses tubular coordinates, Hardy's inequality and `‖∇²Φ‖_q ≃ ‖ΔΦ‖_q` ([Ste, p. 59],
  Calderón–Zygmund). We write `|Φ(x)|δ(x)^{−2} ≤ C∫_Ω δ(x)^{−2} kerBound(x, y)|ΔΦ(y)| dy` (the kernel bounds
  `|k| ≲ δ(x)³|x−y|^{−n−1}` for `|x−y| ≥ 3δ(x)` and `≲ |x−y|^{2−n}`, resp. `1 + log(3δ(x)/|x−y|)`, otherwise) and
  apply the Schur test with weight `δ^{−a}`, `a = 1/(qq')`. The two Schur integrals are
  `∫_Ω δ(x)^{−2}kerBound(x,y)δ(y)^{−b}dy ≲ δ(x)^{−b}` (`b = 1/q`; uses `∫_{B(x,r)∩Ω} δ^{−s} ≲ r^{n−s}`, `0 ≤ s < 1`,
  proved by packing from the uniform ball condition) and `∫_Ω δ(x)^{−2−c}kerBound(x,y)dx ≲ δ(y)^{−c}` (`c = 1/q'`).
- **Why:** no Calderón–Zygmund theory and no Hardy inequality in tubular coordinates are needed (neither is in
  Mathlib); this also bypasses the Taylor slip N-32.
- **Status:** README §2.7; M05 §7 item 2; M08 item 5; rv2, rv8 §A2.
- **Lean:** `kerBound`, `IsReflection.exists_abs_reflKernel_le`, `IsC2Domain.lintegral_bdist_rpow_neg_le`,
  `IsC2Domain.exists_lintegral_kerBound_rpow_le`, `schur_test_weighted`, `theorem3_4`.

### N-97 (D) — Theorem 3.5: the unit ball, and no Green decomposition
- **What we do:** Theorem 3.5 is formalized for the unit ball of `E`, every `n ≥ 2`, fixed `λ ∈ (0, 1)`, `μ` finite on
  compact subsets of `B`, `δ dμ = μ.withDensity (ofReal ∘ bdist B)`. The paper reduces it to the boundedness of the
  Green potential via the decomposition `u = P_Ω[u] + G_Ω[μ]` of a bounded subharmonic function (Riesz decomposition
  and boundary values, not available). Instead:
  - necessity of (2): the a.e. mean-value inequality (N-90) with `R = √λδ(x)` and lower semicontinuity, on any open
    `Ω`;
  - necessity of the Carleson condition: test functions `Φ_ε = ε·convexRamp(w_ζ/ε)`,
    `w_ζ(y) = (1−|y|²)|y−ζ|^{−n}`, `ζ = (1+r)ξ`, with `∫|ΔΦ_ε| ≤ 2∫_B|Δw_ζ| ≲ 1/r`;
  - sufficiency: the explicit Green potential `G[μ]` of the ball (Kelvin reflection), `ΔG[μ] = μ` by Fubini, and the
    split of N-35.

  `n ≥ 2` is used only for `Nontrivial E` and `∫₀ s^{1−n}ds = ∞`. General `C²` domains are N-104.
- **Status:** README §1, §2.7; M10 N10-3, N10-5; rv6 §2.3–2.7.
- **Lean:** `theorem3_5_ball`, `exists_cond2_of_bounded`, `isCarlesonOn_of_bounded`, `isWeakLaplacian_ballGreenPotential`.

### N-98 (D) — the disc: route of the decomposition; "solution in `L^p` iff `𝕂[μ] ∈ L^p`"
- **What we do:**
  - Instead of the orthogonal decomposition / [And] argument, the Green identity `∫Ψ dμ = ∫vΔΨ` is extended to flat
    `Ψ` (vanishing to second order on `∂𝔻`) and applied to `Ψ = K(z, ·)` regularized at `z`
    (`Δ_ζK(z,ζ) = −π⁻¹P(z,ζ)`). `ℙh = h` for harmonic `h ∈ L¹` and the minimality of `𝕂[μ]` are consequences. The
    decomposition holds a.e.
  - "`Δu = μ` has a solution in `L^p(𝔻)` iff `𝕂[μ] ∈ L^p(𝔻)`" (l. 698–700) becomes: (∃ `u ∈ L^p`, `Δu = μ`) ⟺ (the
    integral `∫K(z,ζ)dμ(ζ)` converges absolutely for a.e. `z` and `𝕂[μ] ∈ L^p`), for `μ` locally finite on `𝔻`. The
    convergence clause is necessary in Lean (a divergent Bochner integral is `0`); it is equivalent to
    `∫(1−|ζ|²)²dμ < ∞` (via `K(z,ζ) ≤ −(1−|ζ|²)²/(64π)` for `|z| ≤ 1/4`, `|ζ| ≥ 3/4`).
- **Status:** M12 N12-4, N12-6; rv3 §1.2–1.4.
- **Lean:** `integral_eq_integral_mul_laplacian_of_isFlat`, `regKernel`, `disc_decomposition`,
  `harmonicProj_ae_eq_self`, `discSolution_minimal`, `solution_memLp_iff`, `discKernel_le_neg`.

### N-99 (D) — the value of `K(z, z)`
- **What we do:** `discKernel z z = (1 + |z|²)/4π` is a finite junk value (`Real.log 0 = 0`; on paper
  `K(z, z) = −∞`). Hence `discSolution μ z` is junk at the atoms of `μ`, and equals the Bochner value `0` wherever
  `ζ ↦ K(z, ζ)` is not `μ`-integrable. Atoms are countable, so only Lebesgue-a.e. statements about `𝕂[μ]` are
  meaningful, and all statements are a.e. Where a proof uses `K ≤ (2π)⁻¹(1−|ζ|²)²/|1−ζ̄z|²` (Theorem 5.1, N-67) or
  `K ≤ ψ_z` (Theorem 5.3, N-79), the bound either still holds at the junk value or is used for a.e. `z` with
  `ν{z} = 0`.
- **Status:** M00 N0-6 (new in rv1); M12 N12-13; M15 N15-5 (D part, rv7 G9); M17 N17-5 (second half).
- **Lean:** `discKernel`, `discSolution`, `ae_measure_singleton_eq_zero`, `discKernel_le_poisson`,
  `discKernel_le_psiKernel`.

### N-100 (D) — Theorem 4.4: the hypotheses on `ν` and the form of (b)
- **What we do:** the paper assumes `ν` finite and "in `𝔻`" (l. 851). We assume `ν` finite on compact subsets of `𝔻`
  (used only for (b) ⇒ (a) and for Tonelli); `ν(𝔻ᶜ)` is irrelevant. Each of (a), (c), (e) implies `ν(𝔻) < ∞`
  (`ν̃(z) ≥ (1−|z|²)²ν(𝔻)/16`; `f ≡ 1` in (c)). (b) "`(1−|z|²)²Δu = ν`" is formalized as
  `Δu = (1−|z|²)^{−2}ν|_𝔻`, equivalent because the multiplier is smooth and positive on `𝔻`.
- **Status:** M14 N14-3 (line numbers corrected by rv7 F6); rv7.
- **Lean:** `theorem4_4` (hypothesis `hν`), `measure_disc_lt_top_of_bergmanRatio`.

### N-101 (D) — the classes `𝒜_p`, `ℬ_p`, `𝒲_p`; `log|f| = 𝕂[μ]` a.e.
- **What we do:** `MemA`, `MemB`, `MemW` require `f` holomorphic on `𝔻` and `f ≢ 0`. For `ℬ_p` and `𝒲_p` the printed
  conditions hold for `f ≡ 0` (`log⁺ 0 = 0`), so the exclusion is a choice, harmless since "zero sequence of `f`"
  presupposes `f ≢ 0`; for `𝒜_p` it is automatic on paper (`log|0| = −∞`) but needed in Lean (`log 0 = 0`). The `f`
  obtained from `u = 𝕂[μ]` satisfies `log|f| = u` a.e. (the paper: everywhere, `𝕂[μ]` being a genuine subharmonic
  function); the circle integrals of `log⁺|f|` and `u⁺` then agree for a.e. `r`, which suffices for the
  `dr`-integral in `𝒲_p`.
- **Status:** M00 N0-5 (new in rv1); M15 N15-6 (reclassified D by rv7 G9).
- **Lean:** `MemA`, `MemB`, `MemW`, `IsZeroSeqOf`, `exists_isZeroSeqOf_log_norm_ae_eq`, `ae_circle_of_ae_disc`.

### N-102 (D) — angles in `(0, 2π]`
- **What we do:** `T_{kj}` uses angles in `((j−1)2^{1−k}π, j2^{1−k}π]`, and `arg02pi ∈ (0, 2π]` sends `θ = 0` to `2π`
  (the last arc). For `θ_n` uniform on `[0, 2π]`, `P(θ_n ∈ arc_{kj}) = 2^{−k}` exactly. No change of content.
- **Status:** M16 N16-2; rv5 §1.3.
- **Lean:** `arg02pi`, `dyadicRegion`, `measure_preimage_arcSet`.

### N-103 (D) — §5.3 without the automorphism argument
- **What we do:** the proof of Theorem 5.3 evaluates `v(0)` for `v = u ∘ φ_z`, a pointwise value of a function defined
  only a.e. We use instead the extended Green identity (N-98) for the flat function
  `ψ_z(ζ) = (4π)⁻¹|z|²(1−|ζ|²)²/|1−ζ̄z|²`, `Δψ_z = π⁻¹(q(z,·) − P(z,·))`, which gives the corrected `Q`-identity of
  N-78 for **every** `z ∈ 𝔻`; the paper's display `u = Q[u] + …` is recovered a.e.
- **Status:** M17 N17-3; rv5 §1.6.
- **Lean:** `psiKernel`, `isFlat_psiKernel`, `laplacian_psiKernel`, `harmonicProj_add_integral_psiKernel`,
  `ae_eq_qOp_add_integral`.

### N-104 (D) — Theorem 3.5 for bounded `C²` domains, without the Green function
- **What we do:** the paper reduces Theorem 3.5 to the boundedness of the Green potential, with the estimates of `G_Ω` and
  `P_Ω` cited from [Swe] and the Green decomposition of a bounded subharmonic function. `theorem3_5` proves the same
  equivalence for bounded `C²` domains (`IsC2Domain`; the paper says "smooth") with neither of them:
  - *sufficiency.* `u(y) = ∫_Ω k(x, y)dμ(x)` with `k(x, y) = Γ(x − y) − Γ(z(x) − y)`, where `z(x) ∉ Ω` is the reflected point
    of the proof of Theorem 3.3 (for `x` far from `∂Ω`, any point far from `Ω`). As a function of `y`, `Δk(x, ·) = δ_x` on
    `Ω`. `k` does not vanish on `∂Ω` as `G_Ω` does, but by the interior and exterior ball conditions
    `||z(x) − y|² − |x − y|²| ≲ δ(x)(δ(y) + (δ(x) + |x − y|)²)`, so away from the diagonal
    `|k(x, y)| ≲ δ(x)(δ(y)|x − y|^{−n} + |x − y|^{2−n})`. The first term is the size of `G_Ω` and gives (3); the second one
    is integrable against a Carleson measure `δ dμ`, uniformly in `y`, because `n − 2 < n − 1`. Near the diagonal (2) is used
    as in N-35;
  - *necessity of the Carleson condition.* For `w ∈ C²(ℝⁿ)` with `w ≤ 0` off `Ω`, a solution `|u| ≤ M` gives
    `∫w⁺dμ ≤ 2M∫_Ω|Δw|` (convex ramps of `w` as in N-97, mollified). Take `w = −χρ`, `ρ` the defining function, `χ` a cut-off
    of `B(ξ, 2r)`: `w ≳ δ` on `B(ξ, r) ∩ Ω` and `∫_Ω|Δw| ≲ r^{n−1}`;
  - *necessity of (2)*: `exists_cond2_of_bounded` (N-97), which was already proved for any `Ω`.
- **Why it is no loss:** the statement is the one of the paper, for a larger class of domains (`C²`, not necessarily
  connected). The reduction of the paper is correct. Only the ball condition and `ρ ∈ C²` are used: no regularity up to the
  boundary of solutions of the Dirichlet problem.
- **Status:** M18; rv10 (plan and statements, with numerical tests of the inequalities), rv11 (code).
- **Lean:** `theorem3_5`, `IsC2Domain.exists_isFarReflection`, `reflectedKernel`,
  `IsFarReflection.exists_abs_reflectedKernel_le_far`, `IsFarReflection.exists_enorm_reflectedKernel_le_near`,
  `IsFarReflection.isWeakLaplacian_reflectedPotential`, `IsWeakLaplacian.lintegral_le_of_nonpos_compl`,
  `IsC2Domain.isCarlesonOn_of_bounded`.

---

## Not formalized

From the blueprint README §1 (scope decided with the author on 2026-11-25) and §4:

- **Scope.** §§2–3 are formalized in general dimension `n = finrank ℝ E ≥ 2` (Theorem 2.1 for `0 < α < n`); Theorem
  3.1, Lemma 3.2, Theorems 3.3 and 3.4 for bounded `C²` domains (N-86); Theorem 3.5 for the unit ball (N-97) and,
  since December 2026, for bounded `C²` domains (N-104);
  Theorem 4.4 in the corrected form of N-54. Everything else in §§2–5, including the unnumbered claims of the text,
  is in scope.
- **Theorem 4.4 (c) ⇒ (a)** ([Lue1]) and **(d)** ([Lue2], [Zhu]): cited results, not formalized; (d) is false as
  printed (N-54).
- **The `p = 1` remark at the end of §4.1** (`ℙ₀`, `𝕂₀`, minimal in `L²(𝔻, (1−|ζ|²)dA)`; l. 742–763): the kernels are
  only described through cited estimates ([And], [Pas]); the conclusion is a case of Theorem 3.1 (`p = 1`). With the
  stated estimates, `∫_𝔻 |1−ζ̄z|^{−3} dA(z) ≍ (1−|ζ|²)^{−1}`, so `‖u₂‖₁ ≍ ∫(1−|ζ|²)² dμ`, consistent with the claim
  (M12 N12-11, rv3).
- **Remarks citing H. Shapiro** ([Sha], p. 579, with the condition of N-24 on more general domains), the extensions to
  measures, distributions and strongly elliptic operators mentioned in §1, and the `i∂∂̄u = θ` generalization of [Ort].
- **The open problem** of describing the zero sequences of `ℬ_p` (p. 588) is a statement of an open question, not a
  claim.

---

## Rejected or withdrawn candidates

Claims made by one agent and refuted or withdrawn by another are kept here, because they mark places that look wrong
but are not.

### R-01 — p. 578: "the near-field bound of Theorem 3.3 needs `dist(z, Ω) ≳ δ(x)`, which the paper leaves implicit" (M08 item 2)
Rejected (rv8 F3). The paper states the property itself right after the proof (p. 579, l. 442–445: "a point `z`
outside `Ω` such that the distance of `z` to the boundary of `Ω` is comparable to `|z − x|`"). M05's construction gives
`dist(z, Ω) ≥ δ(x) = |z − x|/2`.

### R-02 — p. 575: "the upper bound of N-09 fails for `λ = 1` because `{x : |x−y| < δ(x)}` contains a cone of size `≃ 1`" (M06 §8.4)
Rejected (rv2 F1). In the half-space model the region is the paraboloid `{|x'|² < 2ηx_n − η²}`, whose part with
`x_n ≤ 1` has volume `≍ η^{(n−1)/2} → 0`. The bound fails at `λ = 1` for `n ≤ 5` but holds at a flat piece for
`n ≥ 6`. The claim is not used.

### R-03 — §2: "`max(Γ, −1)` is a bounded counterexample at `p = ∞`" (M02 N2-3)
Rejected (rv1 F3, rv4 §1.5). `max(Γ, −1) = Γ * σ`, `σ` the normalized surface measure of the sphere `{Γ = −1}`
(Newton's theorem): a Newtonian potential, `≤ 0`, with harmonic part `0`, consistent with every claim of §2. The
counterexamples are the constants (N-02).

### R-04 — Lemma 4.3, p. 584: "'`G(ζ, ·)` vanishes to first order on `∂𝔻`' is a typo" (first half of M13 N13-9)
Rejected (rv3). It is standard wording for the Dirichlet data `G = ∂_nG = 0` of the biharmonic problem, which is what
`0 ≤ G ≤ π⁻¹(1−|z|)²` says. Only the regularization remark survives (N-49).

### R-05 — Theorem 5.2: "the formal statement needs `[IsProbabilityMeasure P]`" (M16 N16-4)
Withdrawn (rv5 F3). The paper's `P` is a probability, and the pinned `theorem5_2` needs no such instance (it follows
from `iIndepFun θ P`). No divergence.

### R-06 — the remark after Theorem 3.4: "the converse direction is not derived in the paper" (first version of M09 item 5)
Overstated (rv8 F4). It follows in one line from `μ(B(x, τδ(x)/2)) log 2 ≤ Ψ(x)`; the genuine omission is the range of
`λ` (N-33).

### R-07 — §2: "every claim of §2 fails for `p = ∞`" (first version of M11 N11-1)
Too strong (rv4 F5). The final characterization, the exponent claim and the converse survive at `p = ∞` (N-02).

### R-08 — Lemma 3.2: "the identification of the previous integral with `∫_{Γ(x)} t^{−n}dμ̃` misses the factor `n − 2`" (`SOURCE_DIFFERENCES` E-16)
Reworded (rv2 F9). "The previous integral" is `∫₀^ε t^{1−n}μ(B(x,t))dt`, which does equal `A(μ̃)(x)` on `B(0,ε)`; the
certain errors are the boundary term and the variable name (N-13).

---

## Claims checked and found correct (no entry)

- p. 573: `u ≤ h_R ≤ h_{R'} ≤ 0` for `R ≤ R'`; `G_R(x,y) → c_n|x−y|^{2−n}` (`R^{n−2}|y|^{2−n}|x−y'|^{2−n} ∼ R^{2−n}`)
  and `→ ∞` for `n = 2`; monotone convergence applies (M11 N11-7, rv4).
- p. 573: "`|u(x)|` dominates `|x|^{2−n}`, so `p > n/(n−2)`": strict, with logarithmic divergence at `p = n/(n−2)`
  (M11 N11-6, rv4).
- p. 575: the tail estimate `∫_{|x|≥3ε} C(μ̃)^p ≲ ε^{n−p(n−2)}μ(B(0,2ε))^p` (M04 item 7, rv2).
- pp. 574–575, 577, 580: `δ(x) ≃ δ(y)` for `|x−y| ≤ λδ(x)` (constants `1 ± λ`); the inclusions of §3.5 with
  `ε = 2τ/(1−τ)` and `2ε/(1−ε) = λ`; the Hölder–Fubini argument of §3.5 (M05 §7 item 5, M09 item 4, rv2, rv8).
- pp. 576–577: the averaged mean-value formulas for `n ≥ 3` and `n = 2`, and the positivity and monotonicity of
  `1 + (n/2−1)xⁿ − (n/2)x^{n−2}` and `log(1/x) + ½(x²−1)` on `(0,1)` (M01 N1-4, rv1, rv6).
- p. 578: the Taylor constants `3δ(x)`, `5δ(x)²` (correct, not sharp; the exact ones are `2δ`, `2δ²`) and the far bound
  `|G − h| ≲ δ³/|x−y|^{n+1}` (M08 item 3, rv8).
- p. 574: "In particular, conditions (b), (c) do not depend on `λ`" follows from the full cycle of implications (M06
  §8.7, rv2).
- p. 582: estimate (5) as printed (constant `4/π` suffices; M12 N12-2, rv3), and the kernel of `ℙ` (E-01, numerical).
- p. 584: the final `L²` criterion has the squares (rv3 §1.8); the citation `[Bell]` exists (rv3).

---

## Differences between the TeX file and the printed version

Source: `fixed/SOURCE_DIFFERENCES.md` §2–3. The corrected version starts from the TeX file, so it must adopt the
printed text wherever the print is right. Here "Printed" cannot be quoted from the TeX; it was read off the render.

- **B-01** (p. 580, l. 529): printed `f (= R(μ))`, TeX `$f$ $(=K(\mu))$`. The print is right: `ΔK(μ) = μ + R(μ)` and
  the solution is `u = K(μ) − w` with `Δw = R(μ)` (M08 item 8, M09 item 8, rv8; render p. 580). **TeX:** l. 529:
  `given a function $f$ $(=K(\mu))$ with` → `given a function $f$ $(=R(\mu))$ with`.
- **B-02** (p. 589, l. 1055–1056): printed `ℬ_p` on both sides of Theorem 5.3, TeX `$\Bbb B_p(\Bbb D)$` (never
  defined) in the conclusion (= E-06; render p. 589). **TeX:** l. 1056: `sequence of $\Bbb B_p(\Bbb D)$.` → `sequence of
  $\Cal B_p(\Bbb D)$.`
- **B-03** ([Ber], l. 1114–1115): printed "Lecture Notes in Math. 1277, Springer-Verlag, pp. 42-55", TeX `\vol 1276`
  without publisher. A web search of Berndtsson's publication list places the paper in *Complex Analysis II*
  (Maryland 1985–86), LNM **1276**, and gives the title word "estimates"; not verified, and no year in either version.
  **TeX:** add the publisher; keep or change the volume and add the year only after verification (N-83).
- **B-04** ([Mas], l. 1155–1156): printed "Complex Variables 31 (1996), 193-211", TeX "Preprint 1995". **TeX:**
  `in the unit ball\paperinfo Preprint\yr 1995\endref` → `in the unit ball\jour Complex Variables\vol 31\yr
  1996\pages 193--211\endref`.
- **B-05** ([Ort], l. 1160–1161): printed "to appear in Ark. Mat.", TeX "Preprint 1995". The published version is
  reportedly "Zero sets of holomorphic functions in the bidisk", Ark. Mat. 36 (1998), 103–117 (web search, not
  verified). **TeX:** `in the bidisc\paperinfo Preprint\yr 1995\endref` → `in the bidisc\paperinfo To appear in Ark.\
  Mat.\endref` (or the verified published data).
- **B-06** ([Lue1], l. 1149): TeX `Prod.\ Edinburgh`, printed "Proc. Edinburgh". **TeX:** l. 1149: `\jour Prod.\
  Edinburgh` → `\jour Proc.\ Edinburgh`.
- **Editorial** (`SOURCE_DIFFERENCES` §3): the printed grant number is "PB95-0956-C02-02" (TeX l. 21:
  `PB92-0804-C02-02`; adopt the print); the running head prints "OF" (TeX l. 15: "to"); the print adds the received
  dates; "disk"/"disc" and capitalization of cross-references follow the journal style. The printed label "e)" of
  Theorem 4.4 lost its parenthesis in print only (M14 N14-8, rv7; render p. 585); the TeX `\item"(e)"` is right.

---

## Log of issues found during the Lean implementation

### I-01. `ofReal_rpow_two_sub_le` (M04, `Lemma32.lean`): frozen helper false as parsed

- *Problem.* The frozen statement read `ofReal d ^ (2 - m) ≤ ofReal (m - 2) * ∫⁻ t in Ioo d ε, ofReal (t ^ (1 - m)) + ofReal ε ^ (2 - m)`;
  the binder of `∫⁻` extends over the trailing summand, so for `m = 3`, `d = ε = 1` it says `1 ≤ 0`.
  A Lean-precedence slip in the scaffold, not an error of the paper (the intended inequality is E-16's corrected display).
- *Change (approved by the coordinator).* The integral is parenthesised; same name, no other change
  (`scripts/check_statements.py`, `APPROVED`). Found by the implementation agent of T08.

### I-02. `Zeros.exists_harmonicOnNhd_ae_eq` (M15, `Zeros/LogModulus.lean`): unused hypothesis

- *Problem.* The frozen helper carried `hfin : ∀ r < 1, {i | ‖a i‖ ≤ r}.Finite`, which its proof never uses
  (the finite set `F` is supplied by `hF`); the unused-variables linter flags it.
- *Change (approved by the coordinator).* `hfin` dropped (statement strengthened); its caller
  `exists_continuousOn_ae_eq` updated. Found by the implementation agent of T23.

### I-03. `Disc.lintegral_inner_u1_le` (M13, `Disc/Theorem42.lean`): unnecessary hypothesis

- *Problem.* The frozen helper assumed `ζ ∈ 𝔻`; the estimate holds for every `ζ` (for `|ζ| ≥ 1` the domain of
  integration is empty), and the proof used the hypothesis only through a step that does not need it.
- *Change (approved by the coordinator).* Hypothesis dropped, `ζ` explicit; the caller in `lintegral_u1_le`
  updated. Found by the implementation agent of T19.

### I-04. `IsRadonOn.sigmaFinite` (M00, `Basic.lean`): unused instance argument

- *Problem.* The frozen helper carried `[OpensMeasurableSpace E]`, which its proof (through
  `sigmaFinite_of_null_compl`) never uses; the `unusedArguments` linter of `#lint` flags it.
- *Change (quality pass).* The instance argument is dropped (statement strengthened); the callers are unchanged
  (the instance was inferred). Found by `#lint in BrunaOrtegaCerda` in the final quality pass.

### I-05. `mollifier_le_div_volume` (M01, `Foundations/Mollifier.lean`): unused instance argument

- *Problem.* The frozen helper carried `[Nontrivial E]`, which its proof never uses (the bound
  `η_R ≤ c_E R^{−n}` and `vol(B̄(0, R)) = Rⁿ vol(B(0, 1))` hold in every dimension); the `unusedArguments`
  linter of `#lint` flags it.
- *Change (quality pass).* The instance argument is dropped (statement strengthened); its only caller is
  unchanged. Found by `#lint in BrunaOrtegaCerda` in the final quality pass.

### I-06. `exists_pos_le_of_isCompact` (M05, `Domain/Balls.lean`): duplicate of a Mathlib lemma

- *Problem.* The frozen generic helper (a function continuous and positive on a compact set has a positive lower
  bound there) is Mathlib's `IsCompact.exists_forall_le'` with the same hypotheses and conclusion.
- *Change (quality pass, Q1).* The helper is removed; its two callers (`IsC2Domain.exists_hasUniformBalls` in
  `Domain/Balls.lean`, `exists_isCompact_approx_support` in `Section35Kernel.lean`) use
  `IsCompact.exists_forall_le'`. Found by a library search over the project lemmas whose statements use only
  Mathlib notions.

### I-07. `ae_tendsto_mollify_of_locallyIntegrable`, `ae_tendsto_mollify` (M01, `Foundations/Mollifier.lean`): unused instance argument

- *Problem.* After I-05 the Lebesgue differentiation theorem for the mollifier no longer uses `[Nontrivial E]`
  (it was needed only to call `mollifier_le_div_volume`); the `unusedArguments` linter of `#lint` flags
  `ae_tendsto_mollify_of_locallyIntegrable` and then `ae_tendsto_mollify`.
- *Change (quality pass).* The instance argument is dropped from both (statements strengthened); the callers
  (`MeanValue.lean`, `Section2.lean`) are unchanged. Found by `#lint in BrunaOrtegaCerda` in the final quality pass.

### I-08. `Ball/Carleson.lean`, `Ball/Necessity.lean` (M10): helpers generalized or made public for M18

- *Reason.* The proof of (3) ⟺ Carleson on the ball holds, with small changes, on every bounded `C²` domain.
- *Change (approved by the coordinator).* `Domain/Carleson.lean` has the general lemmas (`IsCarlesonOn.cond3`,
  `isCarlesonOn_of_cond3`, …). The five public helpers of `Ball/Carleson.lean` for the ball
  (`IsCarlesonOn.exists_measure_ball_inter_le`, `cond3_of_isCarlesonOn`, `measure_ball_inter_le_of_cond3`,
  `withDensity_ball_lt_top_of_cond3`, `isCarlesonOn_of_cond3`) and its private ones are removed or replaced by them, and the main
  theorem `isCarlesonOn_iff_cond3`, whose statement is unchanged, is the case of the ball. Four private lemmas on the scaled
  ramp in `Ball/Necessity.lean` are now public. `unitCut` moved from `Section35Kernel.lean` to `Foundations/UnitCut.lean`, a
  `module` file; its statements are unchanged.

### Port to Lean v4.37.0-rc2 (2026-12-25)

- The files of this library were already ported in https://github.com/joaquimortega/MR2714969 (commit `d3f1e19`), and they were taken from
  there: 14 files changed, only in proofs, imports and comments. No statement and no definition changed, and the challenge file
  was the same before Theorem 3.5 was added. 18 numeric projections (`x.2`) became `x.property` or `x.val` (a new linter of Mathlib).
- One notion changed in Mathlib: `MemLp` is now defined through `inhmgELpNorm`, which differs from the old definition only at the
  exponent `0`. The main statements have exponents `ENNReal.ofReal p` with `p > 0`, or positive constants.
