# Statement review (2026-10-28, updated 2026-10-29)

Scope: the statement surface `Challenge.lean`, i.e. the 36 definitions and 11 theorems listed in
`comparator.json`, checked against CKL-RIG (arXiv:2610.03900) and CKL-JS (arXiv:2610.03899), v1:

* §1: namespace `StableRigidity` (15 definitions, 7 theorems; CKL-RIG Theorem 1.1);
* §2: the design record of the spectral part, written before it was formalized (kept for the
  reasoning; its draft and plan are superseded by `Challenge.lean` and `PansuC2/Spectrum/`);
* §3: namespace `JacobiSpectrum` (21 definitions, 4 theorems; CKL-JS Theorem 1.3, including the
  kernel added on 2026-10-29);
* §4: the re-check of 2026-10-29 (this file against the current surface and the preprints).

Proofs are not reviewed here; they are checked by `lake comparator` (Lean kernel, nanoda, con-ron;
axioms `propext`, `Classical.choice`, `Quot.sound`).

Method: a fresh review pass that saw only `Challenge.lean`, `comparator.json`, the README and the two
preprints (not the proofs, not the development history), plus our own checks of the points listed
below. "Checked" means checked by hand against the source or in Lean; "believed" means standard but
not verified here.

## 1. Verdicts on the current surface

| declaration | source | verdict |
|---|---|---|
| `Heis`, `herm`, `heisMul` | CKL-RIG §2.1 | faithful: `(z,t)(w,s) = (z+w, t+s+Im⟨z,w⟩)`, `⟨z,w⟩ = Σ z_j w̄_j` |
| `heisDil` | CKL-RIG §2.2 | faithful: `δ_r(z,t) = (rz, r²t)` |
| `horLift`, `divergence` | CKL-RIG §2.2 | faithful: `(w, Im⟨z,w⟩) = Σ a_jX_j + b_jY_j`; Euclidean divergence = Riemannian divergence of `g_Θ` (volume `dz dt`) |
| `IsAdmissibleField`, `horizontalPerimeter` | CKL-RIG §2.2 | faithful, documented deviation: De Giorgi definition; equals `∫_Σ |N_H| dσ` for `C²` boundaries (standard, FSSC; proved in the development in chart form, `horizontalPerimeter_eq_Pc`); no normalization constant |
| `HasC2Boundary` | CKL-RIG §1 | faithful, documented equivalent (local sublevel sets with `df ≠ 0` ⇔ local `C²` graphs, by the implicit function theorem) |
| `IsVolumePreservingVariation`, `perimeterAlong` | CKL-RIG §3.1 | faithful, documented: jointly `C^∞` families with `Ψ₀ = Id`; same germs at `τ = 0` as the source's families of diffeomorphisms of a neighbourhood |
| `IsVolumePreservingStable` | CKL-RIG §1 | faithful, documented deviation: extra differentiability conjuncts (block `deriv`'s junk value), proved removable by `isVolumePreservingStable_iff` |
| `pansuProfile`, `pansuBall`, `pansuSphere` | CKL-RIG §2.1 | faithful: `h_P(r) = (arccos r + r√(1−r²))/2`, `𝔅 = {|z| < 1, |t| < h_P(|z|)}`, `𝒮 = ∂𝔅` |
| `pansuSphere_eq` | — | sanity lemma for `pansuSphere`, labelled as not a source result |
| `stable_rigidity` | CKL-RIG Thm 1.1 (ii) ⇒ (i) | faithful, same hypotheses as the source (`n ≥ 2`, bounded nonempty open, `C²` boundary) |
| `stable_rigidity_radius` | CKL-RIG Thm 1.1, addendum; Lemma 3.1 | faithful, partial (documented): radius `2n(2n+2)|Ω|/((2n+1)P_H(Ω)) = 2n/h`; `H_Σ = h` not stated. Checked: `r = 1` for `𝔅`; the junk values of `toReal` and division would force `r = 0`, contradicting `0 < r` |
| `pansu_stable` | CKL-RIG Thm 1.1 (i) ⇒ (ii); CKL-JS Cor 1.4 | faithful, stated for the bounded side `a·δ_r(𝔅)` (arbitrary `Ω` via the next two theorems); also asserts the hypotheses of `stable_rigidity` for it (non-vacuity) |
| `isVolumePreservingStable_iff` | CKL-JS Thm 1.1, Prop 2.6 (regularity) | faithful as a regularity statement |
| `eq_transDil_pansuBall_of_frontier` | implicit in CKL-RIG Thm 1.1 | faithful, labelled as not a source result; true for every `n` (an open `Ω` with `∂Ω = 𝒮` is a union of components of `ℍⁿ ∖ 𝒮`, and `𝔅` is the only bounded one); boundedness is needed (the exterior) |
| `stable_iff_pansu` | CKL-RIG Thm 1.1 (i) ⇔ (ii) | faithful; hypotheses exactly those of the source; no hidden weakening |

Checked in Lean: the measure on `EuclideanSpace ℂ (Fin n) × ℝ` is `volume.prod volume` with the
Haar measure normalized by `Re⟨·,·⟩` (Lebesgue `dz dt`); `∞` in `ContDiff ℝ ∞` is `C^∞`, not
analytic.

Issues found:

1. (documented, not a defect) Not formalized: CKL-RIG Theorem 1.1 (iii) (stationary with index one)
   and the mean-curvature part `H_Σ = h > 0` of the addendum.
2. (documented) The differentiability conjuncts of `IsVolumePreservingStable`, discharged by
   `isVolumePreservingStable_iff`.
3. (cosmetic, fixed) Doubled citation prefixes ("CKL-JS CKL-JS Theorem 1.1", "CKL-RIG CKL-RIG
   Lemma 3.1") in `Challenge.lean` and four development files, left by the replacement of labels.

No undeclared deviation, wrong or vacuous statement was found.

## 2. Proposed extension: the Jacobi spectrum of the unit Pansu sphere (CKL-JS Theorem 1.3)

### What the source states

CKL-JS §1.1 (standing assumption: "Throughout, `n ≥ 2`"). With `I = (−π/2, π/2)`, coordinates
`(u, ζ) ∈ I × S^{2n−1}` on the regular part of the unit Pansu sphere `𝒮`, `dσ_H = cos^{2n}u du dω`
(Corollary 3.2), `X = L²(𝒮, dσ_H)`, the Jacobi form (3.6)

```
Q(φ, ψ) = ∫_I ∫_{S^{2n−1}} cos^{2n}u ∂_uφ ∂_uψ + cos^{2n−2}u ( ⟨∇_bφ, ∇_bψ⟩ − (2n−2) φψ ) dω du
```

on the energy space `E_n` (Definition 4.1), and `L` its Friedrichs operator (Proposition 4.3):

> **Theorem 1.3 (Jacobi spectrum).** The Friedrichs Jacobi operator `L` of the unit Pansu sphere
> `S ⊂ ℍⁿ` has compact resolvent and
> `Spec(L) = {(ϱ_{d,m} + k)² − n² : (d,m) ∈ I, k ∈ ℕ₀}`.
> On the energy space, the Morse index is one and the nullity is `2n+1`. The kernel consists exactly
> of the normalized normal components of infinitesimal Heisenberg translations.

Here `I = {(d,m) : 0 ≤ m ≤ d, d − m even}`, `Λ_{d,m} = d(d+2n−2) − m²`,
`ϱ(Λ) = (1 + √(1 + 4((n−1)(n−2) + Λ)))/2`. The proof (§6, Appendices A–B) gives the eigenbasis
`φ_{d,m,k,ℓ} = cos^{ϱ−n}u C_k^{(ϱ)}(sin u) Y_{d,m,ℓ}` (Proposition 6.1), with multiplicities
`Σ M_{d,m}` (6.3), `M_{d,m} = dim H_{d,m}` (Proposition 4.2).

Checks of the statement before formalizing it:

* Numerically (SymPy, `n = 2, 3, 4`, `d ≤ 3`, `k ≤ 3`): `φ = cos^{ϱ−n}u C_k^{(ϱ)}(sin u)` solves the
  separated equation `−cos^{−2n}(cos^{2n}φ')' + (Λ − 2n + 2) sec²u φ = ((ϱ+k)² − n²) φ` (residuals at
  round-off level). This is evidence for Proposition 6.1, not a proof.
* The multiplicity formula of Proposition 4.2 reproduces `Σ_m M_{d,m} = dim` of the degree-`d`
  harmonic polynomials on `ℝ^{2n}` for `n ≤ 6`, `d ≤ 11`, and `M_{d,m} ≥ 1` on `I` (so every listed
  value is attained; this needs `n ≥ 2`).
* Special values: `ϱ(0) = n − 1` and `ϱ(Λ_{1,1}) = ϱ(2n−2) = n`, so the constant sector gives
  `−(2n−1), 0, 2n+1` (`k = 0, 1, 2`) and `H_{1,1}` gives `0` at `k = 0`: index `1`, nullity
  `1 + 2n`. For `n = 1` the formula would give `ϱ(0) = 1` and no negative eigenvalue; the source
  excludes `n = 1`.

**Status:** formalized as proposed below, except that `exists_countBelow_pos` was strengthened
after review (§3, issue 1); the three theorems are on the surface (`Challenge.lean`, namespace
`JacobiSpectrum`) and proved (`PansuC2/Spectrum/`, 5.4k lines). The fresh review is §3. The draft
below is the pre-formalization version; the authoritative text is `Challenge.lean`.

### Proposed formal statement

Mathlib has no spectrum of unbounded operators, no Friedrichs extension, no spherical harmonics
and no Gegenbauer polynomials. We therefore propose to encode the whole spectral statement in one
counting function that uses only finite-dimensional linear algebra and integrals of smooth
compactly supported functions:

```
N(s) = sup { dim F : F a finite-dimensional space of test functions,
                     Q[φ] < s ‖φ‖²_X for every φ ∈ F ∖ {0} }        (s ∈ ℝ, value in ℕ ∪ {∞}).
```

By the Glazman lemma, for a semibounded self-adjoint operator and a form core (here
`C_c^∞(I × S^{2n−1})`, CKL-JS Proposition 4.3), `N(s)` is the number of eigenvalues `< s` counted with
multiplicity (`∞` exactly when the spectrum below `s` is not a finite set of eigenvalues of finite
multiplicity). Hence the single identity

```
N(s) = #{(d, m, k, ℓ) : (d,m) ∈ I, k ∈ ℕ₀, ℓ < M_{d,m}, (ϱ_{d,m} + k)² − n² < s}   for every s ∈ ℝ
```

is equivalent to: `L` has compact resolvent, `Spec(L)` is the set (1.3), and each eigenvalue has
the multiplicity (6.3). It is slightly stronger than Theorem 1.3 as printed (it includes the
multiplicities). Index one and nullity `2n+1` are `N(0) = 1` and `N(ε) = 2n + 2` for small `ε > 0`.
The equivalence with the operator formulation is the Glazman lemma (quoted, not formalized); the
docstring must say so.

Draft (type-checks against this project's Mathlib; proofs are `sorry`; the sanity lemmas at the end
are proved):

```lean
/-- Test functions: smooth on `ℝ × ℂⁿ`, vanishing for `|u| ≥ a`, some `a < π/2`; their
restrictions to `I × S^{2n−1}` are exactly `C_c^∞(I × S^{2n−1})`. -/
def IsTest (φ : ℝ × V n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∃ a < π / 2, ∀ u ζ, a ≤ |u| → φ (u, ζ) = 0

/-- `ξ_ζ = {w : ⟨w, ζ⟩_ℂ = 0}`, the contact distribution of `S^{2n−1}`, as a real subspace. -/
noncomputable def ξ (ζ : V n) : Submodule ℝ (V n) := ((ℂ ∙ ζ)ᗮ).restrictScalars ℝ

/-- `|∇_b φ|`: the norm of the derivative of `φ(u, ·)` on `ξ_ζ`. -/
noncomputable def gradbNorm (φ : ℝ × V n → ℝ) (p : ℝ × V n) : ℝ :=
  ‖(fderiv ℝ φ p).comp ((ContinuousLinearMap.inr ℝ ℝ (V n)).comp (ξ p.2).subtypeL)‖

/-- CKL-JS (3.6), with `μ = du ⊗ dω` on `I × S^{2n−1}`, `dω = volume.toSphere`. -/
noncomputable def jacobiForm (n : ℕ) (φ : ℝ × V n → ℝ) : ℝ :=
  ∫ p, cos p.1 ^ (2 * n) * du φ (p.1, p.2) ^ 2 +
    cos p.1 ^ (2 * n - 2) * (gradbNorm φ (p.1, p.2) ^ 2 - (2 * n - 2) * φ (p.1, p.2) ^ 2) ∂μ n

noncomputable def normSqX (n : ℕ) (φ : ℝ × V n → ℝ) : ℝ :=
  ∫ p, cos p.1 ^ (2 * n) * φ (p.1, p.2) ^ 2 ∂μ n

noncomputable def countBelow (n : ℕ) (s : ℝ) : ℕ∞ :=
  ⨆ (F : Submodule ℝ (ℝ × V n → ℝ)) (_ : FiniteDimensional ℝ F) (_ : ∀ φ ∈ F, IsTest φ)
    (_ : ∀ φ ∈ F, φ ≠ 0 → jacobiForm n φ < s * normSqX n φ), (Module.finrank ℝ F : ℕ∞)

-- bigΛ n d m = d(d+2n−2) − m², ϱ n Λ, eig n d m k = (ϱ n (bigΛ n d m) + k)² − n²,
-- mult n d m = M_{d,m} (binomial formula of Proposition 4.2), IsIndex n (d,m,k,ℓ)

theorem countBelow_eq (hn : 2 ≤ n) (s : ℝ) :
    countBelow n s = {q : ℕ × ℕ × ℕ × ℕ | IsIndex n q ∧ eig n q.1 q.2.1 q.2.2.1 < s}.encard

theorem countBelow_zero (hn : 2 ≤ n) : countBelow n 0 = 1                     -- index one
theorem exists_countBelow_pos (hn : 2 ≤ n) : ∃ ε > 0, countBelow n ε = 2 * n + 2  -- superseded (§3)
```

Points a reviewer should check in this design:

* **Junk values.** The integrals are of bounded compactly supported functions against a finite
  measure, so no Bochner junk value `0` occurs on test functions. Test functions that vanish on
  `I × S^{2n−1}` but not elsewhere have `Q = ‖·‖_X = 0` and therefore cannot lie in a negative-definite
  `F`; so `finrank F` is the dimension of the restrictions (now proved:
  `PansuC2.Spectrum.eq_zero_of_negDef`). `√` is applied to a number `≥ 1`. An
  infinite-dimensional negative subspace would give `N(s) = ∞` through its finite-dimensional
  subspaces.
* **`∇_b`.** For `ζ` on the sphere, `ξ_ζ` (real dimension `2n−2`) is tangent to `S^{2n−1}`, so the
  derivative of the ambient function on `ξ_ζ` is that of its restriction, and its operator norm is
  `|∇_bφ|` for the round metric.
* **Normalization of `dω`.** Any constant multiple of `dω` multiplies `Q` and `‖·‖²_X` by the same
  factor, so `N` does not depend on it.
* **Coordinates.** The statement is in the coordinates `(u, ζ)` of CKL-JS §3–4, exactly where the
  source defines `X`, `E_n`, `Q` and `L` (Definition 4.1). The connection to the geometry of `𝒮`
  (`B_{2n} = Q`, CKL-JS Corollary 1.2) is a separate statement; see below.

Not covered by `countBelow_eq`:

1. **The kernel.** "The kernel consists exactly of the normalized normal components of
   infinitesimal Heisenberg translations": `ker L = {c tan u + ⟨v, ζ⟩}`. In the counting formulation
   this needs a weak form of `L` on non-compactly supported functions. Proposal: state that
   `c tan u + ⟨v, ζ⟩` is a weak solution, `Q(φ, ψ) = 0` for every test `ψ` (`Q` bilinear by
   polarization), and that it is the normal speed of the translation field `K_a + cT` on `𝒮`. With
   `dim ker L = 2n + 1` this gives the kernel exactly, through the operator interpretation.
   *Status:* the kernel is advertised as `isJacobiField_iff`; the identification of
   `c tan u + ⟨v, ζ⟩` with the normal speed of `K_v + cT` is proved in the development, not on the
   surface: `PansuC2.Spectrum.isNormalSpeed_transSpeed` (`PansuC2/Spectrum/Bridge.lean`; the velocity
   of `τ ↦ heisMul (τv, τc) p`, normal speed `df_p(v)/|∇_H f|` for any local defining function `f`;
   sanity check `isNormalSpeed_dilation`, CKL-JS (5.6)). Not checked by the comparator.
2. **The link to the second variation of `𝒮`** (CKL-JS Corollary 1.2): `d²/dτ²|₀ [P_H − 2nV](Φ_τ 𝔅)
   = Q[φ]`, `φ` the normal speed in the coordinates `(u, ζ)`. *Status:* proved in the development,
   stated with the surface definitions, for jointly smooth families whose velocity vanishes near the
   poles: `PansuC2.Spectrum.hasDerivAt_energyAlong` (`P_H − 2nV`, arbitrary such families) and
   `hasDerivAt_perimeterAlong_of_vp` (`P_H`, `IsVolumePreservingVariation`), with the parametrization
   `pansuParam` (CKL-JS §3.3) and the normal speed `IsNormalSpeed` local to
   `PansuC2/Spectrum/Bridge.lean`. Chart-model form: `MB.hessF_eq_Qmodel`; the two transcriptions of
   (3.6) agree, `jacobiForm_eq_Qmodel`. Not advertised and not checked by the comparator (decision:
   the statement surface stays as it is). Not covered: fields moving the poles (the source's pole
   estimates).

### Proof plan (pre-formalization; all steps now done in `PansuC2/Spectrum/`)

| step | content | in the development |
|---|---|---|
| A. angular | orthonormal eigenbasis of `−Δ_b` on `L²(S^{2n−1})` by the `H_{d,m}`, `−Δ_b = Λ_{d,m}`, `dim = M_{d,m}` (Prop 4.2) | partly: `CRPoly.aop_mono` (eigenvalues on bidegree `(p,q)` modulo `|x|²`), `CRSpectral` (`W D`, symmetric triangular action), Stone–Weierstrass density (`CRPoincare`). Missing: diagonalization, the dimension count (Fischer decomposition) |
| B. radial | orthogonal polynomial basis of `L²((−1,1), (1−x²)^{ϱ−1/2})` solving the Gegenbauer equation | missing; the same triangular-symmetric-operator argument as in `CRSpectral`, plus Weierstrass density; no explicit Gegenbauer formulas needed |
| C. product | the products `φ_{d,m,k,ℓ}` form a complete orthogonal system of `X` | missing |
| D. eigenfunctions | `Q(φ_{d,m,k,ℓ}, ψ) = µ⟨φ_{d,m,k,ℓ}, ψ⟩_X` for test `ψ` (integration by parts); approximation of `φ_{d,m,k,ℓ}` by test functions in the energy norm (cut-offs at the poles, Hardy) | partly: integration by parts on the sphere (`integral_crE_eq`), slice decomposition (`Slice`), radial cut-off arguments (`Radial`, R4a) |
| E. counting | upper bound: for test `φ`, `Q[φ] = ⟨φ, Lφ⟩_X = Σ µ_i ⟨φ, e_i⟩²` (Parseval with the classical `Lφ`); lower bound: perturb the span of the `e_i` with `µ_i < s` into test functions | missing; elementary once A–D are done |

Rough size: 5–9k lines of Lean (T2 took about 9k). The largest uncertainty is step A (the dimension
count of the `H_{d,m}`) and step C (completeness of products in `L²` of a product measure, little of
which is in Mathlib). Outcome: 5.4k lines; A in `AngularPoly`, `AngularL2`, `Angular`; B in
`Gegenbauer`, `Radial`; C in `ProductL2`, `Product`; D in `Jacobi`, `JacobiEigen`, `JacobiApprox`;
E in `Counting`, `Main`.

### Decisions for the authors (taken: counting formulation, with multiplicities, on the surface
before submission; items 1–2 remain open)

* Whether to advertise the counting formulation (recommended) or to build the Friedrichs operator
  as a `LinearPMap` and state `Spec(L)` literally (needs the representation theorem for closed forms
  and the spectrum of unbounded operators, neither in Mathlib).
* Whether to include the multiplicities (recommended: they come with the proof and make the
  statement stronger), and items 1–2 above.
* Whether the submission waits for this, or the current surface is submitted first and the spectrum
  is added in a later version.

## 3. Review of the spectral surface (2026-10-28)

A fresh review pass (the `JacobiSpectrum` part of `Challenge.lean` and CKL-JS only; not the design
notes above, not the proofs) found all 17 definitions and `countBelow_eq`, `countBelow_zero`
faithful, nothing vacuous and no junk-value effect. Points checked there: `IsTest` restricts to
exactly `C_c^∞(I × S^{2n−1})`; `ξ` is `ker ϑ` of CKL-JS §3.1 on `T_ζS`; `gradbNorm` is `|∇_b φ|` for the
round metric, consistent with Corollary 3.2 and (3.5); `jacobiForm` is (3.6) on the diagonal with
real coefficients; a test function vanishing on `I × S^{2n−1}` cannot enter a negative-definite
space, and every finite-dimensional space of `C_c^∞(I × S^{2n−1})` lifts, so `countBelow` is neither
inflated nor deflated; `mult` reproduces `(d+1)²` (n = 2) and the harmonic dimensions on `ℝ⁶` (n = 3)
for `d ≤ 4`.

Issues and their resolution:

1. (medium, fixed) `exists_countBelow_pos` was `∃ ε > 0, N(ε) = 2n + 2`, which with `N(0) = 1` only
   gives `2n + 1` eigenvalues in `[0, ε)`, not nullity `2n + 1`. Now
   `∃ ε > 0, ∀ δ ∈ (0, ε], N(δ) = 2n + 2`, so `lim_{δ↓0} N(δ) − N(0) = dim ker L = 2n + 1`.
2. (low, fixed) The "Equivalently" in the docstring of `countBelow_eq` now names its outside inputs:
   the Glazman lemma and the form-core property (CKL-JS Proposition 4.3). The reading
   "`Spec(L) = (1.3)`" also uses `M_{d,m} ≥ 1` on the index set for `n ≥ 2` (every listed value is
   attained): proved (`PansuC2.Spectrum.mult_pos`, from Pascal's rule). Finiteness of the right side for every `s` is proved
   (`finite_eig_lt`).
3. (cosmetic, fixed) `sphereMeasure` is the surface measure (`toSphere`), not the bare cone measure;
   the normalization is irrelevant.

Quoted, not formalized: the Glazman lemma (min-max for semibounded self-adjoint operators with a
form core), the facts "discrete spectrum ⇔ compact resolvent" for semibounded operators, and CKL-JS
Proposition 4.3 (the Friedrichs construction and the form core).

Verdicts (2026-10-29, re-checked against CKL-JS v1; see §4):

| declaration | source | verdict |
|---|---|---|
| `V`, `Sph`, `I` | CKL-JS §1.1 | faithful: `ℂⁿ`, `S^{2n−1} ⊂ ℂⁿ`, `I = (−π/2, π/2)` |
| `sphereMeasure`, `μ` | CKL-JS §1.1, Cor 3.2 | faithful up to a constant factor of `dω` (irrelevant: `Q` and `‖·‖²_X` scale together) |
| `IsTest` | CKL-JS §4.1 (`C_c^∞(I × S^{2n−1})`) | faithful through restriction to `I × S^{2n−1}` (restrictions are exactly `C_c^∞`, every finite-dimensional space lifts) |
| `du`, `ξ`, `gradbNorm` | CKL-JS §3.1, (3.2), (3.5) | faithful: `∂_u`; `ξ_ζ = ζ^⊥ ∩ (iζ)^⊥ = ker ϑ` on `T_ζS`; `|∇_b φ|` for `g_{S^{2n−1}}` (tangential, so only the restriction enters: `jacobiForm_eq_zero_of_eqOn`) |
| `jacobiForm`, `normSqX` | CKL-JS (3.6), Def 4.1, §4.1 | faithful: `Q[φ]` on the diagonal; `‖φ‖²_X = ∫ cos^{2n}u φ² du dω` |
| `countBelow` | — (Glazman lemma) | faithful encoding of `dim Ran 1_{(−∞,s)}(L)` given the Glazman lemma and CKL-JS Prop 4.3 (quoted); not inflated (`eq_zero_of_negDef`), monotone (`countBelow_mono`) |
| `bigΛ`, `ϱ`, `eig` | CKL-JS §1.1, Prop 6.1 | faithful: `Λ_{d,m}`, `ϱ(Λ)`, `µ_{d,m,k} = (ϱ_{d,m} + k)² − n²` (casts to `ℝ`; the subtractions agree with the integer ones for `n ≥ 2`) |
| `mult` | CKL-JS Prop 4.2 | faithful: the binomial formula, the term with lower entry `−1` set to `0`; the natural-number subtraction does not truncate (`C(n+a−1,a) ≥ C(n+a−2,a−1)`); `M_{d,m} ≥ 1` on `𝓘` (`mult_pos`) |
| `IsIndex` | CKL-JS Prop 6.1 | faithful: `(d,m) ∈ 𝓘`, `k ∈ ℕ₀`, `ℓ < M_{d,m}` (0-based; the source has `1 ≤ ℓ ≤ M_{d,m}`) |
| `countBelow_eq` | CKL-JS Thm 1.3, (1.3), (6.3) | faithful, slightly stronger (multiplicities); equivalent to compact resolvent and `Spec(L) = (1.3)` through the quoted facts below; the kernel identification is not included |
| `countBelow_zero` | CKL-JS Thm 1.3 (index one) | faithful: `N(0)` is the Morse index on `E_n`, by density of `C_c^∞` in `E_n` (CKL-JS Prop 4.3) |
| `exists_countBelow_pos` | CKL-JS Thm 1.3 (nullity `2n + 1`) | faithful after issue 1: `N(δ) − N(0) = 2n + 1` for all `0 < δ ≤ ε`, which is `dim ker L` |
| `energyNormSq` | CKL-JS (4.1) | faithful on test functions (the only arguments it is applied to: differences of test functions) |
| `jacobiPair` | CKL-JS (3.6) | faithful: the polarization of `jacobiForm`; bilinear on test functions since `gradbNorm²` is a quadratic form |
| `IsJacobiField` | CKL-JS Prop 4.3, `Dom L` | faithful given Prop 4.3 (quoted): energy-Cauchy test functions converge in `E_n` (complete, `‖·‖_X ≤ ‖·‖_E`) to the `X`-limit `φ`, and `Q(φ, ·) = 0` on the dense `C_c^∞` means `φ ∈ Dom L`, `Lφ = 0`; conversely every element of `E_n` is such a limit. No junk value: the `X`-distance is a lower integral and `φ` is a.e. measurable |
| `transSpeed` | CKL-JS §6 | faithful to the source's formula `c tan u + ⟨v, ζ⟩_{ℝ^{2n}}` (`⟨v, ζ⟩_{ℝ^{2n}} = Re⟨v, ζ⟩_ℂ`); the identification with `⟨K_v + cT, N⟩/|N_b| ∘ Ψ` is not on the surface; proved in the development (`PansuC2.Spectrum.isNormalSpeed_transSpeed`, not compared) |
| `isJacobiField_iff` | CKL-JS Thm 1.3, last sentence | faithful (add-on): both directions; the `⇐` direction shows that `IsJacobiField` is not vacuous. Rotations about the `t`-axis give speed `0`, consistent with the statement |

New sanity lemmas (proved, `PansuC2/Spectrum/MainSanity.lean`, not advertised): `countBelow_mono`,
`countBelow_lt_top` (discrete spectrum), `countBelow_eq_zero_iff` (`N(s) = 0 ⇔ s ≤ −(2n − 1)`: the
bottom of the spectrum is `µ_{0,0,0}`), `jacobiForm_eq_zero_of_eqOn` and `eq_zero_of_negDef` (a test
function vanishing on `I × S^{2n−1}` has `Q = ‖·‖²_X = 0` and lies in no counted space).

## 4. Re-check of this file (2026-10-29)

Checked against the then current `Challenge.lean` (296 lines, before the kernel was added), `Solution.lean`, `comparator.json` and
the preprints (CKL-JS §1.1, Thm 1.1, Cor 1.2, Thm 1.3, §3.3–4.3, §5.1, §6; CKL-RIG §1–3.1, §5):

* Theorem names and statements quoted in §1–3 agree with `Challenge.lean` and `Solution.lean`,
  except the draft of §2, which is the pre-formalization version (now marked superseded).
* Fixed here: the scope line counted only the `StableRigidity` part although it cited
  `comparator.json` (32 definitions, 10 theorems); §2 still listed the proof steps as "missing" and
  the decisions as open; the `horizontalPerimeter` row said "believed" for a fact proved in the
  development; §3 had no per-declaration verdicts.
* Verified directly: the group law, `X_j`, `Y_j`, `T = ∂_t` and `g_Θ` (CKL-RIG §2.1–2.2; the frame
  `X_j, Y_j, T` has determinant `1`, so the `g_Θ`-volume is `dz dt` and the Euclidean divergence is
  the `g_Θ`-divergence); `h_P` and `𝔅` (CKL-RIG §2.1, CKL-JS §3.3); the definitions of stationarity
  and stability (CKL-RIG §1) and the variations of CKL-RIG §3.1; Theorem 1.3 as quoted in §2
  (verbatim); `µ_{d,m,k}` (Prop 6.1), `Λ`, `ϱ`, `𝓘` (§1.1), `M_{d,m}` (Prop 4.2).
* Disagreements with the earlier text, none affecting a verdict:
  1. §2 says that the single identity `N(s) = #…` "is equivalent to" compact resolvent, the spectrum
     and the multiplicities. That is correct only through the quoted facts (Glazman lemma, CKL-JS
     Prop 4.3); and the reading of `N(0) = 1` as "Morse index one *on the energy space*" uses in
     addition the density of `C_c^∞` in `E_n` (also Prop 4.3). Both are now said in `Challenge.lean`
     (`countBelow`) and in the README.
  2. The row `IsVolumePreservingVariation` ("same germs at `τ = 0`") is right but short: a source
     family `Φ_τ` of diffeomorphisms of a neighbourhood `U ⊇ Ω̄` becomes a Lean variation
     `Id + χ(Φ_τ − Id)` (`χ = 1` near `Ω̄`, support in `U`) with the same images of `Ω`, provided the
     source family is jointly smooth in `(τ, p)`, which CKL-RIG does not spell out ("smooth ambient
     variation"). Conversely a Lean variation is a diffeomorphism near `Ω̄` for small `|τ|`
     (proved in the development, `Var`). Sketched, not formalized as a statement.
  3. `pansu_stable` is cited to CKL-JS Corollary 1.4, which covers jointly `C³` families and flows of
     `C²` fields; the Lean statement uses `C^∞` families, i.e. the variations of CKL-RIG
     Theorem 1.1 (ii). The Lean statement is therefore implied by, not equal to, Corollary 1.4.
     This is the right target (CKL-RIG (i) ⇒ (ii)), but the citation should not be read as the full
     corollary.

Quoted, not formalized (unchanged): the Glazman lemma, "discrete spectrum ⇔ compact resolvent" for
operators bounded below, CKL-JS Proposition 4.3 (closedness of `Q` on `E_n`, `C_c^∞` dense in `E_n`
and a form core).
