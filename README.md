# hn-stable-rigidity-palomar: stable rigidity of Pansu spheres in Lean (CKL-JS, CKL-RIG)

Lean 4 + Mathlib formalization, intended for submission to the
[Palomar registry](https://palomar-registry.org/), of

- W.-C. Chen, W.-T. Kao, C.-K. Lien, *The Jacobi spectrum and global second variation of Pansu
  spheres*, arXiv:2610.03899 (**CKL-JS**): in particular Theorem 1.3, the Jacobi spectrum of the unit
  Pansu sphere (with multiplicities, index one, nullity 2n + 1);
- W.-C. Chen, W.-T. Kao, C.-K. Lien, *Stable rigidity in the Heisenberg groups*, arXiv:2610.03900
  (**CKL-RIG**): for n ≥ 2, the C² boundary of a bounded nonempty open set in ℍⁿ is volume-preserving
  stable iff it is a Pansu sphere up to left translation and dilation (Theorem 1.1, (i) ⇔ (ii); the
  paper also proves that both are equivalent to being stationary with index one, (iii), which is not
  formalized here).

Versions: the formalization follows the arXiv v1 versions of CKL-JS and CKL-RIG. The authors plan to
combine their companion preprints on the isoperimetric problem, CKL-N1 (arXiv:2610.07632), CKL-QR
(arXiv:2610.03904) and CKL-ISO (arXiv:2610.03905), into a single paper, a revised version of
arXiv:2610.07632, and to withdraw CKL-QR and CKL-ISO; CKL-JS and CKL-RIG are not affected.

This repository started from `PalomarRegistry/PalomarTemplate`.

Licence: Apache-2.0 (`LICENSE`, with `NOTICE`); the cited papers and the dependencies (Lean, Mathlib)
keep their own licences.

## Layout

- `Challenge.lean`: the statement-only surface audited by readers and by Palomar (one `sorry` per
  advertised declaration). Must use ordinary Mathlib notions or precisely documented definitions.
- `Solution.lean`: the same declarations, proved; checked by `lake comparator` against `Challenge`.
- `PansuC2/`: the proof development; `PansuC2/Surface.lean` copies the
  definitions of `Challenge.lean`; `PansuC2/Intermediate.lean` the chart-model form of the main
  theorem; `PansuC2/SurfaceSanity.lean` sanity checks of the surface definitions; `PansuC2/T1/` the
  bridge from the surface definitions to the chart model (Gauss–Green, perimeter and volume
  identities, diffeomorphisms, stability) and the main theorem (`PansuC2/T1/Main.lean`);
  `PansuC2/Prelude.lean` the part of Mathlib the chart-model modules import (the modules of the
  Mathlib declarations the proofs use, and the tactics), instead of all of Mathlib.
- `PansuC2/Spectrum/Surface.lean`: the definitions of the spectral part of `Challenge.lean`
  (namespace `JacobiSpectrum`); `PansuC2/Spectrum/Main.lean` its three theorems;
  `PansuC2/Spectrum/Bridge.lean` the internal link between the two halves of the surface (below).
- `comparator.json`, `formalization.yaml`: Palomar metadata.

## Structure of the development

The proof is organized in three layers:
* a **chart model** (`PansuC2/*.lean`): hypersurfaces given by atlases of `C²` charts with a partition
  of unity (`HPerimeterData`), chart functionals `P_c`, `V_c` for the perimeter and the volume,
  their first and second variations, and the rigidity theorem in this model
  (`PansuC2.C2_rigidity_general`, direction stable ⇒ Pansu sphere);
* a **bridge** (`PansuC2/T1/`) from the ordinary definitions of `Challenge.lean` (De Giorgi
  perimeter, Lebesgue volume, `C²` boundaries as sublevel sets, smooth variations) to the chart model;
* the **converse direction** (`PansuC2/T2/`): the Pansu spheres are stable;
* the **Jacobi spectrum** (`PansuC2/Spectrum/`): an abstract counting lemma
  (`Counting`), the radial Gegenbauer-type bases (`Gegenbauer`, `Radial`), the angular basis of
  `L²(S^{2n−1})` by degree and Hopf frequency with its dimensions (`Angular*`), the product basis of
  `X = L²(dσ_H)` (`Product*`), the eigen-relations and the approximation near the poles (`Jacobi*`),
  and the assembly (`Main`).

Informal sources: CKL-JS (arXiv:2610.03899) and CKL-RIG (arXiv:2610.03900).

## The counting formulation of the Jacobi spectrum

CKL-JS Theorem 1.3 is a statement about an unbounded operator: the Friedrichs Jacobi operator `L`
of the closed form `Q` (CKL-JS (3.6)) on the energy space `E_n ⊂ X = L²(𝒮, dσ_H)` (CKL-JS
Definition 4.1, Proposition 4.3). Mathlib has no spectrum of unbounded self-adjoint operators, no
representation theorem for closed forms, no spherical harmonics and no Gegenbauer polynomials;
building them only to state the theorem would put a large amount of new, unreviewed definitions on
the statement surface. `Challenge.lean` instead uses only the form `Q` on test functions, in the
coordinates `(u, ζ) ∈ I × S^{2n−1}` of CKL-JS §3–4 (`dσ_H = cos^{2n}u du dω`, CKL-JS Corollary 3.2):

```text
N(s) = sup { dim F : F ⊂ C_c^∞(I × S^{2n−1}) finite-dimensional,
                     Q[φ] < s ‖φ‖²_X for every φ ∈ F ∖ {0} }        (s ∈ ℝ, N(s) ∈ ℕ ∪ {∞})
```

(`JacobiSpectrum.countBelow n s`; `jacobiForm` is `Q[φ]`, `normSqX` is `‖φ‖²_X`).

**What it encodes.** Glazman lemma: for a self-adjoint operator `L` bounded below, with closed form
`q` and a form core `D`, `sup{dim F : F ⊂ D, q[φ] < s‖φ‖² on F ∖ 0} = dim Ran 1_{(−∞,s)}(L)`, the
number of eigenvalues `< s` counted with multiplicity, and `∞` when the spectral projection has
infinite rank. Here `D = C_c^∞(I × S^{2n−1})` is a form core of `Q` (CKL-JS Proposition 4.3).
Therefore:

* `N(s) < ∞` for all `s` iff the spectrum is discrete (eigenvalues of finite multiplicity,
  accumulating only at `+∞`), i.e. iff `L` has compact resolvent (`L` is bounded below);
* then `N` is the step function `N(s) = Σ_{µ < s} mult(µ)`: `Spec(L)` is its set of jump points and
  the multiplicity of `µ` is the jump `N(µ + δ) − N(µ)` for small `δ > 0`;
* the Morse index on the energy space (the supremum of the dimensions of `Q`-negative subspaces of
  `E_n`) is `N(0)`, since `C_c^∞` is dense in `E_n` and strict negativity on a finite-dimensional
  space survives small perturbations in the energy norm; the nullity `dim ker L` is
  `N(δ) − N(0)` for small `δ > 0`.

**Why `countBelow_eq` is CKL-JS Theorem 1.3.** `countBelow_eq` says
`N(s) = #{(d, m, k, ℓ) : 0 ≤ m ≤ d, d − m even, ℓ < M_{d,m}, (ϱ_{d,m} + k)² − n² < s}` for every
`s ∈ ℝ`. Read through the three points above, this is: `L` has compact resolvent (the right side is
finite, `PansuC2.Spectrum.countBelow_lt_top`); `Spec(L) = {(ϱ_{d,m} + k)² − n² : (d, m) ∈ 𝓘, k ∈ ℕ₀}`,
which is CKL-JS (1.3) (every listed value is attained because `M_{d,m} ≥ 1`,
`PansuC2.Spectrum.mult_pos`); and the eigenvalue `µ` has multiplicity `Σ_{µ_{d,m,k} = µ} M_{d,m}`, the
multiplicities (6.3) of the eigenbasis of CKL-JS Proposition 6.1, which Theorem 1.3 does not print.
`countBelow_zero` (`N(0) = 1`) is "the Morse index is one", and `exists_countBelow_pos`
(`N(δ) = 2n + 2` for all `0 < δ ≤ ε`) is "the nullity is `2n + 1`"; in Lean both follow from
`countBelow_eq` by counting indices. The identification of the kernel is a separate theorem,
`isJacobiField_iff` (below).

**Add-on: the kernel is exactly the translation speeds** (CKL-JS Theorem 1.3, last sentence;
`JacobiSpectrum.isJacobiField_iff`, the last theorem of `Challenge.lean`). For `n ≥ 2`, a function
`φ` on `I × S^{2n−1}` is a Jacobi field iff `φ = c tan u + ⟨v, ζ⟩_{ℝ^{2n}}` a.e. for some `c ∈ ℝ`,
`v ∈ ℂⁿ`: the normalized normal speeds of the infinitesimal Heisenberg translations `K_v + cT`
(CKL-JS §6). Here `IsJacobiField n φ` says, without operators, that `φ ∈ ker L`: `φ` is
a.e. measurable and the `X`-limit of test functions `ψ_j`, Cauchy in the energy norm of CKL-JS (4.1)
(`energyNormSq`), with `Q(ψ_j, χ) → 0` for every test function `χ` (`jacobiPair`, the polarization
of `jacobiForm`). By CKL-JS Proposition 4.3 (quoted: `E_n` is complete and the energy closure of
`C_c^∞`, and `Dom L = {ψ ∈ E_n : Q(·, ψ) = ⟨·, g⟩_X}`) this is `φ ∈ Dom L`, `Lφ = 0`. Points of design:
the `X`-distance is a lower integral and `φ` must be a.e. measurable, so that no junk value `0` of the
Bochner integral lets a function outside `X` pass; the energy condition is needed, since the singular
second solution of the radial equation is also a weak solution. The rotations `(z, t) ↦ (Uz, t)`,
`U ∈ U(n)`, preserve `𝒮`, so their generators are tangent and have speed `0`; modulo this stabilizer
the symmetries of `ℍⁿ` form a `(2n + 1)`-dimensional family, the nullity. The geometric formula
`c tan u + ⟨v, ζ⟩ = ⟨K_v + cT, N⟩/|N_b| ∘ Ψ` is not on the statement surface; it is proved in the
development, `PansuC2.Spectrum.isNormalSpeed_transSpeed` (see "The link between the two halves" below).
Proof: `PansuC2/Spectrum/Kernel*.lean` (weighted Parseval in the eigenbasis; the eigenvalue-`0`
basis functions are `∝ tan u` and `Re⟨u_ℓ, ζ⟩`).

**The definitions against the source.** `eig n d m k = (ϱ_{d,m} + k)² − n²` is `µ_{d,m,k}` of CKL-JS
Proposition 6.1, with `Λ_{d,m} = d(d + 2n − 2) − m²` and `ϱ(Λ) = (1 + √(1 + 4((n−1)(n−2) + Λ)))/2`
of CKL-JS §1.1; `mult n d m` is the dimension formula of CKL-JS Proposition 4.2 (`a = (d+m)/2`,
`b = (d−m)/2`, the binomial with lower entry `−1` being `0`); `IsIndex n (d, m, k, ℓ)` is
`(d, m) ∈ 𝓘 = {0 ≤ m ≤ d, d − m even}`, `k ∈ ℕ₀`, `ℓ < M_{d,m}` (one index per eigenfunction
`φ_{d,m,k,ℓ}` of Proposition 6.1, which numbers `1 ≤ ℓ ≤ M_{d,m}`). Points where a counting statement
could silently go wrong, and how they are excluded:

* test functions are smooth on `ℝ × ℂⁿ` and vanish for `|u| ≥ a`, some `a < π/2`; their
  restrictions to `I × S^{2n−1}` are exactly `C_c^∞(I × S^{2n−1})`, and every finite-dimensional
  space of `C_c^∞(I × S^{2n−1})` lifts to such a space (extend by `ψ(u, ζ/|ζ|) χ(|ζ|)`);
* `Q` and `‖·‖_X` only see the restriction to `I × S^{2n−1}` (`∂_u`, `∇_b` are tangential), so a test
  function vanishing there cannot lie in a counted space (`PansuC2.Spectrum.eq_zero_of_negDef`):
  the ambient extension does not inflate `N`;
* the integrands are bounded and compactly supported against a finite measure, so no junk value of
  the Bochner integral occurs; rescaling `dω` multiplies `Q` and `‖·‖²_X` by the same constant and
  does not change `N`;
* sanity checks (`PansuC2/Spectrum/SurfaceSanity.lean`, `MainSanity.lean`): `M_{0,0} = 1`,
  `M_{1,1} = 2n`, `ϱ(0) = n − 1`, `ϱ(Λ_{1,1}) = n`; `N` is monotone (`countBelow_mono`, from the
  definition alone); `N(s) = 0` iff `s ≤ −(2n − 1)` (`countBelow_eq_zero_iff`: the bottom of the
  spectrum is the simple eigenvalue `µ_{0,0,0} = −(2n − 1)`, eigenfunction `sec u`).

**Quoted, not formalized:** the Glazman lemma, "discrete spectrum ⇔ compact resolvent" for operators
bounded below, and CKL-JS Proposition 4.3 (`Q` is closed on `E_n` and `C_c^∞` is a form core). The
Lean proof of `countBelow_eq` does not use them: it computes `N(s)` directly from an explicit
orthogonal basis of `X` of eigenfunctions of `Q` (abstract counting lemma
`PansuC2.Spectrum.iSup_finrank_eq_encard`). They are needed only to read `N` as the counting
function of `L`. More detail: `docs/statement-review.md` §2–3.

## The link between the two halves (internal, `PansuC2/Spectrum/Bridge.lean`)

On the surface, `StableRigidity` defines stability geometrically and `JacobiSpectrum` works with
formulas in the coordinates `(u, ζ)`; `jacobiForm` and `transSpeed` are transcriptions of CKL-JS
(3.6) and §6. The module `PansuC2/Spectrum/Bridge.lean` ties them together with theorems stated
against the surface definitions (`pansuBall`, `pansuSphere`, `perimeterAlong`,
`IsVolumePreservingVariation`, `heisMul`, `heisDil`, `jacobiForm`, `transSpeed`) and a few
definitions local to the module. They are ordinary theorems of the development, **not advertised in
`Challenge.lean` and not checked by `lake comparator`**.

* Definitions: `horGradNorm f p = (Σ_j (X_j f)² + (Y_j f)²)^{1/2}`; `IsNormalSpeed Ω p v s`: `s` is the
  normalized normal speed `φ_v = ⟨v, N⟩/|N_b|` of CKL-JS §1.1, §2 (`N` the outward unit normal for
  `g_Θ`, in which `X_j, Y_j, T` are orthonormal; `N_b` its horizontal part), computed from a `C¹`
  local defining function `f` (`Ω = {f < 0}` near `p`) as `df_p(v)/|∇_H f|(p)`, independent of `f`
  (`isNormalSpeed_unique`); `pansuParam n (u, ζ) = (cos u e^{−iu} ζ, (u + sin u cos u)/2)`, the
  coordinates of CKL-JS §3.3 (Corollary 3.2), a bijection of `I × S^{2n−1}` onto `𝒮 ∖ {z = 0}`
  (`pansuParam_bijOn`); `energyAlong n Ψ τ = P_H(Ψ_τ 𝔅) − 2n|Ψ_τ 𝔅|`.
* `isNormalSpeed_transSpeed` (CKL-JS §6, proof of Theorem 1.3): at `Ψ(u, ζ)`, the velocity at `τ = 0`
  of the left translations `τ ↦ (τv, τc) · p` (generator `K_v + cT`) has normal speed
  `transSpeed n c v (u, ζ)`. Sanity check of the normalization, `isNormalSpeed_dilation`: the
  dilation field `(z, 2t)` has speed `1 + u tan u`, CKL-JS (5.6).
* `hasDerivAt_energyAlong` (CKL-JS Corollary 1.2, (1.2), for jointly `C^∞` families `Ψ` with
  `Ψ₀ = Id` whose velocity `W` vanishes on `𝒮 ∩ {|z| < ε}`): `τ ↦ (P_H − 2nV)(Ψ_τ 𝔅)` is
  differentiable near `0`, has derivative `0` at `0`, and its derivative has derivative `jacobiForm n φ`
  at `0`, for every `C¹` function `φ` on `ℝ × ℂⁿ` equal on `I × S^{2n−1}` to the normal speed of `W` at
  `Ψ(u, ζ)` (`jacobiForm` only sees `I × S^{2n−1}`, `jacobiForm_congr`); such `φ` exist
  (`exists_isNormalSpeed`, `exists_hasDerivAt_energyAlong`). `hasDerivAt_perimeterAlong_of_vp`: the
  same for `P_H` along volume-preserving variations (`IsVolumePreservingVariation`).
* Deviations from CKL-JS Corollary 1.2: the source allows jointly `C³` families, flows of `C²` fields
  and arbitrary `C¹` surface fields (including fields moving the poles, by its pole estimates); here
  the families are jointly `C^∞` and the velocity vanishes near the poles. The general case is used
  in the development only through the limit `MB.tendsto_cut` (stability), not as an identity with
  `jacobiForm`.
* The two transcriptions of CKL-JS (3.6), the surface `jacobiForm` and the development's
  `Slice.Qmodel`, agree (`jacobiForm_eq_Qmodel`), with the same normalization of `dω`
  (`ballONB_addHaar_eq_volume`); this normalization matters for the identity with `P''(0)`, whereas the
  counting function does not depend on it.

## Status

* **Jacobi spectrum, advertised and proved** (namespace `JacobiSpectrum`; `Challenge.lean` ↔
  `Solution.lean`, comparator passes): **CKL-JS Theorem 1.3**, in the counting formulation.
  * `countBelow_eq`: for `n ≥ 2` and every `s`, the number of eigenvalues `< s` (with multiplicity) of
    the Friedrichs Jacobi operator of the unit Pansu sphere equals
    `#{(d, m, k, ℓ) : m ≤ d, d − m even, ℓ < M_{d,m}, (ϱ_{d,m} + k)² − n² < s}`;
  * `countBelow_zero` (Morse index one) and `exists_countBelow_pos` (nullity `2n + 1`).

  * add-on `isJacobiField_iff`: the kernel consists exactly of the translation speeds
    `c tan u + ⟨v, ζ⟩`.

  The operator enters only through its eigenvalue counting function `countBelow n s`; see
  "The counting formulation of the Jacobi spectrum" above. Not on the statement surface: CKL-JS
  Corollary 1.2 (`B_{2n} = Q`); the development proves it, stated with the surface definitions, for
  smooth families whose velocity vanishes near the poles (`PansuC2.Spectrum.hasDerivAt_energyAlong`,
  see "The link between the two halves" above; not checked by the comparator).

* **Advertised and proved** (`Challenge.lean` ↔ `Solution.lean`; `./scripts/verify-comparator.sh`:
  Lean kernel, nanoda and con-ron accept, "Your solution is okay!"; axioms `propext`,
  `Classical.choice`, `Quot.sound`):
  * `StableRigidity.pansu_stable`: **CKL-RIG Theorem 1.1, direction (i) ⇒ (ii), for the bounded
    side**. For `n ≥ 2`, `a ∈ ℍⁿ`, `r > 0`, the set `B = a · δ_r(𝔅)` (left translate of the dilate of
    the unit Pansu ball) is open, bounded, nonempty, has `C²` boundary and is volume-preserving
    stable (so all hypotheses of `stable_rigidity` are jointly satisfiable on the surface). Proof
    `PansuC2.MB.pansu_stable_hyps` (T2);
  * `StableRigidity.eq_transDil_pansuBall_of_frontier` (separation): a bounded nonempty open `Ω`
    with `∂Ω = a · δ_r(𝒮)`, `r > 0`, equals `a · δ_r(𝔅)` (any `n`). Proof
    `PansuC2.Sep.eq_transDil_pansuBall_of_frontier` (`PansuC2/T2/Separation.lean`): reduce to `a = 0`,
    `r = 1` by the homeomorphism `q ↦ a · δ_r q`; `𝔅` and `cl 𝔅` are star-shaped about `0` for
    `p ↦ s • p` (`h_P` decreasing); a point `q ∈ Ω \ cl 𝔅` would put the ray `{s • q : s ≥ 1}`
    (disjoint from `cl 𝔅 ⊇ ∂Ω`, connected, meeting `Ω`) inside the bounded `Ω`; so
    `Ω ⊆ cl 𝔅 \ ∂𝔅 = 𝔅`, and `𝔅 ⊆ Ω` since `𝔅` is connected, meets `Ω` and misses `∂Ω`;
  * `StableRigidity.stable_iff_pansu`: **CKL-RIG Theorem 1.1, (i) ⇔ (ii)**. For `n ≥ 2` and a
    bounded nonempty open `Ω` with `C²` boundary, `Ω` is volume-preserving stable iff
    `∂Ω = a · δ_r(𝒮)` for some `a`, `r > 0` (`stable_rigidity` + separation + `pansu_stable`);
  * `StableRigidity.isVolumePreservingStable_iff`: for `n ≥ 2` and bounded open `Ω` with `C²`
    boundary, the differentiability conjuncts of `IsVolumePreservingStable` are automatic (stability
    ⇔ `P'(0) = 0`, `P''(0) ≥ 0` along every volume-preserving variation). Proof
    `PansuC2.MB.isVolumePreservingStable_iff` (from `Var.differentiability_conjuncts`, T2 step R5);
  * `StableRigidity.pansuSphere_eq` (sanity check of the definition `pansuSphere`):
    `𝒮 = ∂(unit Pansu ball) = {|z| ≤ 1, |t| = h_P(|z|)}`;
  * `StableRigidity.stable_rigidity`: **CKL-RIG Theorem 1.1, direction (ii) ⇒ (i)**. For `n ≥ 2` and
    a bounded nonempty open `Ω ⊆ ℍⁿ` with `C²` boundary, volume-preserving stability (De Giorgi
    horizontal perimeter, smooth exactly volume-preserving ambient variations) implies
    `∂Ω = a · δ_r(𝒮)`. Proof: `PansuC2.stable_rigidity_surface` (`PansuC2/T1/Main.lean`);
  * `StableRigidity.stable_rigidity_radius`: the same with the radius
    `r = 2n(2n+2)|Ω| / ((2n+1) P_H(Ω))`, i.e. the addendum's `2n/h` with the multiplier
    `h = (2n+1)P_H(Σ)/((2n+2)|Ω|)` of CKL-RIG Lemma 3.1. Proof:
    `PansuC2.stable_rigidity_surface_radius` (from `C2_rigidity_general_radius`: the chart-model proof
    produces `r = 2n/h_c`, `h_c = (2n+1)P_c/((2n+2)V_c)`, and `P_c = P_H(Ω)`, `V_c = |Ω|`).
    Check against the unit sphere (`r = 1`), by hand: the cap `t = h_P(ρ)` has `|N_H| dσ =
    ρ/√(1−ρ²) dz` (`h_P'(ρ) = −ρ²/√(1−ρ²)`), so with `I_k = ∫₀¹ ρ^k/√(1−ρ²) dρ`,
    `P_H(𝔅) = 2|S^{2n−1}| I_{2n}`, `|𝔅| = 2|S^{2n−1}| ∫₀¹ h_P ρ^{2n−1} dρ = 2|S^{2n−1}| I_{2n+2}/(2n)`
    and `I_{2n+2} = (2n+1)/(2n+2) I_{2n}`; hence `P_H(𝔅)/|𝔅| = 2n(2n+2)/(2n+1)`, `h = 2n`, `r = 1`.
* **Chart model.** The modules under `PansuC2.C2_rigidity_general` (namespace `PansuC2`, Lean module
  system, Lean v4.35.0-rc2 / Mathlib v4.35.0-rc2). Their docstrings cite the corresponding results of CKL-JS and CKL-RIG
  by their printed numbers or, for lemmas of the development's own proof, describe the statement they formalize.
* **T1 bridge** (`PansuC2/T1/`, 23 files, ~4.3k lines): connects the ordinary definitions of the surface
  to the chart functionals. Main intermediate results, all for an *arbitrary* atlas of `∂Ω` with
  a partition of unity (`HPerimeterData`) and an arbitrary basis of the chart space:
  * `exists_isDefFun`: a domain with `C²` boundary has a global `C²` defining function `ρ`
    (local defining functions glued by a smooth partition of unity);
  * `exists_localGraph`, `LocalGraph.chart`: graph charts of `∂Ω` (implicit function theorem);
    `exists_graphAtlas`: a finite graph atlas with `HPerimeterData`; `isUnitNormal_unitN`: the outward
    unit normal (frame coordinates) is a `C¹` unit normal of every atlas;
  * `LocalGraph.gaussGreen`, **`gaussGreen_atlas`**: the Gauss–Green theorem on bounded `C²` domains in
    chart form, `∫_Ω div X = Σ_ℓ ∫ χ_ℓ ε_ℓ det[X∘φ_ℓ, ∂φ_ℓ]` for `X ∈ C¹_c`;
  * **`horizontalPerimeter_eq_Pc`**: `P_H(Ω) = P_c(Id)` (De Giorgi perimeter = chart perimeter);
  * **`volume_eq_Vc`**: `|Ω| = V_c(Id)`;
  * `IsPosDiffeo.perimeter_eq`, `IsPosDiffeo.volume_eq`: `P_c(Ψ) = P_H(ΨΩ)`, `V_c(Ψ) = |ΨΩ|` for `C²`
    diffeomorphisms with positive Jacobian (transported atlas);
  * `vpHomeo`, `isPosDiffeo_vpHomeo`: `δ_λ ∘ (Id + sU)` is such a diffeomorphism for small `|s|`;
  * `contDiff_setIntegral_param`, `volume_affFam_image`: `s ↦ |(Id + sU)Ω|` is `C^∞` near `0`;
  * `vpStable_of_stable`: surface stability ⇒ chart-model stability `VPStable`.
  Sanity/non-vacuity (`PansuC2/T1/Sanity.lean`): the Euclidean unit ball has `C²` boundary
  (`hasC2Boundary_euclBall`), so all hypotheses of `stable_rigidity` except stability are
  satisfiable, and the hypotheses of `gaussGreen_atlas` are satisfiable (`gaussGreen_euclBall`).
  `PansuC2/PansuBallBoundary.lean`: the unit Pansu ball has `C²` boundary
  (`hasC2Boundary_pansuBall`; caps `±t − h_P(|z|)`, `C²` but not `C³` at the poles; equator
  `|z| − cos(t_P⁻¹(t))` with the local inverse of `t_P(u) = u/2 + sin(2u)/4`).
  Non-vacuity of the *stability* hypothesis is direction (i) ⇒ (ii) (the Pansu sphere is stable,
  CKL-JS), target T2: **done and advertised** as `StableRigidity.pansu_stable` (below), so all
  hypotheses of `stable_rigidity` are jointly satisfiable (by `a · δ_r 𝔅`).
* **T2 (done, 2026-10-20): `StableRigidity.pansu_stable`**, CKL-RIG Thm 1.1 (i) ⇒ (ii): for `n ≥ 2`,
  `a ∈ ℍⁿ`, `r > 0`, `a · δ_r(𝔅)` is volume-preserving stable (proof `PansuC2.MB.pansu_stable`,
  `PansuC2/T2/PansuStable.lean`). Route: direct proof of `Q ≥ 0` on the volume
  constraint by slice averaging, a CR Poincaré inequality on `S^{2n−1}` and explicit 1D ground states,
  instead of the source's Friedrichs form and full Jacobi spectrum. Done (steps R1–R3, R6, R5,
  `PansuC2/T2/`):
  * R3, `Radial.lean`: the zonal Poincaré inequality `zonal_poincare`
    (`(k+1)∫cos^kF² ≤ ∫cos^kF'²` if `∫cos^kF = 0`, ground-state identity), the dilation pairing
    `zonalForm_dil_left` (CKL-JS (5.7) on the constant angular sector) and
    `radial_stability`: for `n ≥ 2`, `f ∈ C¹(ℝ)` with `∫_{−π/2}^{π/2} cos^{2n}u f = 0`,
    `(2n−2)∫cos^{2n−2}u f² ≤ ∫cos^{2n}u f'²`. Sanity: the constraint is necessary
    (`radial_stability_fails_without_constraint`, `f = 1`), the hypotheses hold for `f = sin`.
  * R2, `CRSphere`, `SphereIBP`, `CRForms`, `CRPoly`, `CRSpectral`, `CRPoincare`: the **CR Poincaré
    inequality** `CR.crPoincare`: for a complex inner product space `V` of dimension `n`, any
    additive Haar measure `μ` on `V` and `ψ ∈ C¹(V; ℝ)` with `∫_S ψ dω = 0` (`ω = μ.toSphere`,
    `S` the unit sphere), `(2n−2)∫_S ψ² dω ≤ ∫_S |∇_bψ|² dω`, where `∇_bψ = CR.horGrad ψ` is the
    projection of the gradient onto the CR distribution `ξ_ζ = ζ^⊥ ∩ (iζ)^⊥` (sanity:
    `horGrad_mem_xi`, `inner_horGrad` = the source's defining property `g(∇_bψ, Y) = Yψ`, `Y ∈ ξ`).
    Sharp: `crPoincare_sharp` (every real-linear function has mean zero and gives equality);
    `crPoincare_fails_without_mean` (`ψ = 1`). Proof by polynomial algebra (the action of `−Δ_b` on
    monomials in `(z, z̄)`, eigenvalue `λ_{p,q} = 4pq + (2n−2)(p+q)` up to lower degree), a
    finite-dimensional spectral argument on restrictions of polynomials, duality, and
    Stone–Weierstrass; no spherical harmonics.
  * R1, `Slice.lean`: the Jacobi form of the unit Pansu sphere in `(u, ζ) ∈ I × S^{2n−1}`,
    `Slice.Qmodel` (CKL-JS (3.6)), the slice decomposition
    `Q(φ) = |S| Q_rad(φ₀) + Q(φ − φ₀)` (`slice_decomposition`, `volModel_eq`), and with R2, R3:
    **`Slice.pansu_model_stability`**: for `n ≥ 2` and `φ ∈ C¹(ℝ × V)` with
    `∫_I∫_S cos^{2n}u φ dω du = 0` (`∫ φ dσ_H = 0`), `Q(φ) ≥ 0` (CKL-JS Corollary 1.4 on
    such functions). Sanity: `Qmodel_one_neg` (the constraint is needed), `model_stability_hyps_sin`.
  * R6, `Invariance.lean`: `P_H(a · E) = P_H(E)`, `P_H(δ_r E) = r^{2n+1} P_H(E)` (De Giorgi
    perimeter, arbitrary sets `E`; `horizontalPerimeter_heisMul_image`,
    `horizontalPerimeter_heisDil_image`), `|a · E| = |E|`, `|δ_r E| = r^{2n+2}|E|`; `HasC2Boundary` and
    `IsVolumePreservingStable` are invariant under `q ↦ a · δ_r q` (`hasC2Boundary_transDil_iff`,
    `isVolumePreservingStable_transDil_iff`), so T2 reduces to the unit Pansu ball. Sanity:
    `hasC2Boundary_transDil_pansuBall`, `volume_pansuBall_pos_lt_top`.
  * R5, `ParamNorm`, `JetFamily`, `NonlinearChart`, `NonlinearGlobal`, `Variation`: perimeter and
    volume along **arbitrary** jointly smooth variations `Ψ` (`Ψ₀ = Id`, no support or diffeomorphism
    assumption) of a bounded open `Ω` with `C²` boundary, `n ≥ 2`:
    `Var.perimeterAlong_differentiable` (regularity, see "Deviations" below),
    `Var.hasDerivAt_perimeterAlong` (`P'(0) = δP[W]`, `P''(0) = d²/ds²|₀ P_c(Id + sW) + δP[A]`,
    `W = ∂_τΨ|₀`, `A = ∂_τ²Ψ|₀`, any atlas of `∂Ω` with `HPerimeterData`),
    `Var.hasDerivAt_volumeAlong` (the same for `|Ψ_τΩ|`), and `Var.vp_derivs_of_HZeroEq`: along a
    volume-preserving variation of a boundary with `H₀ ≡ h` (and the first variation formula),
    `P'(0) = 0` and `P''(0) = Hess_h(W, W)`. Chart level (the affine-family theorems of the chart model
    generalized to nonlinear families): `HPerimeterData.eventually_hasDerivAt_Pc_family`,
    `hasDerivAt_deriv_Pc_family`, `deriv2_Pc_family`, `deriv2_Vc_family`. Sanity
    (`VariationSanity.lean`): the translation family `p + τa` is a volume-preserving variation and
    satisfies the hypotheses for the Pansu ball.
  * A0, `ModelBall.lean`: the atlas `MB.ballAtlas n` of `∂𝔅` (two cap graph charts and one
    meridian chart `w ↦ ι(|w| − π/2, w/|w|)` over `0 < |w| < π`, covering `𝒮_reg`),
    `MB.unitN_eq_Nmod` (the outward normal of *any* global defining function of `𝔅` is the model
    normal of CKL-RIG Proposition 2.1), `MB.ballAtlas_HZeroEq_unitN` (`H₀ ≡ 2n`, CKL-RIG Proposition 2.1).
  * R4b, `MeridForms`, `MeridArea`, `MeridIntegral`, `BallPartition`, `MeridExt`, `HessIndep`,
    `ModelHessian`: in the meridian chart `|𝔖|² = 2n+2`, `Zu = −1`, `q = (2n−2)/cos²u`
    (CKL-JS (3.4)), `|∇^H f|² = f_u² + |∇_b f|²/cos²u`, `σ_H` density `cos^{2n}u/r^{2n−1}`
    (CKL-JS Corollary 3.2, Gram determinant in an adapted orthonormal basis), polar coordinates;
    `Var.hessF_indep`, `Var.deltaV_indep` (the chart forms do not depend on the atlas);
    **`MB.hessF_eq_Qmodel`**: for a `C¹` field vanishing near the poles,
    `Hess_{2n}(U, U) = Q_model(φ̃)` and `δV[U] = ∫∫ cos^{2n}u φ̃` (CKL-JS Corollary 1.2 + CKL-JS
    (3.6)); **`MB.hessF_nonneg_of_vanishing`**: with `δV = 0`, `Hess_{2n}(U, U) ≥ 0` (CKL-JS
    Corollary 1.4 on fields supported in `𝒮_reg`).
  * R4a, `HessCutoff`: **`MB.tendsto_cut`**: with the pole cut-offs `χ_t`,
    `Hess(χ_t W, χ_t W) → Hess(W, W)` and `δV[χ_t W] → δV[W]` (dominated convergence; domination
    `M(1 + |z|⁻³)`, integrable since `2n ≥ 4`; CKL-JS Proposition 5.1 is used only through this
    limit).
  * Assembly, `PansuStable`: `MB.hessF_nonneg` (`Hess_{2n}(W, W) ≥ 0` on `δV[W] = 0` for all smooth
    `W`, by the corrected fields `χ_t W − c_t K₀`), `MB.pansuBall_stable`, `MB.pansu_stable` (R6).
  The equivalence `stable_iff_pansu` (2026-10-21) combines this with `stable_rigidity` through the
  separation statement `∂Ω = a · δ_r 𝒮 ⇒ Ω = a · δ_r 𝔅` (`PansuC2/T2/Separation.lean`).

| Source | Lean | Status |
|---|---|---|
| CKL-RIG §2.1, unit Pansu ball/sphere `Ω`, `𝒮 = ∂Ω` | `StableRigidity.pansuBall`, `pansuSphere`, `pansuSphere_eq` | advertised, proved |
| CKL-RIG Thm 1.1 (ii) ⇒ (i) | `StableRigidity.stable_rigidity` (proof `PansuC2.stable_rigidity_surface`) | advertised, proved |
| CKL-RIG Thm 1.1 addendum, radius `2n/h` (`h` of CKL-RIG Lemma 3.1) | `StableRigidity.stable_rigidity_radius` (proof `PansuC2.stable_rigidity_surface_radius`) | advertised, proved |
| CKL-RIG Thm 1.1 addendum, `H_Σ = h > 0` on `Σ*` | — | not formalized (mean curvature not on the surface) |
| unit Pansu ball has `C²` boundary (sanity) | `PansuC2.hasC2Boundary_pansuBall` | proved |
| CKL-RIG Thm 1.1 (ii) ⇒ (i), chart model | `PansuC2.stable_rigidity_chartModel` (from `PansuC2.C2_rigidity_general`) | proved, intermediate |
| Gauss–Green on bounded `C²` domains (classical; used in CKL-JS §2 and CKL-RIG) | `PansuC2.gaussGreen_atlas` | proved, intermediate |
| `P_H(Ω) = ∫_Σ |N_H| dσ` in chart form ("Measures") | `PansuC2.horizontalPerimeter_eq_Pc` | proved, intermediate |
| CKL-JS Corollary 1.4 on the constant angular sector (CKL-JS Proposition 6.1, `(d,m) = (0,0)`, with CKL-JS (5.7)): radial Jacobi form `≥ 0` on the volume constraint | `PansuC2.Radial.radial_stability` (`zonal_poincare`, `zonalForm_dil_left`, `radial_eq_zonal`) | proved, intermediate (T2 step R3) |
| CKL-JS §"Angular conventions": CR gradient `∇_b` of `S^{2n−1}` | `PansuC2.CR.horGrad` (sanity `horGrad_mem_xi`, `inner_horGrad`) | defined |
| CKL-JS Proposition 4.2 (least positive eigenvalue `2n−2` of `−Δ_b` on `S^{2n−1}`), as the CR Poincaré inequality | `PansuC2.CR.crPoincare` (statement `CRPoincareIneq`); sharpness `crPoincare_sharp` | proved, intermediate (T2 step R2) |
| CKL-JS (3.6) in `(u, ζ)`; slice decomposition | `PansuC2.Slice.Qmodel`, `slice_decomposition`, `volModel_eq` | proved, intermediate (T2 step R1) |
| CKL-JS Corollary 1.4 in `(u, ζ)` coordinates, for `φ ∈ C¹(ℝ × V)` | `PansuC2.Slice.pansu_model_stability` | proved, intermediate |
| left translations / dilations: `P_H(a·δ_r E) = r^{2n+1}P_H(E)`, `|a·δ_r E| = r^{2n+2}|E|`; invariance of `C²` boundary and stability (used implicitly in CKL-RIG Thm 1.1 (i)) | `PansuC2.Inv.horizontalPerimeter_transDil_image`, `volume_transDil_image`, `hasC2Boundary_transDil_iff`, `isVolumePreservingStable_transDil_iff` | proved, intermediate (T2 step R6) |
| CKL-JS Theorem 1.1 (i) / Prop. 2.6 CKL-JS Proposition 2.6, regularity for smooth families (perimeter and volume twice differentiable at `0`) | `PansuC2.Var.perimeterAlong_differentiable`, `Var.differentiability_conjuncts` | proved, intermediate (T2 step R5) |
| CKL-JS Proposition 2.6 for nonlinear families: `P''(0) = Hess_P(W,W) + δP[A]`, `V''(0) = Hess_V(W,W) + δV[A]` | `PansuC2.Var.hasDerivAt_perimeterAlong`, `hasDerivAt_volumeAlong` (chart level: `HPerimeterData.deriv2_Pc_family`, `deriv2_Vc_family`) | proved, intermediate (T2 step R5) |
| CKL-RIG Lemma 3.1 (second part) for nonlinear volume-preserving variations: `P'(0) = 0`, `P''(0) = Hess_h(W,W)` when `H₀ ≡ h` | `PansuC2.Var.vp_derivs_of_HZeroEq` | proved, intermediate (T2 step R5) |
| CKL-RIG Thm 1.1 (i) ⇒ (ii) (CKL-JS Cor. 1.4 via Cor. 1.2, Thm 1.1), for the bounded side `a · δ_r 𝔅` | `StableRigidity.pansu_stable` (proof `PansuC2.MB.pansu_stable_hyps`) | advertised, proved |
| regularity of `P_H` along variations (CKL-JS Thm 1.1 (i), Prop. 2.6): differentiability conjuncts automatic | `StableRigidity.isVolumePreservingStable_iff` (proof `PansuC2.MB.isVolumePreservingStable_iff`) | advertised, proved |
| CKL-JS Corollary 1.2 for jointly smooth families with velocity vanishing near the poles, with the surface `jacobiForm` | `PansuC2.Spectrum.hasDerivAt_energyAlong`, `hasDerivAt_perimeterAlong_of_vp` (`PansuC2/Spectrum/Bridge.lean`) | proved, internal (not compared) |
| CKL-JS §6: normal speed of `K_v + cT` is `transSpeed`; CKL-JS (5.6) for the dilation | `PansuC2.Spectrum.isNormalSpeed_transSpeed`, `isNormalSpeed_dilation` | proved, internal (not compared) |
| CKL-JS §3.3, Corollary 3.2: the coordinates `Ψ(u, ζ)` of `𝒮_reg` | `PansuC2.Spectrum.pansuParam`, `pansuParam_bijOn` | proved, internal |
| CKL-JS Corollary 1.4 for smooth ambient fields on `𝒮` (`Hess_{2n} ≥ 0` on `δV = 0`) | `PansuC2.MB.hessF_nonneg` (R4b: `MB.hessF_nonneg_of_vanishing`, R4a: `MB.tendsto_cut`) | proved, intermediate |
| CKL-RIG Proposition 2.1 and CKL-JS Corollary 3.2 in the meridian chart (`H₀ = 2n`, `q = (2n−2)sec²u`, `σ_H = cos^{2n}u du dω`) | `PansuC2.MB.model_H0C_merid`, `model_qC_merid`, `sigmaH_merid` | proved, intermediate |
| separation: bounded nonempty open `Ω` with `∂Ω = a · δ_r 𝒮` is `a · δ_r 𝔅` (implicit in CKL-RIG Thm 1.1) | `StableRigidity.eq_transDil_pansuBall_of_frontier` (proof `PansuC2.Sep.eq_transDil_pansuBall_of_frontier`) | advertised, proved |
| CKL-RIG Thm 1.1 (i) ⇔ (ii) | `StableRigidity.stable_iff_pansu` (proof `PansuC2.Sep.stable_iff_pansu`) | advertised, proved |
| CKL-RIG Thm 1.1 (ii) ⇔ (iii) | — | not formalized |

### Deviations from the source (statement surface)

* **Addendum of CKL-RIG Theorem 1.1 only partly formalized.** The theorem's last sentence ("`H_Σ = h > 0`
  on `Σ*` and the sphere has radius `2n/h`") involves the horizontal mean curvature, which the statement
  surface does not define. `stable_rigidity` omits it; `stable_rigidity_radius` states the radius
  through the value `h = (2n+1)P_H(Σ)/((2n+2)|Ω|)` of CKL-RIG Lemma 3.1. `H_Σ = h` is not stated.
* **Stability includes differentiability.** `IsVolumePreservingStable` asks, for every variation, that
  `τ ↦ P_H(Ψ_τ Ω)` be differentiable near `0` with derivative differentiable at `0`, besides
  `P' (0) = 0` and `P''(0) ≥ 0`. The source's notion presupposes the derivatives. **That the
  conjuncts hold for every bounded open `Ω` with `C²` boundary and `n ≥ 2` is a theorem, advertised
  as `StableRigidity.isVolumePreservingStable_iff`** (2026-10-21; T2 step R5):
  `PansuC2.Var.differentiability_conjuncts` (from `PansuC2.Var.perimeterAlong_differentiable`, which
  also gives the volume). It is CKL-JS Theorem 1.1 /
  CKL-JS Proposition 2.6, regularity part, for jointly smooth families; the proof
  follows the source: cut-off globalization `Φ_τ = Id + χ(Ψ_τ − Id)` (`χ = 1` near `Ω̄`, a positive
  `C²` diffeomorphism for small `|τ|`, `Φ_τΩ = Ψ_τΩ`), transport `P_H(Φ_τΩ) = P_c(Φ_τ)`
  (`horizontalPerimeter_eq_Pc`, `IsPosDiffeo.perimeter_eq`), and differentiation of the chart
  integrals across the characteristic set (rank bound, uniform sublevel bound, `|G|⁻¹ ∈ L¹`, `n ≥ 2`).
  The conjuncts prevent Mathlib's junk value `deriv f 0 = 0` from making the condition vacuous
  (relevant for the converse direction T2). As a hypothesis of `stable_rigidity` they are not used by
  the proof.
* **No stationarity notion on the surface.** `IsVolumePreservingStationary` was removed from
  `Challenge.lean`/`Surface.lean` (2026-10-21, it was unused); (iii) is not formalized.
* **Variations.** `IsVolumePreservingVariation Ω Ψ`: `(τ, p) ↦ Ψ_τ(p)` jointly `C^∞` on `ℝ × ℍⁿ`,
  `Ψ₀ = Id`, `|Ψ_τ Ω| = |Ω|` for `τ` near `0`. The source asks for a family of diffeomorphisms of a fixed
  neighbourhood; for jointly smooth families with `Ψ₀ = Id` this holds near `Ω̄` for small `|τ|`, and only
  the germ at `τ = 0` matters. The proof only uses the families `δ_{Λ(τ)} ∘ (Id + β(τ)U)`.
* **`C²` boundary** as local sublevel sets `Ω ∩ W = {f < 0} ∩ W`, `f ∈ C²(W)`, `df ≠ 0` (equivalent to the
  local-graph definition by the implicit function theorem; the development derives the local graphs).
* **Horizontal perimeter**: the De Giorgi (total variation) definition, as in the sub-Riemannian literature (FSSC).

### Deviations in the T2 intermediate results (not advertised)

* **Function classes.** `crPoincare` is stated for `ψ ∈ C¹(V; ℝ)` (an ambient `C¹` function; only
  its restriction to `S` and tangential derivatives enter), not for the form domain of `−Δ_b`;
  `pansu_model_stability` for `φ ∈ C¹(ℝ × V)` (jointly), not for the energy space `𝓔_n` of the
  source. This is what route R needs (compactly supported test functions on `𝒮_reg` and one fixed
  radial correction).
* **Round measure.** `dω = μ.toSphere` for an arbitrary additive Haar measure `μ` on `V` (Mathlib's
  cone construction); the statements are homogeneous in `ω`, so the normalization is irrelevant.
* **Constant.** `CRPoincareIneq` uses `2n − 2` with `n = dim_ℂ V`; for `n = 1` it is the trivial
  `0 ≤ ∫|∇_bψ|²` (indeed `∇_b = 0` on `S¹`), and the main T2 results assume `n ≥ 2` as the source.

## How this formalization was made

The formalization was produced with Claude Opus 5.5 (Anthropic) in two stages. First, a single <!-- private-refs: ok -->
detailed LaTeX note working out the arguments of CKL-JS and CKL-RIG was written with the model, with
editorial guidance by Dario Sterzi. Then the Lean development was autoformalized from that note. The
note is not part of this repository; the docstrings cite the preprints CKL-JS and CKL-RIG directly.
The statements of `Challenge.lean` were checked against CKL-RIG and CKL-JS (arXiv v1) by fresh model <!-- private-refs: ok -->
review passes, plus targeted checks by hand and sanity lemmas in Lean (`docs/statement-review.md`); the
proofs are checked by `lake comparator`.

## Checks

```text
lake exe cache get
lake build
(cd docbuild && lake build PansuC2:docs)
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

The full check set needs Linux, Git, Ruby, Python 3 and `bwrap` (bubblewrap, the sandbox of
`lake comparator`); `python3 scripts/check-lean-sources.py` checks the source requirements.

## Submission

Submissions to the Palomar registry follow the
[Palomar submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
and go through the [submission form](https://submit.palomar-registry.org/) with the full
40-character commit SHA of the final snapshot.
