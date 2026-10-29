# PLAN

## Goal

Palomar-ready formalization of CKL-RIG's main theorem (stability rigidity) and the parts of CKL-JS it
needs, with a Challenge surface a referee would accept as a faithful statement.

## Targets

- **T0 statement surface.** Define in `Challenge.lean`, with ordinary Mathlib notions where possible:
  ℍⁿ (on ℂⁿ × ℝ), bounded open Ω with C² boundary, horizontal perimeter and volume, the outward normal,
  volume-preserving stability (second variation along volume-preserving C² deformations), the Pansu
  sphere and its translates/dilates. Fidelity question to settle first: the chart functionals
  P_c, V_c of the chart model are not ordinary notions; the surface should use either the Hausdorff-measure perimeter
  ∫_Σ |N_H| dℋ^{2n} or the De Giorgi/divergence definition, and Lebesgue volume, with the
  identification proved.
- **T1** CKL-RIG, stable ⇒ Pansu sphere (chart model, then connect to T0).
- **T2** CKL-RIG, Pansu sphere ⇒ stable: global second variation of the sphere and its Jacobi spectrum
  (CKL-JS Cor. 1.2, Thm. 1.3, Cor. 1.4 as cited in CKL-RIG).
- **T3** stable ⇔ stationary with index one.
- **T4** single-field criterion (CKL-RIG).
- **T5** (optional) isoperimetric corollary for regions with C² boundary.
- **T6** Jacobi spectrum of the unit Pansu sphere (CKL-JS Theorem 1.3), with multiplicities; see
  "T6 plan" below and `docs/statement-review.md` §2.
- **T7** the kernel of the Jacobi operator of the unit Pansu sphere: exactly the normal speeds of the
  Heisenberg translations (last sentence of CKL-JS Theorem 1.3); see "T7 plan" below.

## T0 design: the Challenge surface for CKL-RIG Theorem 1.1 ("Stability rigidity")

### What the source says (read 2026-10-18)

CKL-RIG §1 (Theorem CKL-RIG Theorem 1.1), with the definitions of §1, §3.1 (CKL-RIG Lemma 3.1) and
CKL-JS §2:

* `ℍⁿ = ℂⁿ × ℝ`, `(z,t)(w,s) = (z+w, t+s+Im⟨z,w⟩)`, `⟨z,w⟩ = Σ z_j w̄_j` (linear in the first slot);
  `δ_r(z,t) = (rz, r²t)`; Haar volume `dz dt` (Lebesgue on `ℝ^{2n+1}`).
* "Open set with `C²` boundary": near each boundary point it lies on one side of a `C²` graph and has
  that graph as its boundary.
* Horizontal perimeter `P_H`: we use the De Giorgi / total-variation
  definition `P_H(E) = sup{∫_E div φ dx : φ ∈ C¹_c(ℍⁿ; 𝒟), |φ| ≤ 1}` (`div` the Euclidean divergence of the
  horizontal field `Σ a_j X_j + b_j Y_j`); for `C¹` boundaries it equals `∫_Σ |N_H| dσ_{g₁}` (FSSC).
  CKL-RIG writes `P_H(Σ)` without restating the definition.
* Volume-preserving **stationary**: the first perimeter derivative vanishes along every smooth ambient
  variation preserving the enclosed volume exactly; **stable**: in addition the second perimeter
  derivative is `≥ 0` along every such variation. A variation is `Φ_τ`, `Φ₀ = Id`, a diffeomorphism of a
  fixed neighbourhood for small `τ`; derivatives are taken at `τ = 0`.
* (iii) uses `ind(𝓑_h)`, `𝓑_h(U,X) = ∂_r∂_s|₀ (P_H − hV)((Id + rU + sX)Ω)` on `C²` ambient fields, the
  index being the sup of dimensions of negative-definite subspaces, `h` the multiplier of
  CKL-RIG Lemma 3.1.
* (i) "`Σ` is a left translate and a Heisenberg dilation of a Pansu sphere": `Σ = a·δ_r(𝒮)`,
  `𝒮 = ∂{|z| < 1, |t| < h_P(|z|)}`, `h_P(r) = (arccos r + r√(1−r²))/2`. Addendum: `H_Σ = h > 0`, radius `2n/h`.

### Proposed Challenge surface (ordinary Mathlib notions only)

* `Heis n := EuclideanSpace ℂ (Fin n) × ℝ` (a type synonym only for readability), `heisMul`,
  `heisDil r`, the left translation `a · p`. Volume: Mathlib's `volume` on the product (Lebesgue measure of
  the real inner product space `ℂⁿ` times Lebesgue on `ℝ`), i.e. `dz dt`.
* Horizontal lift of `w ∈ ℂⁿ` at `p = (z,t)`: `hor p w = (w, Im⟨z,w⟩)` (`= Σ a_j X_j + b_j Y_j` for
  `w = a + ib`); divergence `div F p = trace (fderiv ℝ F p)`.
* `horizontalPerimeter E : ℝ≥0∞ := ⨆ φ admissible, ofReal (∫ x in E, div (hor · ∘ φ) x)`, admissible =
  `ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ p, ‖φ p‖ ≤ 1`, `φ : Heis n → ℂⁿ`.
  (De Giorgi definition: no normal, no surface measure, no chart. It is the standard definition in the sub-Riemannian literature.)
* `HasC2Boundary Ω`: every `p ∈ frontier Ω` has an open neighbourhood `W` and `f ∈ C²(W)` with
  `fderiv f ≠ 0` on `W` and `Ω ∩ W = {q ∈ W | f q < 0}` (equivalent to the source's local-graph
  definition by the implicit function theorem; a sanity lemma shows the unit Pansu ball qualifies, and
  that a local graph description implies it).
* `IsVolPresVariation Ω Ψ`: `Ψ : ℝ → Heis n → Heis n`, `ContDiff ℝ ∞ (uncurry Ψ)`, `Ψ 0 = id`, and
  `∀ᶠ τ in 𝓝 0, volume (Ψ τ '' Ω) = volume Ω`. (Joint smoothness and `Ψ₀ = Id` already make `Ψ_τ` a
  diffeomorphism of a neighbourhood of the compact `Ω̄` for small `τ`; only the germ at `0` matters.)
* `perimAlong Ω Ψ τ := (horizontalPerimeter (Ψ τ '' Ω)).toReal`;
  `VolPresStationary Ω := ∀ Ψ, IsVolPresVariation Ω Ψ → deriv (perimAlong Ω Ψ) 0 = 0`;
  `VolPresStable Ω := ∀ Ψ, … → deriv … 0 = 0 ∧ 0 ≤ deriv (deriv (perimAlong Ω Ψ)) 0`.
  (Mathlib `deriv`. **Revised 2026-10-19**: both definitions now also assert the differentiability
  of `perimAlong` (near `0`, and of its derivative at `0`), see Status.)
* `pansuSphere n := {p | ‖p.1‖ ≤ 1 ∧ |p.2| = h_P ‖p.1‖}` (= frontier of the unit Pansu ball, sanity
  lemma), `IsPansuSphere Σ := ∃ a, ∃ r > 0, Σ = (fun q => a * δ_r q) '' pansuSphere n`.
* Main statement (direction (ii) ⇒ (i), the part the chart model covers):
  `2 ≤ n → Bornology.IsBounded Ω → Ω.Nonempty → IsOpen Ω → HasC2Boundary Ω → VolPresStable Ω →
  IsPansuSphere (frontier Ω)`. Later: (i) ⇒ (ii) (T2) and (ii) ⇔ (iii) (T3) with `𝓑_h` and the index
  defined from `perimAlong` along `Id + rU + sX`.

### How to connect the surface to the chart functionals

The chart-model theorem `C2_rigidity_general` takes an atlas `c` of `C2Chart`s of `S`, `HPerimeterData σ`, a `C¹` unit
normal `N`, `σ.VPStable` (stability **only** along `Ψ_s = δ_{λ(s)} ∘ (Id + sU)`, `U` smooth compactly
supported, `δV[U] = 0`, for the chart functionals `P_c`, `V_c`) and `0 < V_c(Id)`. To use it from the
surface one must produce `c, σ, N` from `HasC2Boundary`, and prove, for every `C²` domain `Ω'` and every
atlas with partition of unity of `∂Ω'`, `(★) P_H(Ω') = P_c` and `|Ω'| = V_c` (`N` outward). Applied to
`Ω' = Ψ_s(Ω)` with the atlas `Ψ_s ∘ φ_ℓ` (`Ψ_s` a global diffeomorphism for small `|s|`), `(★)` turns
surface stability into `σ.VPStable` (the chart-model families, with `λ` smoothed off `s = 0`, are volume-preserving
variations in the surface sense), and gives `0 < V_c(Id) = |Ω|`.

Mathlib v4.35 (checked): change of variables `integral_image_eq_integral_abs_det_fderiv_smul` (yes);
global inverse for perturbations of the identity `ApproximatesLinearOn.toHomeomorph` (yes); implicit
function theorem with `C^k` regularity `ImplicitContDiff` (yes); divergence theorem only on boxes
(`integral_divergence_of_hasFDerivAt_off_countable`) and integration by parts on the whole space (yes);
Euclidean Hausdorff measure `μHE[d]` and the area formula **for linear maps only**
(`LinearMap.hausdorffMeasure_image`, `NormDet.lean`); **no** nonlinear area formula, **no** Gauss–Green on
`C¹`/`C²` domains, no surface measure of embedded submanifolds. The chart model supplies chart independence of
chart integrals (`integral_eq_of_transition`, `integral_partition_eq`), smooth chart partitions
(`exists_smoothChartPartition`), Stokes on the closed hypersurface in chart form, `exists_HPerimeterData`.

Options (line estimates for this code base, Lean+Mathlib v4.35):

| | perimeter in Challenge | what must be proved for `(★)` | estimate |
|---|---|---|---|
| **A** | De Giorgi sup (above) | Gauss–Green `∫_Ω div X = Σ_ℓ∫χ_ℓ ε_ℓ det[X∘φ_ℓ, ∂φ_ℓ]` for `C¹_c` fields on a `C²` domain (local flattening by the implicit function theorem + change of variables + Fubini + FTC, then gluing with a smooth partition and chart independence); `≤` of the sup pointwise (`|φ| ≤ 1`); `≥` by `φ_ε = Ñ_H/√(|Ñ_H|²+ε²)` (a `C¹` ambient extension of `N_H`) and monotone convergence; volume = GG with `t∂_t` | GG 1000–1600, sup 400–600, volume 150 |
| **B** | `∫_Σ |N^E_H| dμHE[2n]` (Euclidean Hausdorff measure, Euclidean normal from local defining functions) | the nonlinear area formula for `C¹` embeddings (Federer-style, as `Jacobian.lean` but rank-deficient; ~1300 lines there), well-definedness of the normal, plus GG anyway for the volume `V_c = |Ω|` | area formula 2000–3500, + GG 1000–1600 |
| **C** | chart functionals of the chart model (`P_c`, `V_c` in the Challenge) | nothing | 0, but not an ordinary notion: fails the fidelity gate |

Common to A and B: `C²` boundary ⇒ atlas + `HPerimeterData` + `C¹` outward unit normal (implicit function
theorem; `exists_HPerimeterData`) 600–900; `Id + sU` and `δ_λ∘(Id+sU)` global diffeomorphisms for small
`|s|`, `C²` boundary preserved, frontier of the image = image of the frontier 300–500; `s ↦ |(Id+sU)Ω|`
polynomial for small `|s|` (change of variables, `det(I + s DU)`), smoothing of `λ` off `0`, surface
stability ⇒ `σ.VPStable` (eventual equality ⇒ equal first and second `deriv`) 300–500; orientation:
`N` outward ⇒ `ε_ℓ` consistent and `V_c(Id) = +|Ω|` 200–300; `pansuSphere` ↔ `modelSetDil`
(`surf`, `dil`, `toProd`) 150–300; Challenge definitions + sanity lemmas + non-vacuity 300–400.

Totals: **A ≈ 3.5–5.5k lines**, B ≈ 5–8k lines.

**Recommendation: A.** It is the definition used by the sub-Riemannian literature
(FSSC, Garofalo–Nhieu, CDPT), it involves only Lebesgue integrals and derivatives, and its only heavy
ingredient (Gauss–Green on `C²` domains) is needed in every option anyway (for `V_c = |Ω|`). A theorem
`P_H(Ω) = ∫_Σ |N_H| dσ` with Hausdorff measure (B) can be added later as a supplementary statement, not on
the Challenge path. Directions (i) ⇒ (ii) and (ii) ⇔ (iii) (T2, T3: CKL-JS spectrum, index) are separate
and much larger; Phase 1 advertises only what is proved.

## T2 plan: (i) ⇒ (ii), every `a · δ_r(𝔅)` is volume-preserving stable (written 2026-10-19)

Target (not advertised until proved): for `n ≥ 2`, `a ∈ ℍⁿ`, `r > 0`,
`IsVolumePreservingStable ((fun q => heisMul a (heisDil r q)) '' pansuBall n)`, including the
differentiability conjuncts. With T1 this makes every hypothesis of `stable_rigidity` satisfiable.

### What the source does (CKL-JS, read 2026-10-19)

* CKL-JS Theorem 1.1 and CKL-JS Proposition 2.6: for a compact `C²`
  boundary and jointly `C³` families, `τ ↦ P_H(Φ_τΣ)` and `τ ↦ V(Φ_τΩ)` are `C²`, derivatives =
  integrals of the material density derivatives (integrable across `Σ_char` by the rank bound
  `rank D_zG ≥ n`, sublevel estimate, `n ≥ 2`); `𝓑_h` extends continuously to `C¹` fields.
* CKL-JS Corollary 1.2: on `𝒮`, `𝓑_{2n}(W₁,W₂) = Q(φ_{W₁},φ_{W₂})`, with `φ_W ∈ 𝓔_n` for all
  `C¹` fields, including fields moving the two poles (CKL-JS Proposition 5.1: `|G_±| = r/√(1−r²)`,
  `D_zG_±(0) = ∓J`, cap estimate `≤ Cε^{2n−3}`).
* CKL-JS Definition 4.1, CKL-JS Proposition 4.3: energy space, Friedrichs form domain (Hardy at the poles, Kato's
  representation theorem). In `(u,ζ) ∈ I × S^{2n−1}`, `I = (−π/2, π/2)`, `𝒮* ∋ ι(u,ζ)`:
  `Q(φ,φ) = ∫_I∫_S [cos^{2n}u φ_u² + cos^{2n−2}u (|∇_bφ|² − (2n−2)φ²)] dω du`, `dσ_H = cos^{2n}u du dω`,
  `∇_b` the CR (horizontal) gradient of `S^{2n−1}`.
* CKL-JS Proposition 4.2 (spherical harmonics by Hopf frequency, eigenvalues `Λ_{d,m} = d(d+2n−2) − m²`; least
  positive `2n−2`), CKL-JS Proposition 6.1 (Gegenbauer / Pöschl–Teller), CKL-JS Theorem 1.3
  (Thm 1.3: index one, nullity `2n+1`), CKL-JS (5.7) (`Q(φ_D,φ) = −2n∫φ dσ_H`,
  `φ_D = 1 + u tan u`), CKL-JS Corollary 1.4 (Cor 1.4: index one + dilation pairing ⇒ `Q ≥ 0` on
  `{∫φ dσ_H = 0}`).

### Mathlib v4.35 (checked)

No spherical harmonics, no Gegenbauer polynomials, no Sturm–Liouville theory, no Friedrichs extension /
representation theorem for closed forms, no Poincaré inequality on spheres, no Hardy inequality. Present:
`Measure.toSphere` and polar coordinates (`measurePreserving_homeomorphUnitSphereProd`), Stone–Weierstrass,
`ContinuousMap.toLp_denseRange`, finite-dimensional spectral theorem (`LinearMap.IsSymmetric.eigenvectorBasis`),
Fourier series on `AddCircle`, interval integration by parts, dominated differentiation under the integral.

### Route recommended: R ("direct inequality, no spectrum")

Avoid the energy space, the Friedrichs operator and the full spectrum. Only `Q(φ,φ) ≥ 0` on the volume
constraint is needed, and only for `φ ∈ C¹_c(𝒮_reg)`; the poles are handled on the Hessian side by
cut-offs. Mathematical content (numerically/symbolically checked, `scripts/t2num/*.py`: `radial.py` (mpmath), `cr.py`, `ident.py` (sympy), 2026-10-19):

1. **Slice decomposition.** `φ = φ₀ + φ_⊥`, `φ₀(u) = ⨍_S φ(u,·)`. Cross terms vanish, so
   `Q(φ) = |S| Q_rad(φ₀) + Q(φ_⊥)` with `Q_rad(f) = ∫_I cos^{2n}f'² − (2n−2)cos^{2n−2}f²`, and the
   constraint is `∫_I cos^{2n} φ₀ = 0`.
2. **Angular part (CR Poincaré on `S^{2n−1}`).** `∫_S |∇_bψ|² ≥ (2n−2)∫_S ψ²` for `∫_S ψ = 0` gives
   `Q(φ_⊥) ≥ ∫∫cos^{2n}(∂_uφ_⊥)² ≥ 0` directly (no radial argument needed). Sharp (equality for linear
   `ψ`: horizontal translations), so a genuine spectral gap is needed. Proof planned without harmonic
   analysis: (a) the ambient polynomial identity `(−Σ_{a<b}L_{ab}² + T²)P = λ_{p,q}P − |x|²ΔP` for
   `P` bihomogeneous of bidegree `(p,q)` in `(z, z̄)`, `λ_{p,q} = 4pq + (2n−2)(p+q)` (`L_{ab}` rotation
   fields, `T` Hopf field; verified with sympy for `n = 2, 3`); so on `W_D` = restrictions to `S` of
   polynomials of degree `≤ D`, `A = −Δ_b` preserves the degree filtration and acts on `W_d/W_{d−1}`
   on Hopf frequency `m` by `Λ_{d,m} ≥ (2n−2)d`; hence every eigenvalue of the symmetric `A|_{W_D}` is
   `0` (constants) or `≥ 2n−2` (frequency separation by a Vandermonde argument in `T`); (b) integration
   by parts on `S` for rotation fields (rotation invariance of `toSphere`); (c) for `ψ ∈ C¹(S)`,
   `∫|∇_bψ|² ≥ (2n−2)‖P_Dψ‖²` by duality with `v = A⁻¹P_Dψ` (no `C¹` density needed), and
   `P_Dψ → ψ` in `L²` (Stone–Weierstrass + `toLp_denseRange`).
3. **Radial part (1D, elementary).** With `F = f cos u`:
   `cos^{2n}f'² − (2n−2)cos^{2n−2}f² = cos^{2n−2}(F'² − (2n−1)F²) + (cos^{2n−1}u sin u f²)'`, so
   `Q_rad(f) = B(F) := ∫_I cos^{2n−2}(F'² − (2n−1)F²)`, and `∫cos^{2n}f = ∫cos^{2n−1}F`.
   * zonal Poincaré: `∫cos^k F'² ≥ (k+1)∫cos^k F²` if `∫cos^k F = 0` (`k = 2n−2`), by the
     ground-state (Picone) identity for the partner problem: `G = −cos^{−k}∫_{−π/2}^u cos^k F`,
     `∫cos^kF² = ∫cos^k F'G`, and
     `cos^k(−G' + k tan G)² − (k+1)cos^kG² + (k+1)(cos^{k−1} sin G²)' = cos^{k−2}(G' cos + G sin)² ≥ 0`;
   * dilation pairing: `F_D = cos u + u sin u` (`= cos u · φ_D`) solves
     `(cos^kF_D')' + (2n−1)cos^kF_D = 2n cos^{2n−1}`, so `B(F_D,F) = −2n∫cos^{2n−1}F`, `B(F_D) < 0`;
   * 2-plane argument: a `B`-negative `F` with `∫cos^{2n−1}F = 0` and `F_D` span a negative plane, which
     meets `{∫cos^kF = 0}`: contradiction. Hence `Q_rad(f) ≥ 0` on the volume constraint.
   Numerics: radial spectrum `−(2n−1), 0, 2n+1, 4n+4` (`n = 2,3,4`), constrained minimum `0`
   (attained by `tan u`), pairing identity to 12 digits.
4. **Hessian side.** For a `C^∞` field `W` with `δV[W] = 0` and the pole cut-offs `χ_ε = η(|z|/ε)`:
   `Hess_{2n}(W,W) = lim Hess_{2n}(χ_εW, χ_εW)` (density bound `|b(U,W)| ≲ |U|_{C¹}|W|_{C¹}(1 + |G|⁻¹)`,
   `|G_±| ≥ r` on the caps, `|D χ_ε| ≲ 1/ε`, error `O(ε^{2n−2})`); `Hess_{2n}(χ_εW,χ_εW) = 𝒥(χ_εφ_W)`
   (proved local pairing `HPerimeterData.localPairing`, `H₀ = 2n` from `ModelSanity`);
   `𝒥(ψ) = Q(ψ∘ι)` for `ψ ∈ C¹_c(𝒮_reg)` (one meridian chart `w ↦ ι(|w| − π/2, w/|w|)` on
   `0 < |w| < π` covering `𝒮_reg`, polar coordinates, `ModelArea`, `ModelShape`); and with a fixed radial
   `k ∈ C¹_c` with `∫k dσ_H ≠ 0`, `c_ε = ∫χ_εφ_W dσ_H / ∫k dσ_H → 0`:
   `Q(χ_εφ_W) ≥ 2c_εQ(φ_W,k) − c_ε²Q(k) → 0`. Hence `Hess_{2n}(W,W) ≥ 0`.
5. **Variations.** For `Ψ` with `IsVolumePreservingVariation 𝔅 Ψ`: cut-off globalization
   `Φ_τ = id + χ(Ψ_τ − id)` (`Φ_τ𝔅 = Ψ_τ𝔅`, a positive `C²` diffeomorphism for small `|τ|`), T1 transport
   `P_H(Φ_τ𝔅) = P_c(Φ_τ)`, `|Φ_τ𝔅| = V_c(Φ_τ)`. Nonlinear-family version of
   `eventually_hasDerivAt_Pc_affFam` / `hasDerivAt_deriv_Pc_affFam` (abstract lemma: `g(τ,y)` `C²` in `τ`,
   uniform bounds, `{g(τ,·) = 0}` null, `|g(0,·)|⁻¹ ∈ L¹` ⇒ `τ ↦ ∫χ|g(τ,·)|` differentiable near `0`
   with derivative differentiable at `0`), giving `P'' (0) = Hess_P(W,W) + δP[A]`,
   `V''(0) = Hess_V(W,W) + δV[A] = 0` (`A = ∂_τ²Ψ|₀`), `P'(0) = δP[W]`. Stationarity
   `δP[X] = 2nδV[X]` for all `C¹` `X` (`FirstVariation` + `H₀ = 2n`) gives `P'(0) = 0` and
   `P''(0) = Hess_{2n}(W,W) ≥ 0`. This is CKL-JS Thm 1.1 (i) for jointly smooth families; the abstract
   lemma holds for every `C²` boundary (`integrableOn_inv_norm_gdens`), so the README justification of
   the differentiability conjuncts becomes a theorem.
6. **Translations and dilations.** `P_H(a·E) = P_H(E)`, `P_H(δ_rE) = r^{2n+1}P_H(E)` (De Giorgi sup,
   change of variables), volume `r^{2n+2}`; conjugating variations by `q ↦ a·δ_r q` transfers stability.

### Rejected / alternative routes

* **S (source route)**: energy space + Friedrichs form + Gegenbauer completeness + spherical-harmonic
  decomposition + index count. Needs `L²` completeness of Gegenbauer families, Kato's representation
  theorem and the full harmonic decomposition: est. 15–25k lines. Not recommended.
* **Angular gap by dimension induction** (slice `S^N` by `S^{N−1}`, 1D Picone at each step) plus Hopf
  Fourier decomposition (Folland–Stein identity `‖∂_bf‖² − ‖∂̄_bf‖² = (2n−2)⟨−iTf,f⟩` for frequencies
  `m ≠ 0`, round Poincaré for `m = 0`): purely analytic, but needs iterated sphere coordinates and
  parametric Fourier series; est. 3–5k lines for step 2. Fallback if the polynomial route stalls.
* **Pure Picone on all of `𝒮`**: impossible for the angular part (no positive ground state on
  slice-mean-zero functions); used only in the 1D steps.

### Estimates (lines of Lean, this code base)

| step | content | estimate | risk |
|---|---|---|---|
| R3 | radial 1D lemmas (zonal Poincaré, dilation pairing, constrained `Q_rad ≥ 0`) | done, ~660 | — |
| R2 | CR Poincaré on `S^{2n−1}` (rotation IBP, polynomial algebra, finite-dim spectral step, density) | done, ~2.0k | — |
| R1 | slice decomposition on `I × S` (differentiation under `∫_S`) | done, ~440 | — |
| R4a | cut-off limit `Hess(W,W) = lim Hess(χ_εW,χ_εW)` | 600–1200 | medium |
| R4b | `𝒥(ψ) = Q(ψ∘ι)` (meridian chart in the atlas, polar coordinates, densities) | 1500–2500 | medium–high |
| R5 | nonlinear families: twice differentiability and the formula, globalization, stationarity | done, ~1.9k | — |
| R6 | translation/dilation invariance of `P_H`, `V`, stability | done, ~530 | — |
| A0 | `∂𝔅` atlas for the assembly: model atlas recast on `frontier (pansuBall n)`, `HPerimeterData`, `modelNormal = unitN ρ` on `𝒮` (hence `H₀ ≡ 2n` for `unitN ρ`) | 300–500 | low–medium |
| — | assembly, sanity (`stable_rigidity` hypotheses jointly satisfiable), Challenge/Solution | 300–600 | low |

Total ≈ 7–13k lines (as planned); done so far ≈ 5.5k (R1–R3, R6, R5). Remaining ≈ 2.7–4.8k: R4a, R4b,
A0, assembly. The highest remaining risk is R4b (identification of the chart second variation with
`Qmodel` on the meridian chart).

### T2 status

* **R3 done (2026-10-19)**: `PansuC2/T2/Radial.lean` (~660 lines, no sorry): `zonal_poincare`,
  `radial_eq_zonal`, `zonalForm_dil_left`, `radial_stability_aux`, `radial_stability`; sanity
  `radial_stability_fails_without_constraint`, `zonal_poincare_fails_without_mean`,
  `radial_stability_hyps_sin`. The function class is `C¹(ℝ)` (enough: the stability argument of step
  R4 only feeds compactly supported functions and the fixed radial correction `k`).
* **R1 done (2026-10-19)**: `PansuC2/T2/Slice.lean` (~440 lines). The model form is stated exactly in
  the shape R4b must produce: `φ : ℝ → V → ℝ` jointly `C¹` (`V` a complex inner product space,
  `n = dim_ℂ V`), round measure `μ.toSphere` for an arbitrary additive Haar measure `μ` on `V`,
  `Qmodel μ φ = ∫_{−π/2}^{π/2} ∫_S [cos^{2n}u (∂_uφ)² + cos^{2n−2}u (|∇_bφ|² − (2n−2)φ²)] dω du`
  (`jacobiDensity`), `∇_b = CR.horGrad` (gradient of `ζ ↦ φ(u, ζ)` projected onto
  `ξ_ζ = ζ^⊥ ∩ (iζ)^⊥`), `volModel μ φ = ∫∫ cos^{2n}u φ`. `slice_decomposition`,
  `volModel_eq`, `model_stability` (from `CRPoincareIneq`), sanity `Qmodel_one_neg`,
  `model_stability_hyps_sin`. For R4b: a chart pull-back `Ψ ∈ C¹_c(0 < |w| < π)` gives
  `φ(u, ζ) = Ψ((u + π/2)ζ)`, jointly `C¹` on `ℝ × V`; only values for `|ζ| = 1` enter.
* **R2 done (2026-10-19)**: `CR.crPoincare : CRPoincareIneq V μ` (sharp constant `2n−2`) and the
  combined `Slice.pansu_model_stability` (`Q(φ) ≥ 0` on the volume constraint, `φ ∈ C¹(ℝ × V)`).
  ~2.0k lines: `T2/CRSphere` (definitions, statement, sanity `horGrad_mem_xi`, `inner_horGrad`),
  `T2/SphereIBP` (polar product formula; `∫_S df(ω)(Mω) dω = 0` for skew `M`), `T2/CRForms`
  (rotation fields, Lagrange/trace identities, `crE`, bridge `crE_real_eq`, positivity,
  `integral_crE_eq`), `T2/CRPoly` (monomials in `(z, z̄)`, `Poly D`, `Aop (mono) = λ_{p,q} mono −
  |x|²h`), `T2/CRSpectral` (`W D ⊆ L²(S)`, the symmetric operator `opA`, `eigen_lt_mem_W0`,
  `exists_inverse`), `T2/CRPoincare` (duality, Stone–Weierstrass density, main theorem; sanity
  `crPoincare_sharp`: real-linear functions have mean zero and attain equality,
  `crPoincare_fails_without_mean`). Checked first numerically (`scripts/t2num/crpoincare.py`,
  Monte Carlo Rayleigh quotients `= λ_{p,q}` for `n = 2, 3`).
  **Decision (taken before starting R2)**: polynomial route, not the fallback (dimension induction +
  Hopf Fourier series needs iterated sphere coordinates and parametric Fourier series). Two
  simplifications against the plan above, both of which removed most of the risk:
  (a) no bidegree Laplacian identity and no `|x|²ΔP` computation: `Aop = −½Σ L_{ab}² + T²` written
  with ambient rotation fields; its value on a monomial is obtained by induction on the number of
  linear factors with first-order calculus only (`good_step`: Lagrange identity + Euler identity);
  (b) the operator on `W D` is defined on restrictions (well defined because `Aop` is symmetric for
  the `L²(S)` pairing, so no "tangential derivatives only see `S`" lemma is needed), and the gap is
  used only through `exists_inverse` (eigenvectors below `2n−2` are constants, by the filtration
  polynomial `Π_{p+q=k}(X − λ_{p,q})`).
* **R6 done (2026-10-19)**: `PansuC2/T2/Invariance.lean` (~530 lines). General change of variables for
  affine maps `T p = A p + b` with `A(horLift q w) = c · horLift(T q, w)` (`horizontalPerimeter_affH`:
  `P_H(T E) = (|det A|/c) P_H(E)` for arbitrary `E`; the test field `φ ∘ T⁻¹` has divergence
  `c⁻¹ (div φ) ∘ T⁻¹`); left translations (`c = 1`, shear, measure-preserving by `skew_product`) and
  dilations (`c = r`, `det = r^{2n+2}`); `hasC2Boundary_image_iff`, `isVolumePreservingStable_image_iff`
  for diffeomorphisms scaling `P_H` and `|·|` by constants (conjugated variations); the `transDil`
  corollaries. Sanity: `hasC2Boundary_transDil_pansuBall`, `volume_pansuBall_pos_lt_top`.
* **R5 done (2026-10-19)**, ~1.9k lines:
  * `ParamNorm.lean`: abstract one-chart lemmas for a vector density family `g(τ, y)`
    (`Family.hasDerivAt_integral_norm`, `Family.hasDerivAt_integral_pd`, integrability of the
    densities) — the affine-only chart-model proofs, abstracted;
  * `JetFamily.lean`: jets `(F(τ,p), D_pF(τ,p)v)`, `∂_τ jet F = jet ∂_τF` (symmetry of second
    derivatives), second-order chain rule, identification at `τ = 0` with `Id + sW`, `Id + sA`;
  * `NonlinearChart.lean`, `NonlinearGlobal.lean`: cofactor/volume maps on jets, rank and uniform
    sublevel bounds for the deformed charts (`uniform_sublevel` with parameter `τ`), and
    `HPerimeterData.{eventually_hasDerivAt_Pc_family, hasDerivAt_deriv_Pc_family, deriv_Pc_family,
    deriv2_Pc_family, hasDerivAt_Vc_family, hasDerivAt_deriv_Vc_family, deriv_Vc_family,
    deriv2_Vc_family}`;
  * `Variation.lean`: cut-off globalization (`globF`, `eventually_lipschitz_fieldU`: the field is
    `1/2`-Lipschitz for small `|τ|`, so `affHomeo` applies), `perimeterAlong_eventuallyEq`,
    `volume_eventuallyEq`, **`perimeterAlong_differentiable`** (standalone regularity theorem; replaces
    the README's citation of CKL-JS Thm 1.1 (i) for the differentiability conjuncts, see
    `differentiability_conjuncts`), `hasDerivAt_perimeterAlong`, `hasDerivAt_volumeAlong`,
    **`vp_derivs_of_HZeroEq`** (`P'(0) = 0`, `P''(0) = Hess_h(W, W)` along volume-preserving variations
    when `H₀ ≡ h`, for any atlas of `∂Ω` with the normal `unitN ρ` and the first variation formula,
    which holds for `σ.cbasis` by `firstVariation`). Sanity: `VariationSanity.lean`.
  Not yet instantiated on `𝔅`: this needs `HZeroEq c (unitN ρ) (2n)` for an atlas `c` of
  `frontier (pansuBall n)` — known for the model atlas `modelAtlas 1` with `modelNormal 1` (`model_HZeroEq`); what
  is missing is step A0 (recasting `modelAtlas 1 : C2Chart V (modelSet 1)` to `frontier (pansuBall n)`
  via `pansuSphere_eq_surfP`, its `HPerimeterData` (`exists_HPerimeterData`), and
  `modelNormal 1 = unitN ρ` on `𝒮`: both are unit normals in frame coordinates, hence equal up to a
  locally constant sign, fixed by outwardness (`Nm_outward`) or by `V_c(Id) > 0`). R4 needs the same
  atlas, so A0 is scheduled with R4b.
* **A0, R4a, R4b, assembly done (2026-10-20)**, ~3.3k lines (`ModelBall`, `MeridForms`, `MeridArea`,
  `MeridIntegral`, `BallPartition`, `MeridExt`, `HessIndep`, `ModelHessian`, `HessCutoff`,
  `PansuStable`); `StableRigidity.pansu_stable` advertised. Deviations from the plan above:
  * A0: the meridian chart is a new chart over `0 < |w| < π` (`u = |w| − π/2`), added to the two
    caps (`ballAtlas`); the sign of `unitN ρ = Nmod` is fixed on the caps by `graph_sign_const`
    and `ρ < 0` below/above the poles, on the equator by continuity;
  * R4b: no chart-transition argument; instead the chart forms are shown atlas-independent
    through the ordinary functionals (`Var.hessF_indep`), and a partition `ballPart δ` whose cap
    weights live in `{|z| < 2δ}` puts every integrand vanishing near the poles in the meridian
    chart; the `σ_H` density is computed from the `ModelArea` Gram matrix in an adapted
    orthonormal basis (`det_gram_onb`); the volume constraint enters through the first variation
    formula (`δV[U] = ∫ φ_U dσ_H`);
  * R4a: dominated convergence instead of an explicit `O(ε^{2n−3})` rate; the correction is
    done at the level of fields (`Y_t = χ_t W − c_t K₀`, `K₀ = χ_{t₁} D`, `δV[D] = (2n+1)|𝔅|`),
    with locality `Hess(χ_t W, K₀) = Hess(W, K₀)`.
* Done (2026-10-21): `stable_iff_pansu`, via the separation statement `∂Ω = a·δ_r𝒮 ⇒ Ω = a·δ_r𝔅`
  (`PansuC2/T2/Separation.lean`: star-shapedness of `𝔅`, `cl 𝔅` and a ray argument; ~150 lines).

## T6 plan: the Jacobi spectrum of the unit Pansu sphere (written 2026-10-28)

Target statements (definitions in `PansuC2/Spectrum/Surface.lean`, namespace `JacobiSpectrum`;
design and its justification in `docs/statement-review.md` §2):

```lean
theorem countBelow_eq (hn : 2 ≤ n) (s : ℝ) :
    countBelow n s = {q : ℕ × ℕ × ℕ × ℕ | IsIndex n q ∧ eig n q.1 q.2.1 q.2.2.1 < s}.encard
theorem countBelow_zero (hn : 2 ≤ n) : countBelow n 0 = 1                          -- index one
theorem exists_countBelow_pos (hn : 2 ≤ n) : ∃ ε > 0, countBelow n ε = 2 * n + 2     -- nullity 2n+1
```

Later, optional: the kernel (`c tan u + ⟨v, ζ⟩` are weak null solutions and are the normal speeds of
the Heisenberg translations), and the link `B_{2n} = Q` to the second variation of `𝒮` (CKL-JS
Corollary 1.2) on the surface.

Steps (`X = L²(I × S^{2n−1}, cos^{2n}u du dω)`, test functions `T` as in `IsTest`, `L` the classical
Jacobi expression on `T`):

| step | content |
|---|---|
| S0 | **abstract counting lemma** (Hilbert space, no geometry): eigenbasis `e_i` of `X` with `⟪e_i, Aφ⟫ = µ_i⟪e_i, jφ⟫` on `T`, `{µ_i < s}` finite, `e_i` approximable by elements of `T` (Gram matrices of `j` and of `Q`) ⇒ sup of dims of negative-definite subspaces of `T` = `#{µ_i < s}` |
| S1 | **radial basis**: orthogonal polynomials for `(1−x²)^{ϱ−1/2}` on `(−1,1)` solving `(1−x²)v'' − (2ϱ+1)xv' = −k(k+2ϱ)v`, complete (triangular symmetric operator on polynomials + Weierstrass, as in `CRSpectral`) |
| S2 | **angular basis**: `L²(S^{2n−1})` = ⊕ `H_{d,m}`, `−Δ_b = Λ_{d,m}` on `H_{d,m}`, `dim H_{d,m} = M_{d,m}` (from `CRPoly`, `CRSpectral`; Fischer decomposition for the dimensions) |
| S3 | **product basis**: `φ_{d,m,k,ℓ}` complete orthogonal in `X` |
| S4 | **eigen-relations and approximation**: `Q(φ_{d,m,k,ℓ}, ψ) = µ⟨φ_{d,m,k,ℓ}, ψ⟩_X` for test `ψ` (integration by parts, `integral_crE_eq`); `Q[ψ] = ⟨ψ, Lψ⟩_X` on `T`; approximation of `φ_{d,m,k,ℓ}` by test functions (pole cut-offs, Hardy) |
| S5 | assembly: `countBelow_eq`; counting of the index set at `s = 0` and `s = ε` |

## T3 options: (ii) ⇔ (iii) of CKL-RIG Theorem 1.1 (written 2026-10-29; decision deferred)

Source (CKL-RIG Theorem 1.1): (iii) "Σ is volume-preserving stationary and ind(B_h) = 1", where `h` is
the multiplier supplied by stationarity, `B_h` the ambient Hessian of `P_H − hV`, and its index "the
supremum of dimensions of negative-definite spaces of C² ambient fields". Proof in the source
(CKL-RIG §3.1, §5): Lemma 3.1 (stationary ⇔ `H_Σ = h` with `h = (2n+1)P_H(Σ)/((2n+2)|Ω|)`; stable ⇔
in addition `B_h(X, X) ≥ 0` on C² fields with `δV[X] = 0`), Proposition 3.2 (`B_h(D, X) = −h δV[X]`,
`D` the dilation field), and the decomposition (3.2)–(3.3) `ind(B_h) = ind_vol(B_h) + 1`.

Candidate surface (namespace `StableRigidity`, about 25 lines):

```lean
def IsVolumePreservingStationary (Ω : Set (Heis n)) : Prop :=
  ∀ Ψ, IsVolumePreservingVariation Ω Ψ →
    (∀ᶠ τ in 𝓝 0, DifferentiableAt ℝ (perimeterAlong Ω Ψ) τ) ∧ deriv (perimeterAlong Ω Ψ) 0 = 0
/-- `s ↦ P_H((Id + sX)Ω) − h |(Id + sX)Ω|`. -/
noncomputable def affineEnergy (Ω : Set (Heis n)) (h : ℝ) (X : Heis n → Heis n) (s : ℝ) : ℝ := …
/-- `ind(B_h)`: sup of `dim F`, `F` finite-dimensional spaces of `C²` fields with
`(d²/ds²)|₀ affineEnergy Ω h X < 0` for `X ∈ F ∖ 0` (the counting trick of `countBelow`). -/
noncomputable def ambientIndex (Ω : Set (Heis n)) (h : ℝ) : ℕ∞ := …
theorem stable_iff_stationary_index_one (hn : 2 ≤ n) … :
    IsVolumePreservingStable Ω ↔ IsVolumePreservingStationary Ω ∧ ambientIndex Ω h_Ω = 1
```

Options to decide:

1. **The multiplier.** (A) explicit `h_Ω = (2n+1)P_H(Ω)/((2n+2)|Ω|)` (Lemma 3.1; recommended:
   for a stationary boundary it is the only multiplier); (B) `∃ h, (∀ X, δP[X] = h δV[X]) ∧ …`
   (closer to the wording, needs a first-variation definition on the surface); (C) `∃ h,
   ambientIndex Ω h = 1` — not faithful: for another `h'` the form `B_{h'}` differs by a multiple of
   the volume Hessian and could have index one by accident, so (iii) would be weakened.
2. **The field class of the index.** (A) `C²` fields, as in the source (recommended); needs second
   differentiability of the affine family `Id + sX` for `C²` fields (the development's `Var` covers
   jointly `C^∞` families; CKL-JS Theorem 1.1 (iii) covers affine `C^{1,1}` families). (B) `C^∞`
   fields: a documented deviation; the indices agree by density and the `C¹` continuity of `B_h`
   (CKL-JS Theorem 1.1, sketched), not proved.
3. **Quadratic or bilinear `B_h`.** A negative-definite space only needs the quadratic form
   `d²/ds²|₀ affineEnergy`, which is what the surface states (`B_h(X, X) = ∂_r∂_s F_h((Id + (r+s)X)Σ)`).
   The proof needs the bilinear form (polarization, Proposition 3.2), from the chart model's `hessF`.
4. **Placement.** On the surface now, or in a later version of the submission.

Fidelity notes: junk values of `deriv` can only exclude fields from the index (deflate it), never
add them; fields tangent to `Σ` or vanishing on `Σ` have `B_h(X, X) = 0` and are excluded, as in the
source.

Proof outline (sketched): (ii) ⇒ (iii): stationarity is part of stability; `ind ≥ 1` from
`B_h(D, D) = −h δV[D] < 0` (Proposition 3.2); `ind ≤ 1` since a `B_h`-negative `F` with `dim F ≥ 2`
meets `ker δV` (linear algebra), where `B_h ≥ 0` by Lemma 3.1 (smooth volume-preserving
realization, `vpStable_of_stable`, plus the extension to `C²` fields by `C¹` continuity).
(iii) ⇒ (ii): stationarity gives `H₀ ≡ h` (first variation formula); a `B_h`-negative `X ∈ ker δV`
together with `D` would span a negative plane (`B_h(D, X) = 0`), so `B_h ≥ 0` on `ker δV`; then
`Var.vp_derivs_of_HZeroEq`. New Lean work: second differentiability for `C²` affine families and the
identification `d²/ds²|₀ affineEnergy = hessF(X, X)`; Proposition 3.2 for a general stationary
boundary; "stationary ⇒ `H₀ ≡ h`" from the surface notion. Estimate (believed): 2–4k lines.
`Challenge.lean` would exceed 300 lines unless the docstrings are tightened.

## T7 plan: the kernel (written 2026-10-29; chosen: weak formulation with exactness)

Source: CKL-JS Theorem 1.3, last sentence, and its proof in §6: `ker L = {c tan u + ⟨v, ζ⟩_{ℝ^{2n}} :
c ∈ ℝ, v ∈ ℝ^{2n}}`, `dim = 2n + 1`, and `⟨K_a + cT, N⟩/|N_b| = Re⟨ζ, a⟩ + c tan u` for the left-translation
generators `K_a` and `T`.

Rotations: the rotations `(z, t) ↦ (Uz, t)`, `U ∈ U(n)`, are automorphisms and isometries of `ℍⁿ`
preserving `𝒮`, so their generators are tangent to `𝒮` and have normal speed `0`; a rotation about
another vertical axis is a rotation composed with a left translation, with the speed of a translation.
The symmetry group of `ℍⁿ` modulo the stabilizer `U(n)` of `𝒮` has dimension `2n + 1`, the nullity.

Candidate surface (namespace `JacobiSpectrum`, about 20 lines):

```lean
/-- `‖φ‖²_{𝓔_n}` of CKL-JS (4.1). -/
noncomputable def energyNormSq (n : ℕ) (φ : ℝ × V n → ℝ) : ℝ :=
  ∫ p, cos p.1 ^ (2 * n) * du φ (p.1, p.2) ^ 2 +
    cos p.1 ^ (2 * n - 2) * (gradbNorm φ (p.1, p.2) ^ 2 + φ (p.1, p.2) ^ 2) ∂μ n
/-- `Q(φ, ψ)` of CKL-JS (3.6), polarized. -/
noncomputable def jacobiPair (n : ℕ) (φ ψ : ℝ × V n → ℝ) : ℝ := …
/-- `φ ∈ ker L`: the `X`-limit of test functions `ψ_j`, Cauchy in the energy norm, with
`Q(ψ_j, χ) → 0` for every test function `χ` (`E_n` is the energy closure of `C_c^∞`, CKL-JS Prop. 4.3;
`Lφ = 0` weakly). -/
def IsJacobiField (n : ℕ) (φ : ℝ × V n → ℝ) : Prop := …
/-- The normal speed of the translation field `K_v + cT` in the coordinates `(u, ζ)`. -/
noncomputable def transSpeed (n : ℕ) (c : ℝ) (v : V n) (p : ℝ × V n) : ℝ := c * tan p.1 + (⟪v, p.2⟫_ℂ).re
theorem isJacobiField_iff (hn : 2 ≤ n) (φ : ℝ × V n → ℝ) :
    IsJacobiField n φ ↔ ∃ c v, (fun p : ℝ × Sph n => φ (p.1, p.2)) =ᵐ[μ n] fun p => transSpeed n c v (p.1, p.2)
```

The formula of `transSpeed` is the source's computation; the geometric identification with
`⟨K_a + cT, N⟩/|N_b| ∘ Ψ` would need the parametrization, the normal and `K_a` on the surface
(option b2, deferred; possibly as an unadvertised lemma in the development).

Proof plan (sketched; `e_i` = `prodBasis`, `χ_m` = `phiM`):

| step | content | exists |
|---|---|---|
| K1 | `|Q(φ, ψ)| ≤ C_n ‖φ‖_E ‖ψ‖_E` on test functions; `Q(ψ, χ) = ⟨ψ, Lχ⟩_X` | the second: `jacobiForm_eq_inner` (diagonal) |
| K2 | energy-norm approximation `χ_m → e_i`: the error `(1 − χ_δ) e_i` is `O(δ^{2n+2ℓ−1})` with `ℓ = ϱ − n ≥ −1` (CKL-JS (5.5)), → 0 for `n ≥ 2`; only first derivatives of the cut-off enter | X-convergence `tendsto_jT_phiM`, bounds `radFun_bounds`, `abs_d1_le`; the energy estimate is new |
| K3 | for `φ` as in `IsJacobiField`: `Q(φ, e_i) := lim Q(ψ_j, e_i) = µ_i ⟨φ, e_i⟩_X` (double limit with K1, K2 and `inner_prodBasis_AT`) and `Q(φ, e_i) = lim_m Q(φ, χ_m) = 0` | new |
| K4 | ⇒: `⟨φ, e_i⟩ = 0` unless `µ_i = 0`, so `φ ∈ span{e_{0,0,1}, e_{1,1,0,ℓ}}` (completeness of `prodBasis`, `eig_classify`) | mostly |
| K5 | identification: `e_{0,0,1} ∝ tan u` (`ϱ_{0,0} = n − 1`, `C_1^{(ϱ)}(x) ∝ x`) and `span_ℓ angY (1,1,ℓ) = {ζ ↦ Re⟨ζ, v⟩}` | to check: how `angY` is built at level `(1,1)` |
| K6 | ⇐: `transSpeed` is in the span of these `e_i`; `χ_m` give the approximating sequence (K2) and `Q(χ_m, χ) = ⟨χ_m, Lχ⟩ → µ_i ⟨e_i, χ⟩ = 0` | mostly |

Risks: a weak solution alone is not enough (the singular second radial solution of the `k = 1` constant
sector is also weak), hence the energy-closure condition in `IsJacobiField`; a counting-only
formulation (for example `N` restricted to the `X`-complement of the speeds) does not characterize the
kernel. In the `X`-norm the classical `Lχ_m` need not converge for `n = 2` and `ϱ = 1` (error of order
`δ^{2ϱ−3}`), which is why K3 goes through the energy norm. Estimate (believed): 0.8–1.5k lines;
`Challenge.lean` grows by about 20 lines.

**Status (2026-10-29):** proved, not yet on the statement surface: `PansuC2.Spectrum.isJacobiField_iff`
(`PansuC2/Spectrum/Kernel.lean`; definitions in `KernelSurface.lean`; helpers `KernelAbstract`,
`KernelEnergy`, `KernelBasis`; 1.3k lines; axioms `propext`, `Classical.choice`, `Quot.sound`).
Deviation from the table: K2 was not needed. Weighted Parseval (`w_i = µ_i + 2n ≥ 1`) and the Gram
convergence of the existing approximants give convergence in the form norm, which controls the
energy norm up to the term `∫ cos^{2n−2}u φ²`, handled by dominated convergence.

## Status

- **T6 done (2026-10-28)**: `JacobiSpectrum.countBelow_eq`, `countBelow_zero`,
  `exists_countBelow_pos` advertised and proved (`PansuC2/Spectrum/`, ~5.2k lines; comparator passes).
  S4b used a cut-off of the eigenfunction (equal to 1 on the support of the test function) instead
  of integrating by parts against the singular radial factor; S4c used dominated convergence with a
  constant dominant instead of explicit rates.

- Repository created from the Palomar template; package renamed `PansuC2`.
- T0 design written (above); option A (De Giorgi perimeter) chosen.
- Chart model (`C2_rigidity_general` and its 94 supporting modules, 35.8k lines): done.
- **T1 done (2026-10-19)**: `StableRigidity.stable_rigidity` advertised and proved
  (`PansuC2/T1/`, ~4.2k lines; Comparator passes). The six steps of the T1 plan:
  1. diffeomorphisms `Id + sU`, `δ_λ ∘ (Id + sU)` (`Diffeo.lean`), transport of domains, atlases and
     chart functionals (`Transport.lean`);
  2. defining function, graph charts, atlas with `HPerimeterData`, unit normal (`DefiningFunction`,
     `GraphChart`, `LocalChart`, `Atlas`);
  3. local and global Gauss–Green (`LocalGG*`, `GaussGreen*`), `|Ω| = V_c(Id)` (`Volume`);
  4. `P_H(Ω) = P_c(Id)` (`Perimeter`), `P_c(Ψ) = P_H(ΨΩ)` (`Transport`);
  5. surface stability ⇒ `σ.VPStable` (`ParamSmooth`, `AffVolume`, `Stability`), assembly (`Main`);
  6. cleanup (deprecation warnings, docstring references): **done (2026-10-19)**.
- After the statement review (2026-10-19): `stable_rigidity_radius` advertised (radius
  `2n(2n+2)|Ω|/((2n+1)P_H(Ω))` = `2n/h`, `h` of CKL-RIG Lemma 3.1; checked against `P_H(𝔅)/|𝔅|`,
  README); the addendum's `H_Σ = h` is declared as not formalized; `IsVolumePreservingStationary`
  marked as reserved for T3; the promised sanity lemma `HasC2Boundary (pansuBall n)` is proved
  (`PansuC2.hasC2Boundary_pansuBall`). The other promised sanity lemma (a local-graph description
  implies `HasC2Boundary`) is not proved; only the converse direction, `exists_localGraph`, is.
- Decision for T2 (taken now, in `Challenge.lean`): the stability/stationarity definitions include
  differentiability conjuncts, so that T2 (Pansu sphere ⇒ stable) must prove the derivatives exist
  (CKL-JS Thm 1.1 / Prop. 2.6) instead of profiting from `deriv`'s junk value `0`.

## Next

- Fidelity fixes (2026-10-21): `pansu_stable` now also states that `a · δ_r 𝔅` is open, bounded,
  nonempty with `C²` boundary; the header and docstring say explicitly that it is the bounded side
  and that `stable_rigidity` + `pansu_stable` are not a surface iff (separation `∂Ω = a·δ_r𝒮 ⇒
  Ω = a·δ_r𝔅` not formalized); `isVolumePreservingStable_iff` advertised (differentiability
  conjuncts automatic); `IsVolumePreservingStationary` removed from the surface, **to return with
  T3** (stationarity with index one).
- T2 done (`StableRigidity.pansu_stable`). Separation `∂Ω = a·δ_r𝒮 ⇒ Ω = a·δ_r𝔅` and the surface
  equivalence `stable_iff_pansu` (Thm 1.1 (i) ⇔ (ii)) done and advertised (2026-10-21).
- T3: stationary with index one ⇔ stable.
