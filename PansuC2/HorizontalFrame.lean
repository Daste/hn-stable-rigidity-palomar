/-
Horizontal calculus at a point of a chart ("Horizontal calculus on Σ", "Horizontal shape
operator"; , CKL-RIG (2.7) and the centre energy density `𝔢`), for a hypersurface given by an atlas of
`C2Chart`s with a unit normal (`IsUnitNormal`, `ZeroEnergy.lean`).

At `p = φ(y)`:
* the horizontal tangent space `𝒟 ∩ T_pΣ` is identified with `horSpace (N p) = (ℝ N_H)^⊥ ⊆ V`
  (horizontal parts of horizontal tangent vectors; `X ↦ hor p X = (X, −⟨Jz, X⟩)` gives the coordinate
  vector, `Θ = 0`);
* `lift y X ∈ E` is the chart vector with `dφ_y(lift y X) = hor p X`; derivatives along `X` of functions on
  `Σ` are `d(f∘φ)_y (lift y X)`;
* frame sums `Σ_a f(E_a)` use the orthonormal basis `hframe (N p)` of `horSpace (N p)`
  (`stdOrthonormalBasis`); the densities `𝔢`, `|E_u|²`, `|∇^H_Σ u|²`, `H₀` are such sums.
-/
module

public import PansuC2.ZeroEnergy

@[expose] public section

open Complex Filter Topology Set

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

/-! ### Pointwise linear algebra -/

omit [NormedSpace ℝ E] in
lemma rip_eq_real_inner (a b : V) : rip a b = inner ℝ a b := by
  rw [real_inner_eq_re_inner ℂ]; rfl

/-- The coordinate vector of the horizontal vector at `p` with horizontal part `X`:
`hor p X = (X, −⟨Jz, X⟩)` (so `Θ_p(hor p X) = 0`). -/
def hor (p : V × ℝ) (X : V) : V × ℝ := (X, -rip (I • p.1) X)

omit [NormedSpace ℝ E] in
@[simp] lemma hor_fst (p : V × ℝ) (X : V) : (hor p X).1 = X := rfl

omit [NormedSpace ℝ E] in
lemma Θc_hor (p : V × ℝ) (X : V) : Θc p (hor p X) = 0 := by simp [Θc, hor]

omit [NormedSpace ℝ E] in
lemma hor_add (p : V × ℝ) (X Y : V) : hor p (X + Y) = hor p X + hor p Y := by
  ext <;> simp [hor, rip_add_right]; ring

omit [NormedSpace ℝ E] in
lemma hor_smul (p : V × ℝ) (c : ℝ) (X : V) : hor p (c • X) = c • hor p X := by
  ext <;> simp [hor, rip_rsmul_right]

omit [NormedSpace ℝ E] in
lemma g1pair_eq (p N v : V × ℝ) :
    g1pair (Heis.ofProd p) N v = rip N.1 v.1 + N.2 * Θc p v := rfl

omit [NormedSpace ℝ E] in
lemma g1pair_hor (p N : V × ℝ) (X : V) : g1pair (Heis.ofProd p) N (hor p X) = rip N.1 X := by
  rw [g1pair_eq, Θc_hor]; simp

/-- The `g₁`-pairing with `N` at `p`, as a linear functional. -/
def g1Lin (p N : V × ℝ) : (V × ℝ) →ₗ[ℝ] ℝ where
  toFun v := g1pair (Heis.ofProd p) N v
  map_add' v w := by
    simp only [g1pair_eq, Θc, Prod.fst_add, Prod.snd_add, rip_add_right]; ring
  map_smul' c v := by
    simp only [g1pair_eq, Θc, Prod.smul_fst, Prod.smul_snd, rip_rsmul_right, smul_eq_mul,
      RingHom.id_apply]; ring

omit [NormedSpace ℝ E] in
lemma g1Lin_apply (p N v : V × ℝ) : g1Lin p N v = g1pair (Heis.ofProd p) N v := rfl

/-- The horizontal tangent space at a point with unit normal `N`: `(ℝ N_H)^⊥ ⊆ V` (the horizontal
parts of the horizontal tangent vectors; it is `ν_H^⊥` at noncharacteristic points). -/
def horSpace (N : V × ℝ) : Submodule ℝ V := (ℝ ∙ N.1)ᗮ

omit [NormedSpace ℝ E] in
lemma mem_horSpace {N : V × ℝ} {X : V} : X ∈ horSpace N ↔ rip N.1 X = 0 := by
  rw [horSpace, Submodule.mem_orthogonal_singleton_iff_inner_right, rip_eq_real_inner]

/-! ### Orthonormal frames: two inequalities -/

section Frames

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ι : Type*} [Fintype ι]

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma onb_sum_inner_sq (b : OrthonormalBasis ι ℝ W) (x : W) :
    ∑ i, inner ℝ (b i) x ^ 2 = ‖x‖ ^ 2 := by
  have h := b.sum_inner_mul_inner x x
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq, real_inner_comm x (b i)]

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A linear map is controlled by its Hilbert–Schmidt sum: `‖Tx‖² ≤ ‖x‖² Σ_i ‖T b_i‖²`. -/
lemma onb_norm_sq_le_sum {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis ι ℝ W) (T : W →ₗ[ℝ] F) (x : W) :
    ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 * ∑ i, ‖T (b i)‖ ^ 2 := by
  have hx : T x = ∑ i, inner ℝ (b i) x • T (b i) := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]; simp [map_smul]
  have h1 : ‖T x‖ ≤ ∑ i, |inner ℝ (b i) x| * ‖T (b i)‖ := by
    rw [hx]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |inner ℝ (b i) x|)
    (fun i => ‖T (b i)‖)
  simp only [sq_abs, onb_sum_inner_sq b x] at h2
  calc ‖T x‖ ^ 2 ≤ (∑ i, |inner ℝ (b i) x| * ‖T (b i)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Expansion of a linear functional in an orthonormal basis. -/
lemma onb_sum_apply_mul_inner (b : OrthonormalBasis ι ℝ W) (a : W →ₗ[ℝ] ℝ) (x : W) :
    ∑ i, a (b i) * inner ℝ (b i) x = a x := by
  conv_rhs => rw [← b.sum_repr' x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

end Frames

/-- The orthonormal frame of `𝒟 ∩ T_pΣ` used in frame sums. -/
def hframe [FiniteDimensional ℂ V] (N : V × ℝ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (horSpace N))) ℝ (horSpace N) :=
  stdOrthonormalBasis ℝ (horSpace N)

/-- `Σ_a f(E_a)` over the orthonormal frame `hframe N` of `𝒟 ∩ T_pΣ`. -/
def frameSum [FiniteDimensional ℂ V] (N : V × ℝ) (f : V → ℝ) : ℝ :=
  ∑ k, f (hframe N k : V)

/-! ### Lifting horizontal vectors to a chart -/

/-- The data of `IsUnitNormal` for one chart. -/
structure ChartNormal {S : Set (V × ℝ)} (ch : C2Chart E S) (N : V × ℝ → V × ℝ) : Prop where
  unit : ∀ p ∈ S, ‖(N p).1‖ ^ 2 + (N p).2 ^ 2 = 1
  normal : ∀ y ∈ ch.U, ∀ v,
    g1pair (Heis.ofProd (ch.φ y)) (N (ch.φ y)) (fderiv ℝ ch.φ y v) = 0
  contDiff : ContDiffOn ℝ 1 (N ∘ ch.φ) ch.U

lemma IsUnitNormal.chart {S : Set (V × ℝ)} {ι : Type*} {c : ι → C2Chart E S}
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (i : ι) : ChartNormal (c i) N :=
  ⟨hN.unit, hN.normal i, hN.contDiff i⟩

variable {S : Set (V × ℝ)} {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- The tangent space of the chart at `y` is the `g₁`-orthogonal complement of `N`:
`range dφ_y = ker g₁(N, ·)` (both have dimension `2n`). -/
theorem range_fderiv_eq_ker [FiniteDimensional ℂ V] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N) {y : E}
    (hy : y ∈ ch.U) :
    LinearMap.range (fderiv ℝ ch.φ y : E →ₗ[ℝ] V × ℝ) =
      LinearMap.ker (g1Lin (ch.φ y) (N (ch.φ y))) := by
  set p := ch.φ y
  set M := N p
  set L := g1Lin p M
  have hle : LinearMap.range (fderiv ℝ ch.φ y : E →ₗ[ℝ] V × ℝ) ≤ LinearMap.ker L := by
    rintro _ ⟨v, rfl⟩; exact hN.normal y hy v
  have h1 : Module.finrank ℝ (LinearMap.range (fderiv ℝ ch.φ y : E →ₗ[ℝ] V × ℝ)) =
      Module.finrank ℝ E := LinearMap.finrank_range_of_inj (ch.immersion y hy)
  -- `L` is onto `ℝ`
  have hM := hN.unit p (ch.mapsTo hy)
  set w0 : V × ℝ := (M.1, M.2 - rip (I • p.1) M.1)
  have hw0 : L w0 = 1 := by
    rw [g1Lin_apply, g1pair_eq]
    simp only [Θc, w0, sub_add_cancel, rip_self]
    rw [← hM]; ring
  have hrange : LinearMap.range L = ⊤ := by
    refine eq_top_iff.mpr fun r _ => ⟨r • w0, ?_⟩
    rw [map_smul, hw0, smul_eq_mul, mul_one]
  have h2 := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_prod, Module.finrank_self,
    finrank_real_of_complex] at h2
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [h1, hE]; omega

/-- The chart vector of the horizontal vector `hor p X`. -/
def lift (ch : C2Chart E S) (y : E) (X : V) : E :=
  Function.invFun (fderiv ℝ ch.φ y) (hor (ch.φ y) X)

section Lift

variable {y : E}

lemma fderiv_lift [FiniteDimensional ℂ V] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N) (hy : y ∈ ch.U)
    {X : V} (hX : X ∈ horSpace (N (ch.φ y))) :
    fderiv ℝ ch.φ y (lift ch y X) = hor (ch.φ y) X := by
  apply Function.invFun_eq
  have hmem : hor (ch.φ y) X ∈ LinearMap.ker (g1Lin (ch.φ y) (N (ch.φ y))) := by
    rw [LinearMap.mem_ker, g1Lin_apply, g1pair_hor]; exact mem_horSpace.mp hX
  rw [← range_fderiv_eq_ker hE hN hy] at hmem
  exact hmem

lemma lift_eq_of_fderiv (hy : y ∈ ch.U) {X : V} {v : E}
    (h : fderiv ℝ ch.φ y v = hor (ch.φ y) X) : lift ch y X = v := by
  rw [lift, ← h]; exact Function.leftInverse_invFun (ch.immersion y hy) v

lemma fderiv_mem_horSpace (hN : ChartNormal ch N) (hy : y ∈ ch.U) {v : E}
    (hv : Θc (ch.φ y) (fderiv ℝ ch.φ y v) = 0) :
    (fderiv ℝ ch.φ y v).1 ∈ horSpace (N (ch.φ y)) := by
  have h := hN.normal y hy v
  rw [g1pair_eq, hv, mul_zero, add_zero] at h
  exact mem_horSpace.mpr h

lemma hor_fderiv {v : E} (hv : Θc (ch.φ y) (fderiv ℝ ch.φ y v) = 0) :
    hor (ch.φ y) (fderiv ℝ ch.φ y v).1 = fderiv ℝ ch.φ y v := by
  ext
  · rfl
  · simp only [hor]; simp only [Θc] at hv; linarith

lemma lift_fderiv (hy : y ∈ ch.U) {v : E} (hv : Θc (ch.φ y) (fderiv ℝ ch.φ y v) = 0) :
    lift ch y (fderiv ℝ ch.φ y v).1 = v :=
  lift_eq_of_fderiv hy (hor_fderiv hv).symm

/-- The lift is linear on the horizontal space. -/
def liftLin [FiniteDimensional ℂ V] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N) (hy : y ∈ ch.U) :
    horSpace (N (ch.φ y)) →ₗ[ℝ] E where
  toFun X := lift ch y X
  map_add' X Y := by
    apply lift_eq_of_fderiv hy
    rw [Submodule.coe_add, hor_add, map_add, fderiv_lift hE hN hy X.2, fderiv_lift hE hN hy Y.2]
  map_smul' c X := by
    apply lift_eq_of_fderiv hy
    rw [Submodule.coe_smul, hor_smul, map_smul, fderiv_lift hE hN hy X.2, RingHom.id_apply]

lemma liftLin_apply [FiniteDimensional ℂ V] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N) (hy : y ∈ ch.U)
    (X : horSpace (N (ch.φ y))) : liftLin hE hN hy X = lift ch y X := rfl

end Lift

/-! ### Densities in a chart -/

section Densities

variable [FiniteDimensional ℂ V] (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (y : E)

/-- `X ↦ X z₀` (derivative of the `z`-part of the centre along chart vectors). -/
def zDer : E →L[ℝ] V := fderiv ℝ (fun y => (cenC ch N y).z) y

/-- `X ↦ X u` (derivative of the tilt along chart vectors). -/
def uDer : E →L[ℝ] ℝ := fderiv ℝ (tiltC ch N) y

/-- The horizontal normal `ν_H` along the chart. -/
def nuC (y : E) : V := nuOf (N (ch.φ y))

/-- The centre energy density (before the square identity for the centre energy) at `φ(y)`:
`𝔢 = |D^H_Σ z₀|² + |E_u|² = Σ_a |E_a z₀|² + Σ_a ⟨E_u, E_a⟩²`, with `⟨E_u, X⟩ = Xu + ⟨Z, X⟩`,
`Z = Jν_H`, over the orthonormal frame `hframe` of `𝒟 ∩ TΣ`. -/
def centreEnergyC : ℝ :=
  frameSum (N (ch.φ y)) fun X =>
    ‖zDer ch N y (lift ch y X)‖ ^ 2 + (uDer ch N y (lift ch y X) + rip (I • nuC ch N y) X) ^ 2

/-- `|E_u|² = Σ_a ⟨E_u, E_a⟩²` (CKL-RIG (2.7), `E_u = ∇^H_Σ u + Z`). -/
def EuSqC : ℝ :=
  frameSum (N (ch.φ y)) fun X => (uDer ch N y (lift ch y X) + rip (I • nuC ch N y) X) ^ 2

/-- `|∇^H_Σ u|² = Σ_a (E_a u)²`. -/
def gradUSqC : ℝ := frameSum (N (ch.φ y)) fun X => uDer ch N y (lift ch y X) ^ 2

/-- `Zu`, `Z = Jν_H`. -/
def ZuC : ℝ := uDer ch N y (lift ch y (I • nuC ch N y))

/-- The horizontal mean curvature `H₀ = tr 𝔖 = Σ_a ⟨∇_{E_a} ν_H, E_a⟩` (horizontal shape
operator: `𝔖` is the symmetric part of `X ↦ ∇_X ν_H = dν_H(X)`, so it has the same trace). -/
def H0C : ℝ :=
  frameSum (N (ch.φ y)) fun X => rip (fderiv ℝ (nuC ch N) y (lift ch y X)) X

/-- The tilt-test function `F = 1 + u tan u` (F(α) = 1 + α arctan α, CKL-RIG Lemma 3.4). -/
def FC : ℝ := 1 + tiltC ch N y * Real.tan (tiltC ch N y)

end Densities

section DensityLemmas

lemma nuC_mem (y : E) : I • nuC ch N y ∈ horSpace (N (ch.φ y)) := by
  rw [mem_horSpace, nuC, nuOf, smul_comm, rip_real_smul_right, rip_comm, rip_I_self, mul_zero]

lemma norm_I_nuC {y : E} (hreg : (N (ch.φ y)).1 ≠ 0) : ‖I • nuC ch N y‖ = 1 := by
  rw [norm_smul, norm_I, one_mul, nuC, nuOf, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hreg)]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] {y : E}

/-- The linear functional `X ↦ ⟨E_u, X⟩ = Xu + ⟨Z, X⟩` on `𝒟 ∩ TΣ`. -/
def EuLin (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N) (hy : y ∈ ch.U) : horSpace (N (ch.φ y)) →ₗ[ℝ] ℝ :=
  (uDer ch N y : E →ₗ[ℝ] ℝ) ∘ₗ liftLin hE hN hy +
    ((innerSL ℝ (I • nuC ch N y) : V →L[ℝ] ℝ) : V →ₗ[ℝ] ℝ) ∘ₗ (horSpace (N (ch.φ y))).subtype

lemma EuLin_apply (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N) (hy : y ∈ ch.U) (X : horSpace (N (ch.φ y))) :
    EuLin hE hN hy X = uDer ch N y (lift ch y X) + rip (I • nuC ch N y) X := by
  simp [EuLin, liftLin_apply, rip_eq_real_inner]

/-- The linear map `X ↦ X z₀` on `𝒟 ∩ TΣ`. -/
def zLin (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N) (hy : y ∈ ch.U) : horSpace (N (ch.φ y)) →ₗ[ℝ] V :=
  (zDer ch N y : E →ₗ[ℝ] V) ∘ₗ liftLin hE hN hy

omit [FiniteDimensional ℝ E] in
lemma centreEnergyC_nonneg : 0 ≤ centreEnergyC ch N y := by
  unfold centreEnergyC frameSum
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- Lower bound for `𝔢` by a single horizontal tangent vector `X = dφ_y v`:
`|X z₀|² + ⟨E_u, X⟩² ≤ |X|² 𝔢` (Hilbert–Schmidt dominates the norm on a unit vector). -/
theorem centreEnergyC_lower (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N) (hy : y ∈ ch.U) {v : E}
    (hv : Θc (ch.φ y) (fderiv ℝ ch.φ y v) = 0) :
    ‖zDer ch N y v‖ ^ 2 + (uDer ch N y v + rip (I • nuC ch N y) (fderiv ℝ ch.φ y v).1) ^ 2 ≤
      ‖(fderiv ℝ ch.φ y v).1‖ ^ 2 * centreEnergyC ch N y := by
  set X : horSpace (N (ch.φ y)) := ⟨(fderiv ℝ ch.φ y v).1, fderiv_mem_horSpace hN hy hv⟩
  have hlift : lift ch y (X : V) = v := lift_fderiv hy hv
  have h1 := onb_norm_sq_le_sum (hframe (N (ch.φ y))) (zLin hE hN hy) X
  have h2 := onb_norm_sq_le_sum (hframe (N (ch.φ y))) (EuLin hE hN hy) X
  simp only [Real.norm_eq_abs, sq_abs, EuLin_apply] at h2
  simp only [zLin, LinearMap.comp_apply, liftLin_apply, ContinuousLinearMap.coe_coe] at h1
  rw [hlift] at h1 h2
  have hX : ‖X‖ = ‖(fderiv ℝ ch.φ y v).1‖ := rfl
  rw [hX] at h1 h2
  have e : centreEnergyC ch N y = ∑ k, ‖zDer ch N y (lift ch y (hframe (N (ch.φ y)) k))‖ ^ 2 +
      ∑ k, (uDer ch N y (lift ch y (hframe (N (ch.φ y)) k)) +
        rip (I • nuC ch N y) (hframe (N (ch.φ y)) k)) ^ 2 := by
    rw [centreEnergyC, frameSum, ← Finset.sum_add_distrib]
  rw [e, mul_add]
  exact add_le_add h1 h2

/-- `|∇^H_Σ u|² = |E_u|² − 2Zu − 1` (used in CKL-RIG Theorem 4.1, Step 2). -/
theorem gradUSqC_eq (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N) (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    gradUSqC ch N y = EuSqC ch N y - 2 * ZuC ch N y - 1 := by
  set Z : horSpace (N (ch.φ y)) := ⟨I • nuC ch N y, nuC_mem y⟩
  set a : horSpace (N (ch.φ y)) →ₗ[ℝ] ℝ := (uDer ch N y : E →ₗ[ℝ] ℝ) ∘ₗ liftLin hE hN hy
  have ha : ∀ x, a x = uDer ch N y (lift ch y x) := fun x => rfl
  have hc : ∀ k, rip (I • nuC ch N y) (hframe (N (ch.φ y)) k : V) =
      inner ℝ (hframe (N (ch.φ y)) k) Z := by
    intro k; rw [rip_eq_real_inner, real_inner_comm]; rfl
  have h1 : ∑ k, inner ℝ (hframe (N (ch.φ y)) k) Z ^ 2 = 1 := by
    rw [onb_sum_inner_sq (hframe (N (ch.φ y))) Z]
    have : ‖Z‖ = 1 := norm_I_nuC hreg
    rw [this, one_pow]
  have h2 : ∑ k, a (hframe (N (ch.φ y)) k) * inner ℝ (hframe (N (ch.φ y)) k) Z = ZuC ch N y :=
    onb_sum_apply_mul_inner (hframe (N (ch.φ y))) a Z
  have e : EuSqC ch N y = gradUSqC ch N y +
      2 * ∑ k, a (hframe (N (ch.φ y)) k) * inner ℝ (hframe (N (ch.φ y)) k) Z +
      ∑ k, inner ℝ (hframe (N (ch.φ y)) k) Z ^ 2 := by
    simp only [EuSqC, gradUSqC, frameSum, ← ha, hc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e, h1, h2]; ring

/-- `⟨E_u, Z⟩² ≤ |E_u|²`, with `⟨E_u, Z⟩ = Zu + 1` (Cauchy–Schwarz step of CKL-RIG Theorem 4.1). -/
theorem ZuC_add_one_sq_le (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N) (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    (ZuC ch N y + 1) ^ 2 ≤ EuSqC ch N y := by
  set Z : horSpace (N (ch.φ y)) := ⟨I • nuC ch N y, nuC_mem y⟩
  have h := onb_norm_sq_le_sum (hframe (N (ch.φ y))) (EuLin hE hN hy) Z
  simp only [Real.norm_eq_abs, sq_abs, EuLin_apply] at h
  have hZ : ‖Z‖ = 1 := norm_I_nuC hreg
  rw [hZ, one_pow, one_mul] at h
  have hZZ : rip (I • nuC ch N y) (I • nuC ch N y) = 1 := by
    rw [rip_self]; have : ‖I • nuC ch N y‖ = 1 := norm_I_nuC hreg; rw [this]; norm_num
  have e : ZuC ch N y + 1 = uDer ch N y (lift ch y (Z : V)) + rip (I • nuC ch N y) (Z : V) := by
    rw [hZZ]; rfl
  rw [e]
  exact h

/-- Sanity check of `centreEnergyC`: `𝔢 = 0` at `φ(y)` iff `X z₀ = 0` and `⟨E_u, X⟩ = 0` for every
horizontal tangent vector `X = dφ_y v` (the pointwise form of `ZeroCentreEnergy`). -/
theorem centreEnergyC_eq_zero_iff (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N) (hy : y ∈ ch.U) :
    centreEnergyC ch N y = 0 ↔ ∀ v, Θc (ch.φ y) (fderiv ℝ ch.φ y v) = 0 →
      zDer ch N y v = 0 ∧ uDer ch N y v + rip (I • nuC ch N y) (fderiv ℝ ch.φ y v).1 = 0 := by
  constructor
  · intro h0 v hv
    have h := centreEnergyC_lower hE hN hy hv
    rw [h0, mul_zero] at h
    have hb := sq_nonneg (uDer ch N y v + rip (I • nuC ch N y) (fderiv ℝ ch.φ y v).1)
    have h1 : ‖zDer ch N y v‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have h2 : (uDer ch N y v + rip (I • nuC ch N y) (fderiv ℝ ch.φ y v).1) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg ‖zDer ch N y v‖]) (sq_nonneg _)
    exact ⟨norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1),
      (pow_eq_zero_iff two_ne_zero).mp h2⟩
  · intro h
    unfold centreEnergyC frameSum
    refine Finset.sum_eq_zero fun k _ => ?_
    set X := (hframe (N (ch.φ y)) k : V)
    have hX : X ∈ horSpace (N (ch.φ y)) := (hframe (N (ch.φ y)) k).2
    have hd := fderiv_lift hE hN hy hX
    have hv : Θc (ch.φ y) (fderiv ℝ ch.φ y (lift ch y X)) = 0 := by rw [hd]; exact Θc_hor _ _
    obtain ⟨h1, h2⟩ := h _ hv
    rw [hd, hor_fst] at h2
    show ‖zDer ch N y (lift ch y X)‖ ^ 2 + (uDer ch N y (lift ch y X) + rip (I • nuC ch N y) X) ^ 2 = 0
    rw [h1, h2]; simp

/-- At a noncharacteristic point some tangent vector has `Θ ≠ 0`. -/
theorem exists_theta_ne_zero (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    ∃ w, Θc (ch.φ y) (fderiv ℝ ch.φ y w) ≠ 0 := by
  set p := ch.φ y
  set M := N p
  set X : V := (-M.2) • M.1
  set t0 : V × ℝ := (X, ‖M.1‖ ^ 2 - rip (I • p.1) X)
  have hker : t0 ∈ LinearMap.ker (g1Lin p M) := by
    rw [LinearMap.mem_ker, g1Lin_apply, g1pair_eq]
    simp only [Θc, t0, X, sub_add_cancel, rip_rsmul_right, rip_self]
    ring
  rw [← range_fderiv_eq_ker hE hN hy] at hker
  obtain ⟨w, hw⟩ := hker
  refine ⟨w, ?_⟩
  have hw' : fderiv ℝ ch.φ y w = t0 := hw
  rw [hw']
  simp only [Θc, t0, sub_add_cancel]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg)

omit [NormedSpace ℝ E] [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma continuousAt_Θc {f : E → V × ℝ} {g : E → V × ℝ} {y : E} (hf : ContinuousAt f y)
    (hg : ContinuousAt g y) : ContinuousAt (fun y => Θc (f y) (g y)) y := by
  unfold Θc rip
  have h1 : ContinuousAt (fun y => I • (f y).1) y := hf.fst.const_smul I
  have h2 : ContinuousAt (fun y => (g y).1) y := hg.fst
  exact hg.snd.add (Complex.continuous_re.continuousAt.comp (h1.inner h2))

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma contDiffAt_cenC_z (hN : ChartNormal ch N) (hy : y ∈ ch.U) :
    ContDiffAt ℝ 1 (fun y => (cenC ch N y).z) y := by
  have h := ((contDiffOn_cenExt hN.contDiff).contDiffAt (ch.isOpen.mem_nhds hy)).fst
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [cenC_eventuallyEq hN.unit hy] with y' hy'
  rw [← hy']; rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma contDiffAt_tiltC (hN : ChartNormal ch N) (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    ContDiffAt ℝ 1 (tiltC ch N) y := by
  have hs := abs_lt.mp (abs_snd_lt_one (hN.unit _ (ch.mapsTo hy)) hreg)
  have hNφ : ContDiffAt ℝ 1 (N ∘ ch.φ) y := hN.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  exact (Real.contDiffAt_arcsin (by linarith) (by linarith)).comp y hNφ.snd

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma continuousAt_nuC (hN : ChartNormal ch N) (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    ContinuousAt (nuC ch N) y := by
  have hNφ : ContinuousAt (N ∘ ch.φ) y :=
    (hN.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).continuousAt
  have h1 : ContinuousAt (fun y => (N (ch.φ y)).1) y := hNφ.fst
  have h2 : ContinuousAt (fun y => ((‖(N (ch.φ y)).1‖⁻¹ : ℝ) : ℂ)) y :=
    Complex.continuous_ofReal.continuousAt.comp
      (h1.norm.inv₀ (norm_ne_zero_iff.mpr hreg))
  exact h2.smul h1

/-- If the zero-energy condition fails at a noncharacteristic point `φ(y₁)`, then `𝔢 > 0` on a
neighbourhood of `y₁`. -/
theorem centreEnergyC_pos_nhds (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) {y1 : E} (hy1 : y1 ∈ ch.U) (hreg : (N (ch.φ y1)).1 ≠ 0)
    {v0 : E} (hv0 : Θc (ch.φ y1) (fderiv ℝ ch.φ y1 v0) = 0)
    (hfail : ¬ (zDer ch N y1 v0 = 0 ∧
      uDer ch N y1 v0 + rip (I • nuC ch N y1) (fderiv ℝ ch.φ y1 v0).1 = 0)) :
    ∀ᶠ y in 𝓝 y1, 0 < centreEnergyC ch N y := by
  obtain ⟨w0, hw0⟩ := exists_theta_ne_zero hE hN hy1 hreg
  have hU : ch.U ∈ 𝓝 y1 := ch.isOpen.mem_nhds hy1
  have hφ : ContDiffAt ℝ 2 ch.φ y1 := ch.contDiff.contDiffAt hU
  have hφc : ContinuousAt ch.φ y1 := hφ.continuousAt
  have hDφ : ContinuousAt (fderiv ℝ ch.φ) y1 := hφ.continuousAt_fderiv (by norm_num)
  set θ : E → E → ℝ := fun y u => Θc (ch.φ y) (fderiv ℝ ch.φ y u)
  have hθ : ∀ u, ContinuousAt (fun y => θ y u) y1 := fun u =>
    continuousAt_Θc hφc (hDφ.clm_apply continuousAt_const)
  set vf : E → E := fun y => v0 - (θ y v0 / θ y w0) • w0
  have hvf : ContinuousAt vf y1 :=
    continuousAt_const.sub (((hθ v0).div (hθ w0) hw0).smul continuousAt_const)
  have hvf1 : vf y1 = v0 := by
    simp only [vf, θ]; rw [hv0, zero_div, zero_smul, sub_zero]
  set g : E → ℝ := fun y => ‖zDer ch N y (vf y)‖ ^ 2 +
    (uDer ch N y (vf y) + rip (I • nuC ch N y) (fderiv ℝ ch.φ y (vf y)).1) ^ 2
  have hz : ContinuousAt (zDer ch N) y1 :=
    (contDiffAt_cenC_z hN hy1).continuousAt_fderiv (by norm_num)
  have hu : ContinuousAt (uDer ch N) y1 :=
    (contDiffAt_tiltC hN hy1 hreg).continuousAt_fderiv (by norm_num)
  have hg : ContinuousAt g y1 := by
    have h1 : ContinuousAt (fun y => zDer ch N y (vf y)) y1 := hz.clm_apply hvf
    have h2 : ContinuousAt (fun y => uDer ch N y (vf y)) y1 := hu.clm_apply hvf
    have h3 : ContinuousAt (fun y => (fderiv ℝ ch.φ y (vf y)).1) y1 :=
      (hDφ.clm_apply hvf).fst
    have h4 : ContinuousAt (fun y => I • nuC ch N y) y1 := (continuousAt_nuC hN hy1 hreg).const_smul I
    have h5 : ContinuousAt (fun y => rip (I • nuC ch N y) (fderiv ℝ ch.φ y (vf y)).1) y1 :=
      Complex.continuous_re.continuousAt.comp (h4.inner h3)
    exact (h1.norm.pow 2).add ((h2.add h5).pow 2)
  have hg1 : 0 < g y1 := by
    simp only [g, hvf1]
    by_contra hle
    push Not at hle
    have ha := sq_nonneg ‖zDer ch N y1 v0‖
    have hb := sq_nonneg (uDer ch N y1 v0 + rip (I • nuC ch N y1) (fderiv ℝ ch.φ y1 v0).1)
    apply hfail
    constructor
    · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
    · exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  filter_upwards [hg.eventually (lt_mem_nhds hg1), hU,
    (hθ w0).eventually (isOpen_ne.mem_nhds hw0)] with y hgy hyU hθy
  have hvy : Θc (ch.φ y) (fderiv ℝ ch.φ y (vf y)) = 0 := by
    have hθy' : Θc (ch.φ y) (fderiv ℝ ch.φ y w0) ≠ 0 := hθy
    simp only [vf, map_sub, map_smul]
    rw [Θc_sub_smul]
    simp only [θ]
    rw [div_mul_cancel₀ _ hθy', sub_self]
  have hlow := centreEnergyC_lower hE hN hyU hvy
  have hnn := centreEnergyC_nonneg (ch := ch) (N := N) (y := y)
  rcases hnn.lt_or_eq with h | h
  · exact h
  · rw [← h, mul_zero] at hlow
    exact absurd hlow (not_le.mpr hgy)

/-- Sanity check of the frame: the chart vectors `lift(E_a)` are horizontal and their images
`dφ(lift E_a)` are `g₁`-orthonormal, i.e. they form an orthonormal frame of `𝒟 ∩ TΣ`. -/
theorem g1_lift_hframe (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    (hy : y ∈ ch.U) (k l : Fin (Module.finrank ℝ (horSpace (N (ch.φ y))))) :
    Θc (ch.φ y) (fderiv ℝ ch.φ y (lift ch y (hframe (N (ch.φ y)) k))) = 0 ∧
    g1 (Heis.ofProd (ch.φ y)) (fderiv ℝ ch.φ y (lift ch y (hframe (N (ch.φ y)) k)))
      (fderiv ℝ ch.φ y (lift ch y (hframe (N (ch.φ y)) l))) = if k = l then 1 else 0 := by
  rw [fderiv_lift hE hN hy (hframe (N (ch.φ y)) k).2, fderiv_lift hE hN hy (hframe (N (ch.φ y)) l).2]
  refine ⟨Θc_hor _ _, ?_⟩
  have h1 : Heis.Θ (Heis.ofProd (ch.φ y)) (hor (ch.φ y) (hframe (N (ch.φ y)) k)) = 0 :=
    Θc_hor _ _
  have h2 : Heis.Θ (Heis.ofProd (ch.φ y)) (hor (ch.φ y) (hframe (N (ch.φ y)) l)) = 0 :=
    Θc_hor _ _
  rw [g1, h1, h2, mul_zero, add_zero, hor_fst, hor_fst, rip_eq_real_inner]
  exact orthonormal_iff_ite.mp (hframe (N (ch.φ y))).orthonormal k l

/-- Sanity check: `centreEnergyC` is `centreEnergyAt` (`ZeroEnergy.lean`) evaluated on the frame
`lift(E_a)`. -/
theorem centreEnergyC_eq_centreEnergyAt (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) (hy : y ∈ ch.U) :
    centreEnergyC ch N y =
      centreEnergyAt ch N y fun k => lift ch y (hframe (N (ch.φ y)) k : V) := by
  rw [centreEnergyC, centreEnergyAt, frameSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_lift hE hN hy (hframe (N (ch.φ y)) k).2, hor_fst]
  rfl

end DensityLemmas

end PansuC2
