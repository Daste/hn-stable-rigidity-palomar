/-
T2, step R2 (forms): **rotation fields, the CR energy density and integration by parts on
`S^{2n−1}`** for complex-valued functions.

With a real orthonormal basis `(e_a)` of `V` (`N = dim_ℝ V = 2n`), the rotation fields
`M_{ab}x = ⟪e_a,x⟫e_b − ⟪e_b,x⟫e_a` and the Hopf field `Jx = ix`:

* `crE f g x = ½ Σ_{a,b} conj(L_{ab}f) L_{ab}g − conj(Tf) Tg` (`L_{ab} = rot M_{ab}`, `T = rot J`),
  the sesquilinear CR energy density; on the unit sphere and for real `ψ`,
  `crE ψ ψ = |∇_bψ|²` (`crE_real_eq`), and `re crE g g ≥ 0` for complex `g` (`re_crE_self_nonneg`);
* `Aop f = −½ Σ L_{ab}² f + T² f` (the positive CR sub-Laplacian `−Δ_b`, written with the ambient
  rotation fields), and `∫_S crE w f dω = ∫_S conj(w) (Aop f) dω` (`integral_crE_eq`) for `w ∈ C¹`,
  `f ∈ C²`;
* the algebraic identities behind both: the Lagrange identity `lagrange`
  (`½ Σ λ(M_{ab}x) μ(M_{ab}x) = |x|² Σ_c λ(e_c)μ(e_c) − λ(x)μ(x)`) and the trace identity
  `half_sum_rotSq` (`½ Σ M_{ab}² x = −(N−1)x`).
-/
module

public import PansuC2.T2.CRSphere
public import PansuC2.T2.SphereIBP

@[expose] public section

open Set Function Metric MeasureTheory Measure Filter Topology Complex
open scoped RealInnerProductSpace ComplexConjugate ContDiff

noncomputable section

namespace PansuC2.CR

open PansuC2.Sphere

attribute [local instance] InnerProductSpace.complexToReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The real orthonormal basis used for the rotation fields. -/
def rb (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] :
    OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V :=
  stdOrthonormalBasis ℝ V

/-- The rotation field `M_{ab} x = ⟪e_a, x⟫ e_b − ⟪e_b, x⟫ e_a`. -/
def Mab (a b : Fin (Module.finrank ℝ V)) : V →L[ℝ] V :=
  (innerSL ℝ (rb V a)).smulRight (rb V b) - (innerSL ℝ (rb V b)).smulRight (rb V a)

lemma Mab_apply (a b : Fin (Module.finrank ℝ V)) (x : V) :
    Mab a b x = ⟪rb V a, x⟫ • rb V b - ⟪rb V b, x⟫ • rb V a := by
  simp [Mab]

/-- The Hopf field `J x = i x`, as a real-linear map. -/
def Jr : V →L[ℝ] V := ((Complex.I : ℂ) • ContinuousLinearMap.id ℂ V).restrictScalars ℝ

@[simp] lemma Jr_apply (x : V) : Jr x = Complex.I • x := by simp [Jr]

lemma isSkew_Mab (a b : Fin (Module.finrank ℝ V)) : IsSkew (Mab a b) := by
  intro x y
  simp only [Mab_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial]
  rw [real_inner_comm (rb V a) x, real_inner_comm (rb V b) x]
  ring

lemma isSkew_Jr : IsSkew (Jr : V →L[ℝ] V) := by
  intro x y
  simp only [Jr_apply, real_inner_eq_re_inner ℂ, inner_smul_left, inner_smul_right,
    Complex.conj_I]
  simp [Complex.mul_re]

/-! ### Algebraic identities -/

lemma sum_coord (x : V) : ∑ a, ⟪rb V a, x⟫ • rb V a = x := (rb V).sum_repr' x

lemma apply_eq_sum (ℓ : V →L[ℝ] ℂ) (x : V) :
    ℓ x = ∑ a, (⟪rb V a, x⟫ : ℂ) * ℓ (rb V a) := by
  conv_lhs => rw [← sum_coord x]
  simp [_root_.map_sum, map_smul, Complex.real_smul]

lemma norm_sq_eq_sum (x : V) : ‖x‖ ^ 2 = ∑ a, ⟪rb V a, x⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (rb V).sum_inner_mul_inner x x]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_comm x (rb V a)]; ring

/-- **Lagrange identity** for two real-linear functionals:
`½ Σ_{a,b} ℓ(M_{ab}x) κ(M_{ab}x) = |x|² Σ_c ℓ(e_c) κ(e_c) − ℓ(x) κ(x)`. -/
theorem lagrange (ℓ κ : V →L[ℝ] ℂ) (x : V) :
    (1 / 2 : ℂ) * ∑ a, ∑ b, ℓ (Mab a b x) * κ (Mab a b x) =
      ((‖x‖ ^ 2 : ℝ) : ℂ) * ∑ c, ℓ (rb V c) * κ (rb V c) - ℓ x * κ x := by
  set X : Fin (Module.finrank ℝ V) → ℂ := fun a => (⟪rb V a, x⟫ : ℂ)
  set L : Fin (Module.finrank ℝ V) → ℂ := fun a => ℓ (rb V a)
  set K : Fin (Module.finrank ℝ V) → ℂ := fun a => κ (rb V a)
  have hℓ : ∀ a b, ℓ (Mab a b x) = X a * L b - X b * L a := fun a b => by
    simp [Mab_apply, X, L, map_sub, map_smul, Complex.real_smul]
  have hκ : ∀ a b, κ (Mab a b x) = X a * K b - X b * K a := fun a b => by
    simp [Mab_apply, X, K, map_sub, map_smul, Complex.real_smul]
  have hx : ((‖x‖ ^ 2 : ℝ) : ℂ) = ∑ a, X a ^ 2 := by
    rw [norm_sq_eq_sum]; push_cast; rfl
  have hℓx : ℓ x = ∑ a, X a * L a := apply_eq_sum ℓ x
  have hκx : κ x = ∑ a, X a * K a := apply_eq_sum κ x
  simp_rw [hℓ, hκ]
  rw [hx, hℓx, hκx]
  have e1 : ∀ a b, (X a * L b - X b * L a) * (X a * K b - X b * K a) =
      (X a ^ 2 * (L b * K b) - X a * L a * (X b * K b)) +
        (X b ^ 2 * (L a * K a) - X b * L b * (X a * K a)) := fun a b => by ring
  simp_rw [e1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => X b ^ 2 * (L a * K a) - X b * L b * (X a * K a))]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- **Trace identity**: `½ Σ_{a,b} M_{ab}(M_{ab} x) = −(N−1) x`. -/
theorem half_sum_rotSq (x : V) :
    (1 / 2 : ℝ) • ∑ a, ∑ b, Mab a b (Mab a b x) =
      -((Module.finrank ℝ V : ℝ) - 1) • x := by
  classical
  have ho := orthonormal_iff_ite.1 (rb V).orthonormal
  have h1 : ∀ a b, Mab a b (Mab a b x) =
      ((if a = b then ⟪rb V a, x⟫ else 0) - ⟪rb V b, x⟫) • rb V b -
        (⟪rb V a, x⟫ - if a = b then ⟪rb V b, x⟫ else 0) • rb V a := fun a b => by
    simp only [Mab_apply, inner_sub_right, inner_smul_right, ho]
    congr 2 <;> split_ifs <;> simp_all
  simp_rw [h1, sub_smul, Finset.sum_sub_distrib]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [sum_coord]
  have hs' : ∑ x_1 : Fin (Module.finrank ℝ V), Module.finrank ℝ V • ⟪rb V x_1, x⟫ • rb V x_1 =
      (Module.finrank ℝ V) • x := by
    rw [← Finset.smul_sum, sum_coord]
  rw [hs', ← Nat.cast_smul_eq_nsmul ℝ]
  module

/-- Real form of the Lagrange identity. -/
theorem lagrange_real (κ : V →L[ℝ] ℝ) (x : V) :
    (1 / 2 : ℝ) * ∑ a, ∑ b, κ (Mab a b x) ^ 2 =
      ‖x‖ ^ 2 * ∑ c, κ (rb V c) ^ 2 - κ x ^ 2 := by
  have h := lagrange (Complex.ofRealCLM.comp κ) (Complex.ofRealCLM.comp κ) x
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] at h
  have h' : (((1 / 2 : ℝ) * ∑ a, ∑ b, κ (Mab a b x) ^ 2 : ℝ) : ℂ) =
      ((‖x‖ ^ 2 * ∑ c, κ (rb V c) ^ 2 - κ x ^ 2 : ℝ) : ℂ) := by
    push_cast at h ⊢; simp only [sq] at h ⊢; exact h
  exact_mod_cast h'

/-- `|A − ⟪A,ζ⟫ζ − ⟪A,iζ⟫iζ|² = |A|² − ⟪A,ζ⟫² − ⟪A,iζ⟫²` for `|ζ| = 1`. -/
theorem norm_proj_sq (A : V) {ζ : V} (hζ : ‖ζ‖ = 1) :
    ‖A - ⟪A, ζ⟫ • ζ - ⟪A, I • ζ⟫ • (I • ζ)‖ ^ 2 = ‖A‖ ^ 2 - ⟪A, ζ⟫ ^ 2 - ⟪A, I • ζ⟫ ^ 2 := by
  have h1 : ⟪ζ, ζ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hζ]; norm_num
  have h2 : ⟪I • ζ, I • ζ⟫ = 1 := by rw [inner_I_smul_I_smul, h1]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h1, h2,
    inner_I_smul_self, inner_I_smul_self', conj_trivial, real_inner_comm ζ A,
    real_inner_comm (I • ζ) A]
  ring

lemma bessel_xi (A : V) {ζ : V} (hζ : ‖ζ‖ = 1) : ⟪A, ζ⟫ ^ 2 + ⟪A, I • ζ⟫ ^ 2 ≤ ‖A‖ ^ 2 := by
  have := norm_proj_sq A hζ
  nlinarith [sq_nonneg ‖A - ⟪A, ζ⟫ • ζ - ⟪A, I • ζ⟫ • (I • ζ)‖]

lemma sum_sq_apply (κ : V →L[ℝ] ℝ) :
    ∑ c, κ (rb V c) ^ 2 = ‖(InnerProductSpace.toDual ℝ V).symm κ‖ ^ 2 := by
  rw [norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

lemma apply_eq_inner (κ : V →L[ℝ] ℝ) (y : V) :
    κ y = ⟪(InnerProductSpace.toDual ℝ V).symm κ, y⟫ := by
  rw [InnerProductSpace.toDual_symm_apply]

/-! ### Rotation derivatives -/

lemma rot_clm (M : V →L[ℝ] V) (ℓ : V →L[ℝ] ℂ) (x : V) : rot M ℓ x = ℓ (M x) := by
  simp [rot, ContinuousLinearMap.fderiv]

lemma rot_star (M : V →L[ℝ] V) (f : V → ℂ) (x : V) :
    rot M (fun y => star (f y)) x = star (rot M f x) := by
  simp only [rot]
  rw [fderiv_star]
  rfl

lemma contDiff_rot_two {M : V →L[ℝ] V} {f : V → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (rot M f) :=
  (hf.fderiv_right (by norm_num)).clm_apply M.contDiff

lemma contDiff_rot_one {M : V →L[ℝ] V} {f : V → ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (rot M f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply M.continuous

lemma contDiff_rot_inf {M : V →L[ℝ] V} {f : V → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rot M f) :=
  (hf.fderiv_right (by simp)).clm_apply M.contDiff

/-! ### The CR energy density and the sub-Laplacian -/

/-- The sesquilinear CR energy density
`crE f g = ½ Σ_{a,b} conj(L_{ab} f) L_{ab} g − conj(T f) T g` (`L_{ab} = rot M_{ab}`, `T = rot J`). -/
def crE (f g : V → ℂ) (x : V) : ℂ :=
  (1 / 2 : ℂ) * ∑ a, ∑ b, star (rot (Mab a b) f x) * rot (Mab a b) g x -
    star (rot Jr f x) * rot Jr g x

/-- The round Casimir `½ Σ_{a,b} L_{ab}² f` (a nonpositive operator). -/
def RC (f : V → ℂ) (x : V) : ℂ := (1 / 2 : ℂ) * ∑ a, ∑ b, rot (Mab a b) (rot (Mab a b) f) x

/-- The CR sub-Laplacian `Aop f = −½ Σ L_{ab}² f + T² f` (`= −Δ_b f` on the sphere). -/
def Aop (f : V → ℂ) (x : V) : ℂ := -RC f x + rot Jr (rot Jr f) x

lemma rot_ofReal {ψ : V → ℝ} {x : V} (hψ : DifferentiableAt ℝ ψ x) (M : V →L[ℝ] V) :
    rot M (fun y => (ψ y : ℂ)) x = (fderiv ℝ ψ x (M x) : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt (x := ψ x)).comp x hψ.hasFDerivAt
  simp only [rot]
  rw [show (fun y => (ψ y : ℂ)) = Complex.ofRealCLM ∘ ψ from rfl, h.fderiv]
  simp

/-- **Bridge**: for real `ψ` and `|x| = 1`, `crE ψ ψ = |∇_bψ|²` (the source's `|∇_bψ|²`). -/
theorem crE_real_eq {ψ : V → ℝ} {x : V} (hψ : DifferentiableAt ℝ ψ x) (hx : ‖x‖ = 1) :
    crE (fun y => (ψ y : ℂ)) (fun y => (ψ y : ℂ)) x = ((‖horGrad ψ x‖ ^ 2 : ℝ) : ℂ) := by
  set κ := fderiv ℝ ψ x
  have hL := lagrange_real κ x
  rw [norm_horGrad_sq ψ hx, hx, one_pow, one_mul, sum_sq_apply] at *
  simp only [crE, rot_ofReal hψ, Complex.star_def, Complex.conj_ofReal, Jr_apply]
  have hg : (InnerProductSpace.toDual ℝ V).symm κ = gradient ψ x := rfl
  rw [hg] at hL
  have e1 : ⟪gradient ψ x, x⟫ = κ x := by rw [← hg, ← apply_eq_inner]
  have e2 : ⟪gradient ψ x, I • x⟫ = κ (I • x) := by rw [← hg, ← apply_eq_inner]
  rw [e1, e2]
  have : ((1 / 2 : ℂ) * ∑ a, ∑ b, (κ (Mab a b x) : ℂ) * (κ (Mab a b x) : ℂ)) =
      (((1 / 2 : ℝ) * ∑ a, ∑ b, κ (Mab a b x) ^ 2 : ℝ) : ℂ) := by
    push_cast; simp [sq]
  rw [this, hL]
  push_cast; ring

/-- **Positivity of the CR energy density** on the unit sphere: `re crE g g ≥ 0`. -/
theorem re_crE_self_nonneg (g : V → ℂ) {x : V} (hx : ‖x‖ = 1) : 0 ≤ (crE g g x).re := by
  set D := fderiv ℝ g x
  set Dr : V →L[ℝ] ℝ := Complex.reCLM.comp D
  set Di : V →L[ℝ] ℝ := Complex.imCLM.comp D
  have hsq : ∀ z : ℂ, (star z * z).re = z.re ^ 2 + z.im ^ 2 := fun z => by
    simp [Complex.mul_re, sq]
  have hre : (crE g g x).re = ((1 / 2 : ℝ) * ∑ a, ∑ b, Dr (Mab a b x) ^ 2 - Dr (I • x) ^ 2) +
      ((1 / 2 : ℝ) * ∑ a, ∑ b, Di (Mab a b x) ^ 2 - Di (I • x) ^ 2) := by
    simp only [crE, rot, Jr_apply, Complex.sub_re]
    rw [show ((1 / 2 : ℂ) * ∑ a, ∑ b, star (D (Mab a b x)) * D (Mab a b x)).re =
        (1 / 2 : ℝ) * ∑ a, ∑ b, (star (D (Mab a b x)) * D (Mab a b x)).re by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
      simp [Complex.re_sum]]
    simp only [hsq, Finset.sum_add_distrib, Dr, Di, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  rw [hre, lagrange_real, lagrange_real, hx, one_pow, one_mul, sum_sq_apply, sum_sq_apply,
    apply_eq_inner Dr x, apply_eq_inner Dr (I • x), apply_eq_inner Di x, apply_eq_inner Di (I • x)]
  have h1 := bessel_xi ((InnerProductSpace.toDual ℝ V).symm Dr) hx
  have h2 := bessel_xi ((InnerProductSpace.toDual ℝ V).symm Di) hx
  linarith

/-! ### Integration by parts -/

section IBP

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

lemma integrable_sphere_c {g : V → ℂ} (hg : Continuous g) :
    Integrable (fun ζ : sphere (0 : V) 1 => g ζ) μ.toSphere :=
  (hg.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- One rotation field: `∫_S conj(L w) L f = −∫_S conj(w) L² f`. -/
lemma integral_star_rot_mul_rot [Nontrivial V] {w f : V → ℂ} (hw : ContDiff ℝ 1 w)
    (hf : ContDiff ℝ 2 f) {M : V →L[ℝ] V} (hM : IsSkew M) :
    ∫ ζ : sphere (0 : V) 1, star (rot M w ζ) * rot M f ζ ∂μ.toSphere =
      -∫ ζ : sphere (0 : V) 1, star (w ζ) * rot M (rot M f) ζ ∂μ.toSphere := by
  have hw' : ContDiff ℝ 1 (fun y => star (w y)) := Complex.conjCLE.contDiff.comp hw
  have h := integral_sphere_rot_mul μ hw' (contDiff_rot_two (M := M) hf) hM
  simp only [rot_star] at h
  exact h

/-- **Integration by parts for the CR energy**: `∫_S crE w f dζ = ∫_S conj(w) Aop f dζ` for
`w ∈ C¹`, `f ∈ C²`. -/
theorem integral_crE_eq [Nontrivial V] {w f : V → ℂ} (hw : ContDiff ℝ 1 w) (hf : ContDiff ℝ 2 f) :
    ∫ ζ : sphere (0 : V) 1, crE w f ζ ∂μ.toSphere =
      ∫ ζ : sphere (0 : V) 1, star (w ζ) * Aop f ζ ∂μ.toSphere := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have cA : ∀ M : V →L[ℝ] V, Continuous fun x => star (rot M w x) * rot M f x := fun M =>
    (contDiff_rot_one hw).star.mul (contDiff_rot_one hf1)
  have cC : ∀ M : V →L[ℝ] V, Continuous fun x => star (w x) * rot M (rot M f) x := fun M =>
    hw.continuous.star.mul (contDiff_rot_one (contDiff_rot_two hf))
  have iA : ∀ M : V →L[ℝ] V, Integrable (fun ζ : sphere (0 : V) 1 =>
      star (rot M w ζ) * rot M f ζ) μ.toSphere := fun M => integrable_sphere_c μ (cA M)
  have iC : ∀ M : V →L[ℝ] V, Integrable (fun ζ : sphere (0 : V) 1 =>
      star (w ζ) * rot M (rot M f) ζ) μ.toSphere := fun M => integrable_sphere_c μ (cC M)
  have iSA : Integrable (fun ζ : sphere (0 : V) 1 => (1 / 2 : ℂ) *
      ∑ a, ∑ b, star (rot (Mab a b) w ζ) * rot (Mab a b) f ζ) μ.toSphere :=
    (integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => iA _).const_mul _
  have iSC : Integrable (fun ζ : sphere (0 : V) 1 => (1 / 2 : ℂ) *
      ∑ a, ∑ b, star (w ζ) * rot (Mab a b) (rot (Mab a b) f) ζ) μ.toSphere :=
    (integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => iC _).const_mul _
  have eL : ∀ ζ : sphere (0 : V) 1, crE w f ζ = (1 / 2 : ℂ) *
      ∑ a, ∑ b, star (rot (Mab a b) w ζ) * rot (Mab a b) f ζ -
        star (rot Jr w ζ) * rot Jr f ζ := fun ζ => rfl
  have eR : ∀ ζ : sphere (0 : V) 1, star (w ζ) * Aop f ζ = -((1 / 2 : ℂ) *
      ∑ a, ∑ b, star (w ζ) * rot (Mab a b) (rot (Mab a b) f) ζ) +
        star (w ζ) * rot Jr (rot Jr f) ζ := fun ζ => by
    have e : star (w ζ) * Aop f ζ = -((1 / 2 : ℂ) * (star (w ζ) *
        ∑ a, ∑ b, rot (Mab a b) (rot (Mab a b) f) ζ)) + star (w ζ) * rot Jr (rot Jr f) ζ := by
      simp only [Aop, RC]; ring
    rw [e, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  simp_rw [eL, eR]
  have iSC' : Integrable (fun ζ : sphere (0 : V) 1 => -((1 / 2 : ℂ) *
      ∑ a, ∑ b, star (w ζ) * rot (Mab a b) (rot (Mab a b) f) ζ)) μ.toSphere := iSC.neg
  rw [integral_sub iSA (iA Jr), integral_add iSC' (iC Jr), integral_neg,
    integral_const_mul, integral_const_mul, integral_finset_sum _ fun a _ =>
      integrable_finset_sum _ fun b _ => iA _, integral_finset_sum _ fun a _ =>
      integrable_finset_sum _ fun b _ => iC _]
  simp_rw [integral_finset_sum _ fun b _ => iA _, integral_finset_sum _ fun b _ => iC _]
  rw [integral_star_rot_mul_rot μ hw hf isSkew_Jr]
  simp_rw [integral_star_rot_mul_rot μ hw hf (isSkew_Mab _ _)]
  simp only [Finset.sum_neg_distrib]
  ring

end IBP

end PansuC2.CR
