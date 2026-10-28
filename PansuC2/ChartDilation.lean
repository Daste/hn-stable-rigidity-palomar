/-
The dilation field in the forms of CKL-JS §2: pointwise identities behind CKL-RIG Lemma 3.1 and
CKL-RIG Proposition 3.2.

The densities are polynomials in the `1`-jet of the deformed chart, homogeneous under the dilations
(`G_{δ_r∘f} = r^{2n+1}G_f`, `v_{δ_r∘f} = r^{2n+2}v_f`). Differentiating the homogeneity at `r = 1`
(on the level of the matrices `[D_a(f), ∂f]` and `D(z∘f)`) gives, for every field `W`,

* `Ġ_Dil = (2n+1) G`, `v̇_Dil = (2n+2) v` (hence `δP₀[Dil] = (2n+1)P₀(Σ)`, `δV[Dil] = (2n+2)|Ω|`),
* `G_{Dil,W} = (2n+1) Ġ_W − Ġ_{Dil∘W}`, `v_{Dil,W} = (2n+2) v̇_W − v̇_{Dil∘W}`,

where `Dil∘W` is the field `p ↦ Dil(W(p)) = (W_z(p), 2W_t(p))` (the derivative of the linear field `Dil`
in the direction `W`). Integrated, `Hess_h(Dil,W) = (2n+1)δP₀[W] − (2n+2)hδV[W] − δ𝓕_h[Dil∘W]`, which
is `−hδV[W]` at a stationary boundary (CKL-RIG Proposition 3.2); no (V3) and no density argument are needed.
-/
module

public import PansuC2.ChartForms

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

/-! ### Matrix identities -/

/-- `T X = ΛX − X E₀₀` with `Λ = diag(2, 1, …, 1)`: the generator of `X ↦ D_r X F_r`,
`D_r = diag(r², r, …, r)` (rows: `t` first), `F_r = diag(2 − r, 1, …, 1)`. -/
def dilT {k : ℕ} (X : Fin (k + 1) → Fin (k + 1) → ℝ) : Fin (k + 1) → Fin (k + 1) → ℝ :=
  fun i j => (if i = 0 then 2 else 1) * X i j - (if j = 0 then X i j else 0)

/-- `T` as a continuous linear map. -/
def dilTL (k : ℕ) : (Fin (k + 1) → Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → Fin (k + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := dilT
      map_add' := fun X Y => by
        ext i j; simp only [dilT, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r X => by
        ext i j; simp only [dilT, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }

@[simp] lemma dilTL_apply {k : ℕ} (X : Fin (k + 1) → Fin (k + 1) → ℝ) : dilTL k X = dilT X := rfl

/-- Euler-type identity: `D det(X)[T X] = (k+1) det X` (`det(D_r X F_r) = r^{k+2}(2−r) det X`). -/
lemma fderiv_detP_dilT {k : ℕ} (X : Fin (k + 1) → Fin (k + 1) → ℝ) :
    fderiv ℝ detP X (dilT X) = (k + 1) * detP X := by
  set u : ℝ → Fin (k + 1) → ℝ := fun r => Fin.cons (r ^ 2) fun _ => r
  set v : ℝ → Fin (k + 1) → ℝ := fun r => Fin.cons (2 - r) fun _ => 1
  set u' : Fin (k + 1) → ℝ := Fin.cons 2 fun _ => 1
  set v' : Fin (k + 1) → ℝ := Fin.cons (-1) fun _ => 0
  have hu : ∀ i, HasDerivAt (fun r => u r i) (u' i) 1 := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [u, u'] using hasDerivAt_pow 2 (1 : ℝ)
    | succ i => simpa [u, u'] using hasDerivAt_id' (1 : ℝ)
  have hv : ∀ j, HasDerivAt (fun r => v r j) (v' j) 1 := by
    intro j
    cases j using Fin.cases with
    | zero => simpa [v, v'] using (hasDerivAt_id (1 : ℝ)).const_sub 2
    | succ j => simpa [v, v'] using hasDerivAt_const (1 : ℝ) (1 : ℝ)
  have hu1 : ∀ i, u 1 i = 1 := fun i => by cases i using Fin.cases <;> simp [u]
  have hv1 : ∀ j, v 1 j = 1 := fun j => by cases j using Fin.cases <;> norm_num [v]
  set c : ℝ → Fin (k + 1) → Fin (k + 1) → ℝ := fun r i j => v r j * (u r i * X i j)
  have hc1 : c 1 = X := by ext i j; simp [c, hu1, hv1]
  have hc : HasDerivAt c (dilT X) 1 := by
    rw [hasDerivAt_pi]; intro i
    rw [hasDerivAt_pi]; intro j
    have := (hv j).mul ((hu i).mul_const (X i j))
    refine HasDerivAt.congr_deriv (f := fun r => c r i j) this ?_
    rw [hu1, hv1]
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [dilT, u', v'] <;> ring
  have h1 : HasDerivAt (fun r => detP (c r)) (fderiv ℝ detP X (dilT X)) 1 := by
    have hd := ((contDiff_detP (k := k + 1) (n := 1)).differentiable (by norm_num) X).hasFDerivAt
    rw [← hc1] at hd
    have := hd.comp_hasDerivAt (1 : ℝ) hc
    rwa [hc1] at this
  have hdet : ∀ r, detP (c r) = r ^ (k + 2) * (2 - r) * detP X := by
    intro r
    have : Matrix.of (c r) = Matrix.of fun i j => v r j * (Matrix.of fun i j => u r i * X i j) i j :=
      rfl
    have hX : (Matrix.of X).det = Matrix.det X := rfl
    have h3 : (Matrix.of fun i j => u r i * X i j).det = (∏ i, u r i) * (Matrix.of X).det :=
      Matrix.det_mul_column (u r) (Matrix.of X)
    rw [detP, this, Matrix.det_mul_row, h3, hX]
    simp only [Fin.prod_univ_succ, u, v, Fin.cons_zero, Fin.cons_succ, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, one_pow, mul_one, detP, hX]
    ring
  have h2 : HasDerivAt (fun r => detP (c r)) ((k + 1) * detP X) 1 := by
    simp only [hdet]
    have := ((hasDerivAt_pow (k + 2) (1 : ℝ)).mul ((hasDerivAt_id' (1 : ℝ)).const_sub 2)).mul_const
      (detP X)
    refine HasDerivAt.congr_deriv (f := fun r : ℝ => r ^ (k + 2) * (2 - r) * detP X) this ?_
    push_cast; ring
  exact h1.unique h2

/-- Differentiated: `D²det(X)[B, TX] + D det(X)[TB] = (k+1) D det(X)[B]`. -/
lemma fderiv2_detP_dilT {k : ℕ} (X B : Fin (k + 1) → Fin (k + 1) → ℝ) :
    fderiv ℝ (fderiv ℝ detP) X B (dilT X) + fderiv ℝ detP X (dilT B) =
      (k + 1) * fderiv ℝ detP X B := by
  have hD : HasFDerivAt (fderiv ℝ (detP (k := k + 1))) (fderiv ℝ (fderiv ℝ detP) X) X :=
    (((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) X).hasFDerivAt
  have h1 := hD.clm_apply (dilTL k).hasFDerivAt
  have hfun : (fun X => fderiv ℝ (detP (k := k + 1)) X (dilTL k X)) =
      fun X => ((k : ℝ) + 1) * detP X := by
    funext X; exact fderiv_detP_dilT X
  rw [hfun] at h1
  have h2 := (((contDiff_detP (k := k + 1) (n := 1)).differentiable (by norm_num) X).hasFDerivAt).const_mul
    ((k : ℝ) + 1)
  have := congrArg (fun L => L B) (h1.unique h2)
  simpa [add_comm] using this

/-- Euler: `D det(A)[A] = k det A` for `k × k` matrices. -/
lemma fderiv_detP_self {k : ℕ} (A : Fin k → Fin k → ℝ) : fderiv ℝ detP A A = k * detP A := by
  have hd := ((contDiff_detP (k := k) (n := 1)).differentiable (by norm_num) A).hasFDerivAt
  have hc : HasDerivAt (fun r : ℝ => r • A) A 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const A
  have h1 : HasDerivAt (fun r : ℝ => detP (r • A)) (fderiv ℝ detP A A) 1 := by
    have hd' : HasFDerivAt detP (fderiv ℝ detP A) ((1 : ℝ) • A) := by rwa [one_smul]
    exact hd'.comp_hasDerivAt (1 : ℝ) hc
  have hdet : ∀ r : ℝ, detP (r • A) = r ^ k * detP A := by
    intro r
    have : Matrix.of (r • A) = r • Matrix.of A := rfl
    show (Matrix.of (r • A)).det = r ^ k * (Matrix.of A).det
    rw [this, Matrix.det_smul, Fintype.card_fin]
  have h2 : HasDerivAt (fun r : ℝ => detP (r • A)) (k * detP A) 1 := by
    simp only [hdet]
    simpa using (hasDerivAt_pow k (1 : ℝ)).mul_const (detP A)
  exact h1.unique h2

/-- Differentiated: `D²det(A)[B, A] + D det(A)[B] = k D det(A)[B]`. -/
lemma fderiv2_detP_self {k : ℕ} (A B : Fin k → Fin k → ℝ) :
    fderiv ℝ (fderiv ℝ detP) A B A + fderiv ℝ detP A B = k * fderiv ℝ detP A B := by
  have hD : HasFDerivAt (fderiv ℝ (detP (k := k))) (fderiv ℝ (fderiv ℝ detP) A) A :=
    (((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) A).hasFDerivAt
  have h1 := hD.clm_apply (hasFDerivAt_id A)
  have hfun : (fun A => fderiv ℝ (detP (k := k)) A (id A)) = fun A => (k : ℝ) * detP A := by
    funext A; exact fderiv_detP_self A
  rw [hfun] at h1
  have h2 := (((contDiff_detP (k := k) (n := 1)).differentiable (by norm_num) A).hasFDerivAt).const_mul
    (k : ℝ)
  have := congrArg (fun L => L B) (h1.unique h2)
  simpa [add_comm] using this

/-! ### The dilation field in a chart -/

/-- `Dil` as a continuous linear map of `V × ℝ`. -/
def DilL : (V × ℝ) →L[ℝ] V × ℝ :=
  (ContinuousLinearMap.fst ℝ V ℝ).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ V ℝ)

omit [FiniteDimensional ℂ V] in
lemma coe_DilL : ⇑(DilL : (V × ℝ) →L[ℝ] V × ℝ) = DilC := by
  funext p; simp [DilL, DilC]

omit [FiniteDimensional ℂ V] in
lemma contDiff_DilC {n : WithTop ℕ∞} : ContDiff ℝ n (DilC : V × ℝ → V × ℝ) := by
  rw [← coe_DilL]; exact (DilL (V := V)).contDiff

omit [FiniteDimensional ℂ V] in
lemma contDiff_DilC_comp {W : V × ℝ → V × ℝ} {n : WithTop ℕ∞} (hW : ContDiff ℝ n W) :
    ContDiff ℝ n (DilC ∘ W) := contDiff_DilC.comp hW

variable {S : Set (V × ℝ)} {ch : C2Chart E S} (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

lemma gB_DilC {y : E} (hy : y ∈ ch.U) (a : Fin 𝔪) : gB ch DilC b a y = dilT (gA ch b a y) := by
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hd : fderiv ℝ (DilC ∘ ch.φ) y = DilL.comp (fderiv ℝ ch.φ y) := by
    rw [← coe_DilL]; exact (DilL.hasFDerivAt.comp y hφ.hasFDerivAt).fderiv
  ext r col
  cases r using Fin.cases <;> cases col using Fin.cases <;>
    simp [gB, gA, dilT, coordMat, hor, hd, DilC, DilL] <;> ring

lemma gB_DilC_comp {W : V × ℝ → V × ℝ} {y : E} (hW : DifferentiableAt ℝ (W ∘ ch.φ) y)
    (a : Fin 𝔪) : gB ch (DilC ∘ W) b a y = dilT (gB ch W b a y) := by
  have hd : fderiv ℝ ((DilC ∘ W) ∘ ch.φ) y = DilL.comp (fderiv ℝ (W ∘ ch.φ) y) := by
    rw [← coe_DilL]; exact (DilL.hasFDerivAt.comp y hW.hasFDerivAt).fderiv
  ext r col
  cases r using Fin.cases <;> cases col using Fin.cases <;>
    simp [gB, dilT, coordMat, hd, DilC, DilL] <;> ring

lemma vB_DilC {y : E} (hy : y ∈ ch.U) : vB ch DilC b y = vA ch b y := by
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hd : fderiv ℝ (DilC ∘ ch.φ) y = DilL.comp (fderiv ℝ ch.φ y) := by
    rw [← coe_DilL]; exact (DilL.hasFDerivAt.comp y hφ.hasFDerivAt).fderiv
  ext k j
  simp [vB, vA, hd, DilL]

lemma vB_DilC_comp {W : V × ℝ → V × ℝ} {y : E} (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) :
    vB ch (DilC ∘ W) b y = vB ch W b y := by
  have hd : fderiv ℝ ((DilC ∘ W) ∘ ch.φ) y = DilL.comp (fderiv ℝ (W ∘ ch.φ) y) := by
    rw [← coe_DilL]; exact (DilL.hasFDerivAt.comp y hW.hasFDerivAt).fderiv
  ext k j
  simp [vB, hd, DilL]

/-- `Ġ_Dil = (2n+1) G` (homogeneity of `G`). -/
lemma gdot_DilC {y : E} (hy : y ∈ ch.U) :
    gdot ch b DilC y = ((𝔪 : ℝ) + 1) • gdens0 ch b y := by
  simp only [gdot, gdens0, gB_DilC b hy, fderiv_detP_dilT, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1; ring

/-- `G_{Dil,W} = (2n+1) Ġ_W − Ġ_{Dil∘W}`. -/
lemma gmix_DilC {W : V × ℝ → V × ℝ} {y : E} (hy : y ∈ ch.U)
    (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) :
    gmix ch b DilC W y = ((𝔪 : ℝ) + 1) • gdot ch b W y - gdot ch b (DilC ∘ W) y := by
  simp only [gmix, gdot, gB_DilC b hy, gB_DilC_comp b hW, Finset.smul_sum, smul_smul,
    ← Finset.sum_sub_distrib, ← sub_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [fderiv2_detP_symm]
  linear_combination (-1 : ℝ) * fderiv2_detP_dilT (gA ch b a y) (gB ch W b a y)

/-- `δp[Dil] = (2n+1)|G|`. -/
lemma pdot_DilC {y : E} (hy : y ∈ ch.U) :
    pdot ch b DilC y = ((𝔪 : ℝ) + 1) * ‖gdens0 ch b y‖ := by
  rw [pdot, gdot_DilC b hy, rip_rsmul_right, rip_self]
  rcases eq_or_ne ‖gdens0 ch b y‖ 0 with h | h
  · simp [h]
  · field_simp

/-- `b(Dil,W) = (2n+1) δp[W] − δp[Dil∘W]` (pointwise, also where `G = 0`). -/
lemma hdensP_DilC {W : V × ℝ → V × ℝ} {y : E} (hy : y ∈ ch.U)
    (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) :
    hdensP ch b DilC W y = ((𝔪 : ℝ) + 1) * pdot ch b W y - pdot ch b (DilC ∘ W) y := by
  simp only [hdensP, pdot, gdot_DilC b hy, gmix_DilC b hy hW, rip_rsmul_left, rip_rsmul_right,
    rip_sub_right, rip_self]
  rcases eq_or_ne ‖gdens0 ch b y‖ 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- `v̇_Dil = (2n+2) v`. -/
lemma vdot_DilC {y : E} (hy : y ∈ ch.U) :
    vdot ch b DilC y = ((𝔪 : ℝ) + 2) * ((ch.φ y).2 * detP (vA ch b y)) := by
  simp only [vdot, vB_DilC b hy, fderiv_detP_self, DilC]
  ring

/-- `v_{Dil,W} = (2n+2) v̇_W − v̇_{Dil∘W}`. -/
lemma vmix_DilC {W : V × ℝ → V × ℝ} {y : E} (hy : y ∈ ch.U)
    (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) :
    vmix ch b DilC W y = ((𝔪 : ℝ) + 2) * vdot ch b W y - vdot ch b (DilC ∘ W) y := by
  have h1 := fderiv_detP_self (vA ch b y)
  have h2 := fderiv2_detP_self (vA ch b y) (vB ch W b y)
  have h3 := fderiv2_detP_symm (vA ch b y) (vA ch b y) (vB ch W b y)
  simp only [vmix, vdot, vB_DilC b hy, vB_DilC_comp b hW, DilC, Function.comp_apply]
  rw [h1, h3]
  linear_combination (ch.φ y).2 * h2

/-! ### Integrated identities -/

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

lemma cofG_chart_eq {i : ι} {y : E} (hy : y ∈ (c i).U) : cofG b (c i).φ y = gdens0 (c i) b y := by
  have := cofG_affFam (ch := c i) (W := (0 : V × ℝ → V × ℝ)) b (differentiable_const 0) hy 0
  simpa using this

/-- `P₀(Σ) = P_c(Id) = Σ_ℓ ∫ υ_ℓ |G|`. -/
lemma Pc_id_eq : σ.Pc b id = ∑ i ∈ σ.s, ∫ y in (c i).U,
    σ.χ i ((c i).φ y) * ‖gdens0 (c i) b y‖ ∂b.addHaar := by
  simp only [Pc, Function.id_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
  simp only [cofG_chart_eq b hy]

/-- `|Ω| = V_c(Id) = Σ_ℓ ∫ υ_ℓ ε_ℓ v`. -/
lemma Vc_id_eq : σ.Vc b N id = ∑ i ∈ σ.s, ∫ y in (c i).U,
    (σ.χ i ((c i).φ y) * orientC (c i) N b y) * ((c i).φ y).2 * detP (vA (c i) b y) ∂b.addHaar := by
  simp only [Vc, Function.id_comp, mul_assoc]
  rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma sum_integral_sub_smul {w f g h : ι → E → ℝ} (k : ℝ)
    (hf : ∀ i ∈ σ.s, IntegrableOn (fun y => w i y * f i y) (c i).U b.addHaar)
    (hg : ∀ i ∈ σ.s, IntegrableOn (fun y => w i y * g i y) (c i).U b.addHaar)
    (hh : ∀ i ∈ σ.s, ∀ y ∈ (c i).U, h i y = k * f i y - g i y) :
    ∑ i ∈ σ.s, ∫ y in (c i).U, w i y * h i y ∂b.addHaar =
      k * ∑ i ∈ σ.s, ∫ y in (c i).U, w i y * f i y ∂b.addHaar -
        ∑ i ∈ σ.s, ∫ y in (c i).U, w i y * g i y ∂b.addHaar := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← integral_const_mul, ← integral_sub ((hf i hi).const_mul k) (hg i hi)]
  refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
  simp only [hh i hi y hy]; ring

/-- **CKL-RIG Lemma 3.1, perimeter part** (homogeneity): `δP₀[Dil] = (2n+1) P₀(Σ)`. -/
theorem deltaP_DilC (hV : 0 < Module.finrank ℂ V) (hN : IsUnitNormal S c N) :
    σ.deltaP b DilC = ((𝔪 : ℝ) + 1) * σ.Pc b id := by
  rw [σ.deltaP_eq' hV hN contDiff_DilC, σ.Pc_id_eq b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
  simp only [pdot_DilC b hy]; ring

/-- **CKL-RIG Lemma 3.1, volume part** (homogeneity): `δV[Dil] = (2n+2) |Ω|`. -/
theorem deltaV_DilC (hN : IsUnitNormal S c N) :
    σ.deltaV b N DilC = ((𝔪 : ℝ) + 2) * σ.Vc b N id := by
  rw [σ.deltaV_eq' hN contDiff_DilC, σ.Vc_id_eq b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
  simp only [vdot_DilC b hy]; ring

/-- `Hess_P(Dil, W) = (2n+1) δP₀[W] − δP₀[Dil∘W]` for `W ∈ C¹` (`n ≥ 1`). -/
theorem hessP_DilC (hV : 0 < Module.finrank ℂ V) (hN : IsUnitNormal S c N) {W : V × ℝ → V × ℝ}
    (hW : ContDiff ℝ 1 W) :
    σ.hessP b DilC W = ((𝔪 : ℝ) + 1) * σ.deltaP b W - σ.deltaP b (DilC ∘ W) := by
  rw [σ.deltaP_eq' hV hN hW, σ.deltaP_eq' hV hN (contDiff_DilC_comp hW)]
  exact σ.sum_integral_sub_smul b _ (fun i hi => σ.integrableOn_pdot hi hW)
    (fun i hi => σ.integrableOn_pdot hi (contDiff_DilC_comp hW))
    fun i _ y hy => hdensP_DilC b hy (differentiableAt_comp_chart hW hy)

/-- `Hess_V(Dil, W) = (2n+2) δV[W] − δV[Dil∘W]` for `W ∈ C¹`. -/
theorem hessV_DilC (hN : IsUnitNormal S c N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    σ.hessV b N DilC W = ((𝔪 : ℝ) + 2) * σ.deltaV b N W - σ.deltaV b N (DilC ∘ W) := by
  rw [σ.deltaV_eq' hN hW, σ.deltaV_eq' hN (contDiff_DilC_comp hW)]
  exact σ.sum_integral_sub_smul b _ (fun i hi => σ.integrableOn_vdot hN hi hW)
    (fun i hi => σ.integrableOn_vdot hN hi (contDiff_DilC_comp hW))
    fun i _ y hy => vmix_DilC b hy (differentiableAt_comp_chart hW hy)

/-- **The dilation row of `Hess_h`** (proof of CKL-RIG Proposition 3.2, without (V3)): for every `C¹` field
`W` and every `h`,
`Hess_h(Dil, W) = (2n+1) δP₀[W] − (2n+2) h δV[W] − (δP₀[Dil∘W] − h δV[Dil∘W])`. -/
theorem hessF_DilC (hV : 0 < Module.finrank ℂ V) (hN : IsUnitNormal S c N) (h : ℝ)
    {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    σ.hessF b N h DilC W = ((𝔪 : ℝ) + 1) * σ.deltaP b W - ((𝔪 : ℝ) + 2) * h * σ.deltaV b N W -
      (σ.deltaP b (DilC ∘ W) - h * σ.deltaV b N (DilC ∘ W)) := by
  rw [hessF, σ.hessP_DilC b hV hN hW, σ.hessV_DilC b hN hW]
  ring

end HPerimeterData

end PansuC2
