/-
The forms of CKL-JS §2 ("The forms on `C¹` fields", the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality)) in chart form: for fields
`U, W : V × ℝ → V × ℝ` and a chart `φ`, with `G_s = G_{(Id+sW)∘φ}`,

* `Ġ_W = ∂_s|₀ G_{φ+sW∘φ}` (`gdot`), `G_{UW} = ∂_r∂_s|₀ G_{φ+rU∘φ+sW∘φ}` (`gmix`),
* `δp[W] = ⟨Ĝ, Ġ_W⟩` (`pdot`), `b(U,W) = ⟨Π_GĠ_U, Π_GĠ_W⟩/|G| + ⟨Ĝ, G_{UW}⟩` (`hdensP`),
* `δv[W] = v̇_W` (`vdot`), `b_V(U,W) = v_{UW}` (`vmix`),

and the integrated forms `Hess_P(U,W) = Σ_ℓ∫υ_ℓ b(U,W)`, `Hess_V(U,W) = Σ_ℓ∫υ_ℓ ε_ℓ b_V(U,W)`,
`Hess_h = Hess_P − h Hess_V` (`hessP`, `hessV`, `hessF`). `δP₀`, `δV` are the derivatives `deltaP`,
`deltaV` of `ChartStability.lean`, equal to the integrals of `pdot`, `vdot` (`deltaP_eq'`, `deltaV_eq'`).
-/
module

public import PansuC2.ChartSecondVariation

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-! ### Pointwise densities -/

section Densities

variable (ch : C2Chart E S) (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- The cofactor vector `G_φ` of the chart. -/
def gdens0 (y : E) : V := ∑ a, (-detP (gA ch b a y)) • eV a

/-- `Ġ_W = ∂_s|₀ G_{(Id+sW)∘φ}` (CKL-JS §2, "The forms on `C¹` fields"). -/
def gdot (W : V × ℝ → V × ℝ) (y : E) : V :=
  ∑ a, (-(fderiv ℝ detP (gA ch b a y) (gB ch W b a y))) • eV a

/-- `G_{UW} = ∂_r∂_s|₀ G_{(Id+rU+sW)∘φ}`. -/
def gmix (U W : V × ℝ → V × ℝ) (y : E) : V :=
  ∑ a, (-(fderiv ℝ (fderiv ℝ detP) (gA ch b a y) (gB ch U b a y) (gB ch W b a y))) • eV a

/-- The first-variation density of the perimeter `δp[W] = ⟨Ĝ, Ġ_W⟩` (`0` where `G = 0`). -/
def pdot (W : V × ℝ → V × ℝ) (y : E) : ℝ :=
  rip (gdens0 ch b y) (gdot ch b W y) / ‖gdens0 ch b y‖

/-- The Hessian density of the perimeter
`b(U,W) = (⟨Ġ_U, Ġ_W⟩ + ⟨G, G_{UW}⟩)/|G| − ⟨G,Ġ_U⟩⟨G,Ġ_W⟩/|G|³
= ⟨Π_GĠ_U, Π_GĠ_W⟩/|G| + ⟨Ĝ, G_{UW}⟩` (`0` where `G = 0`). -/
def hdensP (U W : V × ℝ → V × ℝ) (y : E) : ℝ :=
  (rip (gdot ch b U y) (gdot ch b W y) + rip (gdens0 ch b y) (gmix ch b U W y)) / ‖gdens0 ch b y‖ -
    rip (gdens0 ch b y) (gdot ch b U y) * rip (gdens0 ch b y) (gdot ch b W y) / ‖gdens0 ch b y‖ ^ 3

/-- The first-variation density of the volume `v̇_W = ∂_s|₀ v_{(Id+sW)∘φ}`. -/
def vdot (W : V × ℝ → V × ℝ) (y : E) : ℝ :=
  (W (ch.φ y)).2 * detP (vA ch b y) + (ch.φ y).2 * fderiv ℝ detP (vA ch b y) (vB ch W b y)

/-- The Hessian density of the volume `v_{UW} = ∂_r∂_s|₀ v_{(Id+rU+sW)∘φ}`. -/
def vmix (U W : V × ℝ → V × ℝ) (y : E) : ℝ :=
  (U (ch.φ y)).2 * fderiv ℝ detP (vA ch b y) (vB ch W b y) +
    (W (ch.φ y)).2 * fderiv ℝ detP (vA ch b y) (vB ch U b y) +
    (ch.φ y).2 * fderiv ℝ (fderiv ℝ detP) (vA ch b y) (vB ch U b y) (vB ch W b y)

variable {ch b}

@[simp] lemma gdens_zero_eq (W : V × ℝ → V × ℝ) (y : E) : gdens ch W b 0 y = gdens0 ch b y := by
  simp [gdens, gdens0]

@[simp] lemma gdensDeriv_zero_eq (W : V × ℝ → V × ℝ) (y : E) :
    gdensDeriv ch W b 0 y = gdot ch b W y := by
  simp [gdensDeriv, gdot]

@[simp] lemma pdensDeriv_zero_eq (W : V × ℝ → V × ℝ) (y : E) :
    pdensDeriv ch W b 0 y = pdot ch b W y := by
  simp [pdensDeriv, pdot]

@[simp] lemma gdensDeriv2_zero_eq (W : V × ℝ → V × ℝ) (y : E) :
    gdensDeriv2 ch W b 0 y = gmix ch b W W y := by
  simp [gdensDeriv2, gmix]

/-- At `s = 0` the second derivative density of `|G_s|` (the second derivative of |G|) is `b(W,W)`. -/
lemma pdens2_zero_eq (W : V × ℝ → V × ℝ) (y : E) : pdens2 ch W b 0 y = hdensP ch b W W y := by
  simp only [pdens2, hdensP, gdens_zero_eq, gdensDeriv_zero_eq, gdensDeriv2_zero_eq, rip_self]
  ring

@[simp] lemma vdensDeriv_zero_eq (W : V × ℝ → V × ℝ) (y : E) :
    vdensDeriv ch W b 0 y = vdot ch b W y := by
  simp [vdensDeriv, vdot]

lemma vdensDeriv2_zero_eq (W : V × ℝ → V × ℝ) (y : E) :
    vdensDeriv2 ch W b 0 y = vmix ch b W W y := by
  simp only [vdensDeriv2, vmix, zero_smul, add_zero, zero_mul]
  ring

/-- Sanity check of the projected form of `b`: `b(U,W) = ⟨Π_GĠ_U, Π_GĠ_W⟩/|G| + ⟨Ĝ, G_{UW}⟩` with
`Π_G X = X − ⟨Ĝ,X⟩Ĝ`, `Ĝ = G/|G|` (the second derivative of |G|). -/
lemma hdensP_eq_proj (U W : V × ℝ → V × ℝ) (y : E) (h0 : gdens0 ch b y ≠ 0) :
    hdensP ch b U W y =
      rip (gdot ch b U y - (rip (gdens0 ch b y) (gdot ch b U y) / ‖gdens0 ch b y‖ ^ 2 : ℝ) •
          gdens0 ch b y)
        (gdot ch b W y - (rip (gdens0 ch b y) (gdot ch b W y) / ‖gdens0 ch b y‖ ^ 2 : ℝ) •
          gdens0 ch b y) / ‖gdens0 ch b y‖ +
      rip (gdens0 ch b y) (gmix ch b U W y) / ‖gdens0 ch b y‖ := by
  have hp : 0 < ‖gdens0 ch b y‖ := norm_pos_iff.mpr h0
  simp only [hdensP, rip_sub_left, rip_sub_right, rip_rsmul_left, rip_rsmul_right, rip_self,
    rip_comm (gdot ch b U y) (gdens0 ch b y)]
  field_simp
  ring

end Densities

/-! ### Linearity, symmetry, continuity -/

section Linearity

variable {ch : C2Chart E S} {b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E}

/-- The second derivative of the determinant is symmetric. -/
lemma fderiv2_detP_symm {k : ℕ} (A B C : Fin k → Fin k → ℝ) :
    fderiv ℝ (fderiv ℝ detP) A B C = fderiv ℝ (fderiv ℝ detP) A C B :=
  ((contDiff_detP (k := k) (n := ⊤)).contDiffAt.isSymmSndFDerivAt (by simp)) B C

lemma gB_add {U W : V × ℝ → V × ℝ} {y : E} (hU : DifferentiableAt ℝ (U ∘ ch.φ) y)
    (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) (a : Fin 𝔪) :
    gB ch (U + W) b a y = gB ch U b a y + gB ch W b a y := by
  have hd : fderiv ℝ ((U + W) ∘ ch.φ) y = fderiv ℝ (U ∘ ch.φ) y + fderiv ℝ (W ∘ ch.φ) y :=
    fderiv_add hU hW
  ext r col
  simp only [gB, Pi.add_apply]
  cases r using Fin.cases <;> cases col using Fin.cases <;>
    simp [coordMat, hd, smul_add, rip_add_left, rip_add_right] <;> ring

lemma gB_smul {W : V × ℝ → V × ℝ} {y : E} (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) (k : ℝ)
    (a : Fin 𝔪) : gB ch (k • W) b a y = k • gB ch W b a y := by
  have hd : fderiv ℝ ((k • W) ∘ ch.φ) y = k • fderiv ℝ (W ∘ ch.φ) y :=
    fderiv_const_smul hW k
  ext r col
  simp only [gB, Pi.smul_apply, smul_eq_mul]
  cases r using Fin.cases <;> cases col using Fin.cases <;>
    simp [coordMat, hd, smul_comm (I : ℂ) k, rip_rsmul_left, rip_rsmul_right]

lemma vB_add {U W : V × ℝ → V × ℝ} {y : E} (hU : DifferentiableAt ℝ (U ∘ ch.φ) y)
    (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) : vB ch (U + W) b y = vB ch U b y + vB ch W b y := by
  have hd : fderiv ℝ ((U + W) ∘ ch.φ) y = fderiv ℝ (U ∘ ch.φ) y + fderiv ℝ (W ∘ ch.φ) y :=
    fderiv_add hU hW
  ext k j
  simp [vB, hd, rip_add_right]

lemma vB_smul {W : V × ℝ → V × ℝ} {y : E} (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) (k : ℝ) :
    vB ch (k • W) b y = k • vB ch W b y := by
  have hd : fderiv ℝ ((k • W) ∘ ch.φ) y = k • fderiv ℝ (W ∘ ch.φ) y :=
    fderiv_const_smul hW k
  ext i j
  simp [vB, hd, rip_rsmul_right]

lemma gdot_add {U W : V × ℝ → V × ℝ} {y : E} (hU : DifferentiableAt ℝ (U ∘ ch.φ) y)
    (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) :
    gdot ch b (U + W) y = gdot ch b U y + gdot ch b W y := by
  simp only [gdot, gB_add hU hW, map_add, neg_add, add_smul, Finset.sum_add_distrib]

lemma gdot_smul {W : V × ℝ → V × ℝ} {y : E} (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) (k : ℝ) :
    gdot ch b (k • W) y = k • gdot ch b W y := by
  simp only [gdot, gB_smul hW, map_smul, smul_eq_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1; ring

lemma gmix_add_left {U U' W : V × ℝ → V × ℝ} {y : E} (hU : DifferentiableAt ℝ (U ∘ ch.φ) y)
    (hU' : DifferentiableAt ℝ (U' ∘ ch.φ) y) :
    gmix ch b (U + U') W y = gmix ch b U W y + gmix ch b U' W y := by
  simp only [gmix, gB_add hU hU', map_add, add_apply, neg_add, add_smul,
    Finset.sum_add_distrib]

lemma gmix_smul_left {U W : V × ℝ → V × ℝ} {y : E} (hU : DifferentiableAt ℝ (U ∘ ch.φ) y)
    (k : ℝ) : gmix ch b (k • U) W y = k • gmix ch b U W y := by
  simp only [gmix, gB_smul hU, map_smul, smul_apply, smul_eq_mul,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1; ring

lemma gmix_comm (U W : V × ℝ → V × ℝ) (y : E) : gmix ch b U W y = gmix ch b W U y := by
  simp only [gmix, fderiv2_detP_symm (gA ch b _ y) (gB ch U b _ y)]

lemma hdensP_comm (U W : V × ℝ → V × ℝ) (y : E) : hdensP ch b U W y = hdensP ch b W U y := by
  simp only [hdensP, gmix_comm U W, rip_comm (gdot ch b U y)]
  ring

lemma hdensP_add_left {U U' W : V × ℝ → V × ℝ} {y : E} (hU : DifferentiableAt ℝ (U ∘ ch.φ) y)
    (hU' : DifferentiableAt ℝ (U' ∘ ch.φ) y) :
    hdensP ch b (U + U') W y = hdensP ch b U W y + hdensP ch b U' W y := by
  simp only [hdensP, gdot_add hU hU', gmix_add_left hU hU', rip_add_left, rip_add_right]
  ring

lemma hdensP_smul_left {U W : V × ℝ → V × ℝ} {y : E} (hU : DifferentiableAt ℝ (U ∘ ch.φ) y)
    (k : ℝ) : hdensP ch b (k • U) W y = k * hdensP ch b U W y := by
  simp only [hdensP, gdot_smul hU, gmix_smul_left hU, rip_rsmul_left, rip_rsmul_right]
  ring

lemma pdot_add {U W : V × ℝ → V × ℝ} {y : E} (hU : DifferentiableAt ℝ (U ∘ ch.φ) y)
    (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) :
    pdot ch b (U + W) y = pdot ch b U y + pdot ch b W y := by
  simp only [pdot, gdot_add hU hW, rip_add_right, add_div]

lemma pdot_smul {W : V × ℝ → V × ℝ} {y : E} (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) (k : ℝ) :
    pdot ch b (k • W) y = k * pdot ch b W y := by
  simp only [pdot, gdot_smul hW, rip_rsmul_right, mul_div_assoc]

lemma vdot_add {U W : V × ℝ → V × ℝ} {y : E} (hU : DifferentiableAt ℝ (U ∘ ch.φ) y)
    (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) :
    vdot ch b (U + W) y = vdot ch b U y + vdot ch b W y := by
  simp only [vdot, vB_add hU hW, map_add, Pi.add_apply, Prod.snd_add]
  ring

lemma vdot_smul {W : V × ℝ → V × ℝ} {y : E} (hW : DifferentiableAt ℝ (W ∘ ch.φ) y) (k : ℝ) :
    vdot ch b (k • W) y = k * vdot ch b W y := by
  simp only [vdot, vB_smul hW, map_smul, Pi.smul_apply, Prod.smul_snd, smul_eq_mul]
  ring

lemma vmix_comm (U W : V × ℝ → V × ℝ) (y : E) : vmix ch b U W y = vmix ch b W U y := by
  simp only [vmix, fderiv2_detP_symm (vA ch b y) (vB ch U b y)]
  ring

lemma vmix_add_left {U U' W : V × ℝ → V × ℝ} {y : E} (hU : DifferentiableAt ℝ (U ∘ ch.φ) y)
    (hU' : DifferentiableAt ℝ (U' ∘ ch.φ) y) :
    vmix ch b (U + U') W y = vmix ch b U W y + vmix ch b U' W y := by
  simp only [vmix, vB_add hU hU', map_add, add_apply, Pi.add_apply,
    Prod.snd_add]
  ring

lemma vmix_smul_left {U W : V × ℝ → V × ℝ} {y : E} (hU : DifferentiableAt ℝ (U ∘ ch.φ) y)
    (k : ℝ) : vmix ch b (k • U) W y = k * vmix ch b U W y := by
  simp only [vmix, vB_smul hU, map_smul, smul_apply, Pi.smul_apply,
    Prod.smul_snd, smul_eq_mul]
  ring

end Linearity

/-! ### Continuity and pointwise bounds -/

section Bounds

variable {ch : C2Chart E S} (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

lemma continuousOn_gdens0 : ContinuousOn (gdens0 ch b) ch.U :=
  continuousOn_finsetSum _ fun a _ =>
    ((contDiff_detP (n := 0)).continuous.comp_continuousOn (continuousOn_gA b a)).neg.smul
      continuousOn_const

lemma continuousOn_gdot {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    ContinuousOn (gdot ch b W) ch.U := by
  have hD : Continuous (fderiv ℝ (detP (k := 𝔪 + 1))) :=
    (contDiff_detP (n := 1)).continuous_fderiv (by norm_num)
  exact continuousOn_finsetSum _ fun a _ =>
    ((hD.comp_continuousOn (continuousOn_gA b a)).clm_apply (continuousOn_gB b hW a)).neg.smul
      continuousOn_const

lemma continuousOn_gmix {U W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) :
    ContinuousOn (gmix ch b U W) ch.U := by
  have hDD : Continuous (fderiv ℝ (fderiv ℝ (detP (k := 𝔪 + 1)))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  exact continuousOn_finsetSum _ fun a _ =>
    (((hDD.comp_continuousOn (continuousOn_gA b a)).clm_apply (continuousOn_gB b hU a)).clm_apply
      (continuousOn_gB b hW a)).neg.smul continuousOn_const

lemma continuousOn_vdot {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    ContinuousOn (vdot ch b W) ch.U := by
  have hφ : ContinuousOn ch.φ ch.U := ch.contDiff.continuousOn
  have hWφ : ContinuousOn (fun y => W (ch.φ y)) ch.U := hW.continuous.comp_continuousOn hφ
  have hD : Continuous (fderiv ℝ (detP (k := 𝔪))) :=
    (contDiff_detP (n := 1)).continuous_fderiv (by norm_num)
  exact (hWφ.snd.mul ((contDiff_detP (n := 0)).continuous.comp_continuousOn
    (continuousOn_vA b))).add (hφ.snd.mul ((hD.comp_continuousOn (continuousOn_vA b)).clm_apply
      (continuousOn_vB b hW)))

lemma continuousOn_vmix {U W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) :
    ContinuousOn (vmix ch b U W) ch.U := by
  have hφ : ContinuousOn ch.φ ch.U := ch.contDiff.continuousOn
  have hUφ : ContinuousOn (fun y => U (ch.φ y)) ch.U := hU.continuous.comp_continuousOn hφ
  have hWφ : ContinuousOn (fun y => W (ch.φ y)) ch.U := hW.continuous.comp_continuousOn hφ
  have hD : Continuous (fderiv ℝ (detP (k := 𝔪))) :=
    (contDiff_detP (n := 1)).continuous_fderiv (by norm_num)
  have hDD : Continuous (fderiv ℝ (fderiv ℝ (detP (k := 𝔪)))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hA := continuousOn_vA (ch := ch) b
  exact ((hUφ.snd.mul ((hD.comp_continuousOn hA).clm_apply (continuousOn_vB b hW))).add
    (hWφ.snd.mul ((hD.comp_continuousOn hA).clm_apply (continuousOn_vB b hU)))).add
    (hφ.snd.mul (((hDD.comp_continuousOn hA).clm_apply (continuousOn_vB b hU)).clm_apply
      (continuousOn_vB b hW)))

/-- The `C¹` jet size `|W| + |DW|` of a field at a point. -/
def jetNorm (W : V × ℝ → V × ℝ) (p : V × ℝ) : ℝ := ‖W p‖ + ‖fderiv ℝ W p‖

lemma jetNorm_nonneg (W : V × ℝ → V × ℝ) (p : V × ℝ) : 0 ≤ jetNorm W p := by
  unfold jetNorm; positivity

/-- The chart factor `β(y) = 1 + |Dφ(y)| Σ_j |b_j|`. -/
def chartBeta (ch : C2Chart E S) (y : E) : ℝ := 1 + ‖fderiv ℝ ch.φ y‖ * ∑ j, ‖b j‖

lemma one_le_chartBeta (y : E) : 1 ≤ chartBeta b ch y := by
  unfold chartBeta
  have : 0 ≤ ‖fderiv ℝ ch.φ y‖ * ∑ j, ‖b j‖ :=
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (Finset.sum_nonneg fun j _ => norm_nonneg _)
  linarith

lemma continuousOn_chartBeta : ContinuousOn (chartBeta b ch) ch.U :=
  continuousOn_const.add
    ((ch.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen (by norm_num)).norm.mul continuousOn_const)

lemma norm_fderiv_comp_basis_le {W : V × ℝ → V × ℝ} {y : E} (hW : DifferentiableAt ℝ W (ch.φ y))
    (hφ : DifferentiableAt ℝ ch.φ y) (j : Fin 𝔪) :
    ‖fderiv ℝ (W ∘ ch.φ) y (b j)‖ ≤ chartBeta b ch y * jetNorm W (ch.φ y) := by
  rw [fderiv_comp y hW hφ, ContinuousLinearMap.comp_apply]
  have h1 := (fderiv ℝ W (ch.φ y)).le_opNorm (fderiv ℝ ch.φ y (b j))
  have h2 := (fderiv ℝ ch.φ y).le_opNorm (b j)
  have h3 : ‖b j‖ ≤ ∑ j, ‖b j‖ :=
    Finset.single_le_sum (f := fun j => ‖b j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ j)
  have hW0 := norm_nonneg (fderiv ℝ W (ch.φ y))
  have hφ0 := norm_nonneg (fderiv ℝ ch.φ y)
  have hb0 := norm_nonneg (b j)
  unfold chartBeta jetNorm
  calc ‖fderiv ℝ W (ch.φ y) (fderiv ℝ ch.φ y (b j))‖
      ≤ ‖fderiv ℝ W (ch.φ y)‖ * (‖fderiv ℝ ch.φ y‖ * ∑ j, ‖b j‖) := by
        refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) hW0)
        exact mul_le_mul_of_nonneg_left h3 hφ0
    _ ≤ (1 + ‖fderiv ℝ ch.φ y‖ * ∑ j, ‖b j‖) * (‖W (ch.φ y)‖ + ‖fderiv ℝ W (ch.φ y)‖) := by
        have : 0 ≤ ‖fderiv ℝ ch.φ y‖ * ∑ j, ‖b j‖ :=
          mul_nonneg hφ0 (Finset.sum_nonneg fun j _ => norm_nonneg _)
        nlinarith [norm_nonneg (W (ch.φ y))]

lemma norm_eV (a : Fin 𝔪) : ‖(eV a : V)‖ = 1 := eV.orthonormal.1 a

lemma norm_gB_le {W : V × ℝ → V × ℝ} {y : E} (hW : DifferentiableAt ℝ W (ch.φ y))
    (hφ : DifferentiableAt ℝ ch.φ y) (a : Fin 𝔪) :
    ‖gB ch W b a y‖ ≤ chartBeta b ch y * jetNorm W (ch.φ y) := by
  have hβ := one_le_chartBeta b (ch := ch) y
  have hj := jetNorm_nonneg W (ch.φ y)
  have hz : ‖(W (ch.φ y)).1‖ ≤ chartBeta b ch y * jetNorm W (ch.φ y) := by
    have : ‖(W (ch.φ y)).1‖ ≤ jetNorm W (ch.φ y) :=
      (norm_fst_le _).trans (le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg _))
    nlinarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun r => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun col => ?_
  rw [Real.norm_eq_abs]
  have hv := norm_fderiv_comp_basis_le b hW hφ
  cases r using Fin.cases with
  | zero =>
    cases col using Fin.cases with
    | zero =>
      simp only [gB, coordMat_zero, Matrix.cons_val_zero, abs_neg]
      refine (abs_rip_le _ _).trans ?_
      rw [norm_eV, mul_one, norm_smul, norm_I, one_mul]
      exact hz
    | succ j =>
      simp only [gB, coordMat_zero, Matrix.cons_val_succ]
      rw [← Real.norm_eq_abs]
      exact (norm_snd_le _).trans (hv j)
  | succ k =>
    cases col using Fin.cases with
    | zero =>
      simp only [gB, coordMat_succ, Matrix.cons_val_zero, rip_zero_right, abs_zero]
      positivity
    | succ j =>
      simp only [gB, coordMat_succ, Matrix.cons_val_succ]
      refine (abs_rip_le _ _).trans ?_
      rw [norm_eV, one_mul]
      exact (norm_fst_le _).trans (hv j)

lemma norm_vB_le {W : V × ℝ → V × ℝ} {y : E} (hW : DifferentiableAt ℝ W (ch.φ y))
    (hφ : DifferentiableAt ℝ ch.φ y) :
    ‖vB ch W b y‖ ≤ chartBeta b ch y * jetNorm W (ch.φ y) := by
  have hβ := one_le_chartBeta b (ch := ch) y
  have hj := jetNorm_nonneg W (ch.φ y)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Real.norm_eq_abs]
  simp only [vB]
  refine (abs_rip_le _ _).trans ?_
  rw [norm_eV, one_mul]
  exact (norm_fst_le _).trans (norm_fderiv_comp_basis_le b hW hφ j)

lemma norm_sum_smul_eV_le (x : Fin 𝔪 → ℝ) : ‖∑ a, x a • (eV a : V)‖ ≤ ∑ a, |x a| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, norm_eV, mul_one, Real.norm_eq_abs]

lemma norm_gdot_le {W : V × ℝ → V × ℝ} {y : E} (hW : DifferentiableAt ℝ W (ch.φ y))
    (hφ : DifferentiableAt ℝ ch.φ y) :
    ‖gdot ch b W y‖ ≤
      (∑ a, ‖fderiv ℝ detP (gA ch b a y)‖) * (chartBeta b ch y * jetNorm W (ch.φ y)) := by
  refine (norm_sum_smul_eV_le _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_neg, ← Real.norm_eq_abs]
  exact ((fderiv ℝ detP (gA ch b a y)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_gB_le b hW hφ a) (ContinuousLinearMap.opNorm_nonneg _))

lemma norm_gmix_le {U W : V × ℝ → V × ℝ} {y : E} (hU : DifferentiableAt ℝ U (ch.φ y))
    (hW : DifferentiableAt ℝ W (ch.φ y)) (hφ : DifferentiableAt ℝ ch.φ y) :
    ‖gmix ch b U W y‖ ≤ (∑ a, ‖fderiv ℝ (fderiv ℝ detP) (gA ch b a y)‖) *
      (chartBeta b ch y * jetNorm U (ch.φ y)) * (chartBeta b ch y * jetNorm W (ch.φ y)) := by
  refine (norm_sum_smul_eV_le _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_neg, ← Real.norm_eq_abs]
  refine ((fderiv ℝ (fderiv ℝ detP) (gA ch b a y)).le_opNorm₂ _ _).trans ?_
  have h1 := norm_gB_le b hU hφ a
  have h2 := norm_gB_le b hW hφ a
  have h0 := ContinuousLinearMap.opNorm_nonneg (fderiv ℝ (fderiv ℝ detP) (gA ch b a y))
  have hβ : 0 ≤ chartBeta b ch y := by linarith [one_le_chartBeta b (ch := ch) y]
  have hjU := jetNorm_nonneg U (ch.φ y)
  gcongr

lemma abs_vdot_le {W : V × ℝ → V × ℝ} {y : E} (hW : DifferentiableAt ℝ W (ch.φ y))
    (hφ : DifferentiableAt ℝ ch.φ y) :
    |vdot ch b W y| ≤ |detP (vA ch b y)| * jetNorm W (ch.φ y) +
      |(ch.φ y).2| * ‖fderiv ℝ detP (vA ch b y)‖ * (chartBeta b ch y * jetNorm W (ch.φ y)) := by
  have hWt : |(W (ch.φ y)).2| ≤ jetNorm W (ch.φ y) := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le _).trans (le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg _))
  have hB := norm_vB_le b hW hφ
  have hD : |fderiv ℝ detP (vA ch b y) (vB ch W b y)| ≤
      ‖fderiv ℝ detP (vA ch b y)‖ * (chartBeta b ch y * jetNorm W (ch.φ y)) := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ detP (vA ch b y)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hB (ContinuousLinearMap.opNorm_nonneg _))
  unfold vdot
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_comm |(W (ch.φ y)).2|, mul_assoc |(ch.φ y).2|]
  gcongr

lemma abs_vmix_le {U W : V × ℝ → V × ℝ} {y : E} (hU : DifferentiableAt ℝ U (ch.φ y))
    (hW : DifferentiableAt ℝ W (ch.φ y)) (hφ : DifferentiableAt ℝ ch.φ y) :
    |vmix ch b U W y| ≤
      2 * ‖fderiv ℝ detP (vA ch b y)‖ * chartBeta b ch y * jetNorm U (ch.φ y) *
          jetNorm W (ch.φ y) +
        |(ch.φ y).2| * ‖fderiv ℝ (fderiv ℝ detP) (vA ch b y)‖ *
          (chartBeta b ch y * jetNorm U (ch.φ y)) * (chartBeta b ch y * jetNorm W (ch.φ y)) := by
  have ht : ∀ X : V × ℝ → V × ℝ, |(X (ch.φ y)).2| ≤ jetNorm X (ch.φ y) := fun X => by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le _).trans (le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg _))
  have hBU := norm_vB_le b hU hφ
  have hBW := norm_vB_le b hW hφ
  have hD1 : ∀ X : V × ℝ → V × ℝ, ‖vB ch X b y‖ ≤ chartBeta b ch y * jetNorm X (ch.φ y) →
      |fderiv ℝ detP (vA ch b y) (vB ch X b y)| ≤
        ‖fderiv ℝ detP (vA ch b y)‖ * (chartBeta b ch y * jetNorm X (ch.φ y)) := fun X hX => by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ detP (vA ch b y)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hX (ContinuousLinearMap.opNorm_nonneg _))
  have hD2 : |fderiv ℝ (fderiv ℝ detP) (vA ch b y) (vB ch U b y) (vB ch W b y)| ≤
      ‖fderiv ℝ (fderiv ℝ detP) (vA ch b y)‖ * (chartBeta b ch y * jetNorm U (ch.φ y)) *
        (chartBeta b ch y * jetNorm W (ch.φ y)) := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (fderiv ℝ detP) (vA ch b y)).le_opNorm₂ _ _).trans ?_
    have h0 := ContinuousLinearMap.opNorm_nonneg (fderiv ℝ (fderiv ℝ detP) (vA ch b y))
    have hβ : 0 ≤ chartBeta b ch y := by linarith [one_le_chartBeta b (ch := ch) y]
    have hjU := jetNorm_nonneg U (ch.φ y)
    gcongr
  have e1 := hD1 W hBW
  have e2 := hD1 U hBU
  have hUt := ht U
  have hWt := ht W
  have hd0 := ContinuousLinearMap.opNorm_nonneg (fderiv ℝ detP (vA ch b y))
  have hβ := one_le_chartBeta b (ch := ch) y
  have hjU := jetNorm_nonneg U (ch.φ y)
  have hjW := jetNorm_nonneg W (ch.φ y)
  unfold vmix
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, mul_assoc |(ch.φ y).2|]
  have k1 : |(U (ch.φ y)).2| * |fderiv ℝ detP (vA ch b y) (vB ch W b y)| ≤
      jetNorm U (ch.φ y) * (‖fderiv ℝ detP (vA ch b y)‖ * (chartBeta b ch y * jetNorm W (ch.φ y))) :=
    mul_le_mul hUt e1 (abs_nonneg _) hjU
  have k2 : |(W (ch.φ y)).2| * |fderiv ℝ detP (vA ch b y) (vB ch U b y)| ≤
      jetNorm W (ch.φ y) * (‖fderiv ℝ detP (vA ch b y)‖ * (chartBeta b ch y * jetNorm U (ch.φ y))) :=
    mul_le_mul hWt e2 (abs_nonneg _) hjW
  have k3 := mul_le_mul_of_nonneg_left hD2 (abs_nonneg (ch.φ y).2)
  nlinarith [k1, k2, k3]

omit [FiniteDimensional ℂ V] in
lemma exists_nonneg_bound {K : Set E} (hKc : IsCompact K) {F : Type*} [SeminormedAddCommGroup F]
    {f : E → F} (hf : ContinuousOn f K) : ∃ B, 0 ≤ B ∧ ∀ y ∈ K, ‖f y‖ ≤ B := by
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hf
  exact ⟨max B 0, le_max_right _ _, fun y hy => (hB y hy).trans (le_max_left _ _)⟩

/-- Uniform bounds of the densities on a compact part `K` of a chart:
`|Ġ_W| ≤ C|W|_{C¹}`, `|G_{UW}| ≤ C|U|_{C¹}|W|_{C¹}`, `|v̇_W| ≤ C|W|_{C¹}`, `|v_{UW}| ≤ C|U|_{C¹}|W|_{C¹}`
(the cofactor bounds), the `C¹` sizes taken at the point `φ(y)`. -/
lemma exists_chart_bound {K : Set E} (hKc : IsCompact K) (hKU : K ⊆ ch.U) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ K, ∀ U W : V × ℝ → V × ℝ, DifferentiableAt ℝ U (ch.φ y) →
      DifferentiableAt ℝ W (ch.φ y) →
      ‖gdot ch b W y‖ ≤ C * jetNorm W (ch.φ y) ∧
      ‖gmix ch b U W y‖ ≤ C * (jetNorm U (ch.φ y) * jetNorm W (ch.φ y)) ∧
      |vdot ch b W y| ≤ C * jetNorm W (ch.φ y) ∧
      |vmix ch b U W y| ≤ C * (jetNorm U (ch.φ y) * jetNorm W (ch.φ y)) := by
  have hφ : ContinuousOn ch.φ ch.U := ch.contDiff.continuousOn
  have hD1 : Continuous (fderiv ℝ (detP (k := 𝔪 + 1))) :=
    (contDiff_detP (n := 1)).continuous_fderiv (by norm_num)
  have hD2 := ((contDiff_detP (k := 𝔪 + 1) (n := 2)).fderiv_right (m := 1)
    (by norm_num)).continuous_fderiv (by norm_num)
  have hE1 : Continuous (fderiv ℝ (detP (k := 𝔪))) :=
    (contDiff_detP (n := 1)).continuous_fderiv (by norm_num)
  have hE2 := ((contDiff_detP (k := 𝔪) (n := 2)).fderiv_right (m := 1)
    (by norm_num)).continuous_fderiv (by norm_num)
  obtain ⟨A1, hA1, hB1⟩ := exists_nonneg_bound hKc (f := fun y =>
    ∑ a, ‖fderiv ℝ detP (gA ch b a y)‖)
    ((continuousOn_finsetSum _ fun a _ =>
      (hD1.comp_continuousOn (continuousOn_gA b a)).norm).mono hKU)
  obtain ⟨A2, hA2, hB2⟩ := exists_nonneg_bound hKc (f := fun y =>
    ∑ a, ‖fderiv ℝ (fderiv ℝ detP) (gA ch b a y)‖)
    ((continuousOn_finsetSum _ fun a _ =>
      (hD2.comp_continuousOn (continuousOn_gA b a)).norm).mono hKU)
  obtain ⟨Aβ, hAβ, hBβ⟩ := exists_nonneg_bound hKc ((continuousOn_chartBeta b).mono hKU)
  obtain ⟨Av0, hAv0, hBv0⟩ := exists_nonneg_bound hKc (f := fun y => detP (vA ch b y))
    (((contDiff_detP (n := 0)).continuous.comp_continuousOn (continuousOn_vA b)).mono hKU)
  obtain ⟨Av1, hAv1, hBv1⟩ := exists_nonneg_bound hKc
    (f := fun y => fderiv ℝ detP (vA ch b y)) ((hE1.comp_continuousOn (continuousOn_vA b)).mono hKU)
  obtain ⟨Av2, hAv2, hBv2⟩ := exists_nonneg_bound hKc
    ((hE2.comp_continuousOn (continuousOn_vA b)).norm.mono hKU)
  obtain ⟨At, hAt, hBt⟩ := exists_nonneg_bound hKc (f := fun y => (ch.φ y).2) (hφ.snd.mono hKU)
  refine ⟨A1 * Aβ + A2 * Aβ ^ 2 + Av0 + At * Av1 * Aβ + 2 * Av1 * Aβ + At * Av2 * Aβ ^ 2,
    by positivity, fun y hy U W hU hW => ?_⟩
  have hφy : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds (hKU hy))).differentiableAt (by norm_num)
  have hjU := jetNorm_nonneg U (ch.φ y)
  have hjW := jetNorm_nonneg W (ch.φ y)
  have hβ1 := one_le_chartBeta b (ch := ch) y
  have hβ0 : 0 ≤ chartBeta b ch y := by linarith
  have e1 : ∑ a, ‖fderiv ℝ detP (gA ch b a y)‖ ≤ A1 :=
    (Real.le_norm_self _).trans (hB1 y hy)
  have e2 : ∑ a, ‖fderiv ℝ (fderiv ℝ detP) (gA ch b a y)‖ ≤ A2 :=
    (Real.le_norm_self _).trans (hB2 y hy)
  have eβ : chartBeta b ch y ≤ Aβ := (Real.le_norm_self _).trans (hBβ y hy)
  have ev0 : |detP (vA ch b y)| ≤ Av0 := (Real.norm_eq_abs _ ▸ hBv0 y hy)
  have ev1 : ‖fderiv ℝ detP (vA ch b y)‖ ≤ Av1 := hBv1 y hy
  have ev2 : ‖fderiv ℝ (fderiv ℝ detP) (vA ch b y)‖ ≤ Av2 := (Real.le_norm_self _).trans (hBv2 y hy)
  have et : |(ch.φ y).2| ≤ At := (Real.norm_eq_abs _ ▸ hBt y hy)
  have hn1 := ContinuousLinearMap.opNorm_nonneg (fderiv ℝ detP (vA ch b y))
  have hn2 := ContinuousLinearMap.opNorm_nonneg (fderiv ℝ (fderiv ℝ detP) (vA ch b y))
  have hbb : chartBeta b ch y ^ 2 ≤ Aβ ^ 2 := pow_le_pow_left₀ hβ0 eβ 2
  have p1 : 0 ≤ A1 * Aβ := mul_nonneg hA1 hAβ
  have p2 : 0 ≤ A2 * Aβ ^ 2 := by positivity
  have p3 : 0 ≤ At * Av1 * Aβ := by positivity
  have p4 : 0 ≤ 2 * Av1 * Aβ := by positivity
  have p5 : 0 ≤ At * Av2 * Aβ ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (norm_gdot_le b hW hφy).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hjW
    have := mul_le_mul e1 eβ hβ0 hA1
    linarith
  · refine (norm_gmix_le b hU hW hφy).trans ?_
    have hk : (∑ a, ‖fderiv ℝ (fderiv ℝ detP) (gA ch b a y)‖) * chartBeta b ch y ^ 2 ≤
        A2 * Aβ ^ 2 := mul_le_mul e2 hbb (by positivity) hA2
    calc _ = (∑ a, ‖fderiv ℝ (fderiv ℝ detP) (gA ch b a y)‖) * chartBeta b ch y ^ 2 *
          (jetNorm U (ch.φ y) * jetNorm W (ch.φ y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hjU hjW)
  · refine (abs_vdot_le b hW hφy).trans ?_
    have k1 : |(ch.φ y).2| * ‖fderiv ℝ detP (vA ch b y)‖ ≤ At * Av1 := mul_le_mul et ev1 hn1 hAt
    have k2 := mul_le_mul k1 eβ hβ0 (mul_nonneg hAt hAv1)
    calc _ = (|detP (vA ch b y)| + |(ch.φ y).2| * ‖fderiv ℝ detP (vA ch b y)‖ *
          chartBeta b ch y) * jetNorm W (ch.φ y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hjW
  · refine (abs_vmix_le b hU hW hφy).trans ?_
    have k1 := mul_le_mul ev1 eβ hβ0 hAv1
    have k2 : |(ch.φ y).2| * ‖fderiv ℝ (fderiv ℝ detP) (vA ch b y)‖ ≤ At * Av2 :=
      mul_le_mul et ev2 hn2 hAt
    have k3 := mul_le_mul k2 hbb (by positivity) (mul_nonneg hAt hAv2)
    calc _ = (2 * (‖fderiv ℝ detP (vA ch b y)‖ * chartBeta b ch y) +
          |(ch.φ y).2| * ‖fderiv ℝ (fderiv ℝ detP) (vA ch b y)‖ * chartBeta b ch y ^ 2) *
          (jetNorm U (ch.φ y) * jetNorm W (ch.φ y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hjU hjW)

/-- `|b(U,W)| ≤ |G_{UW}| + |Ġ_U||Ġ_W|/|G|`. -/
lemma abs_hdensP_le (U W : V × ℝ → V × ℝ) (y : E) :
    |hdensP ch b U W y| ≤ ‖gmix ch b U W y‖ + 2 * (‖gdot ch b U y‖ * ‖gdot ch b W y‖) /
      ‖gdens0 ch b y‖ := by
  set G := gdens0 ch b y
  set A := gdot ch b U y
  set B := gdot ch b W y
  set M := gmix ch b U W y
  rcases eq_or_ne G 0 with h | h
  · have : hdensP ch b U W y = 0 := by simp [hdensP, G] at h ⊢; simp [h]
    rw [this, abs_zero]; positivity
  have hp : 0 < ‖G‖ := norm_pos_iff.mpr h
  have c1 : |rip G M| ≤ ‖G‖ * ‖M‖ := abs_rip_le _ _
  have c2 : |rip A B| ≤ ‖A‖ * ‖B‖ := abs_rip_le _ _
  have c3 : |rip G A| ≤ ‖G‖ * ‖A‖ := abs_rip_le _ _
  have c4 : |rip G B| ≤ ‖G‖ * ‖B‖ := abs_rip_le _ _
  have e : hdensP ch b U W y = rip A B / ‖G‖ + rip G M / ‖G‖ - rip G A * rip G B / ‖G‖ ^ 3 := by
    simp only [hdensP, G, A, B, M]; ring
  rw [e]
  have h1 : |rip G M / ‖G‖| ≤ ‖M‖ := by
    rw [abs_div, abs_norm, div_le_iff₀ hp]; linarith
  have h2 : |rip A B / ‖G‖| ≤ ‖A‖ * ‖B‖ / ‖G‖ := by
    rw [abs_div, abs_norm]; exact div_le_div_of_nonneg_right c2 hp.le
  have h3 : |rip G A * rip G B / ‖G‖ ^ 3| ≤ ‖A‖ * ‖B‖ / ‖G‖ := by
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hp 3), div_le_div_iff₀ (pow_pos hp 3) hp]
    have := mul_le_mul c3 c4 (abs_nonneg _) (by positivity)
    nlinarith [norm_nonneg A, norm_nonneg B]
  have : 2 * (‖A‖ * ‖B‖) / ‖G‖ = ‖A‖ * ‖B‖ / ‖G‖ + ‖A‖ * ‖B‖ / ‖G‖ := by ring
  rw [this]
  calc |rip A B / ‖G‖ + rip G M / ‖G‖ - rip G A * rip G B / ‖G‖ ^ 3|
      ≤ |rip A B / ‖G‖| + |rip G M / ‖G‖| + |rip G A * rip G B / ‖G‖ ^ 3| := by
        refine (abs_sub _ _).trans ?_
        exact add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by linarith

/-- `|δp[W]| ≤ |Ġ_W|`. -/
lemma abs_pdot_le (W : V × ℝ → V × ℝ) (y : E) : |pdot ch b W y| ≤ ‖gdot ch b W y‖ := by
  unfold pdot
  rcases eq_or_ne (gdens0 ch b y) 0 with h | h
  · simp [h]
  have hp : 0 < ‖gdens0 ch b y‖ := norm_pos_iff.mpr h
  rw [abs_div, abs_norm, div_le_iff₀ hp]
  have := abs_rip_le (gdens0 ch b y) (gdot ch b W y)
  linarith

end Bounds

/-! ### Integration on a compact part of a chart -/

section ChartIntegral

variable [MeasurableSpace E] {μ : Measure E}

omit [FiniteDimensional ℂ V] in
/-- A weight `w`, continuous on the compact `K ⊆ U` and zero on `U \ K`, times a function dominated on
`K` by an integrable function, is integrable on `U`. -/
lemma integrableOn_weight_mul [OpensMeasurableSpace E] {w f g : E → ℝ} {K U : Set E} (hKc : IsCompact K)
    (hUm : MeasurableSet U) (hw : ContinuousOn w K) (hw0 : ∀ y ∈ U, y ∉ K → w y = 0)
    (hf : AEStronglyMeasurable f (μ.restrict K)) (hg : IntegrableOn g K μ)
    (hfg : ∀ y ∈ K, |f y| ≤ g y) : IntegrableOn (fun y => w y * f y) U μ := by
  obtain ⟨Cw, hCw0, hCw⟩ := exists_nonneg_bound hKc hw
  have hKm := hKc.isClosed.measurableSet
  have hK : IntegrableOn (fun y => w y * f y) K μ := by
    refine Integrable.mono' (hg.const_mul Cw) ((hw.aestronglyMeasurable hKm).mul hf) ?_
    filter_upwards [ae_restrict_mem hKm] with y hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (by simpa using hCw y hy) (hfg y hy) (abs_nonneg _) hCw0
  exact hK.of_forall_sdiff_eq_zero hUm fun y hy => by rw [hw0 y hy.1 hy.2, zero_mul]

omit [FiniteDimensional ℂ V] in
/-- The corresponding bound `|∫_U w f| ≤ C_w ∫_K g`. -/
lemma abs_setIntegral_weight_mul_le {w f g : E → ℝ} {K U : Set E} (hKU : K ⊆ U)
    (hUm : MeasurableSet U) {Cw : ℝ} (hCw : ∀ y ∈ K, |w y| ≤ Cw) (hw0 : ∀ y ∈ U, y ∉ K → w y = 0)
    (hg : IntegrableOn g K μ) (hfg : ∀ y ∈ K, |f y| ≤ g y) (hKm : MeasurableSet K) :
    |∫ y in U, w y * f y ∂μ| ≤ Cw * ∫ y in K, g y ∂μ := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hUm hKU
    fun y hy => by rw [hw0 y hy.1 hy.2, zero_mul], ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hg.const_mul Cw) ?_
  filter_upwards [ae_restrict_mem hKm] with y hy
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul (hCw y hy) (hfg y hy) (abs_nonneg _) ((abs_nonneg _).trans (hCw y hy))

end ChartIntegral

/-! ### Measurability of the densities -/

section Measurability

variable {ch : C2Chart E S} (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  [MeasurableSpace E] [OpensMeasurableSpace E] {K : Set E} (hKm : MeasurableSet K) (hKU : K ⊆ ch.U)
  (μ : Measure E)
include hKm hKU

lemma aestronglyMeasurable_pdot {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    AEStronglyMeasurable (pdot ch b W) (μ.restrict K) := by
  have hG := (continuousOn_gdens0 (ch := ch) b).mono hKU
  have hnum : ContinuousOn (fun y => rip (gdens0 ch b y) (gdot ch b W y)) K :=
    ContinuousOn.rip_left hG ((continuousOn_gdot b hW).mono hKU)
  exact ((hnum.aestronglyMeasurable hKm).aemeasurable.div
    ((hG.norm).aestronglyMeasurable hKm).aemeasurable).aestronglyMeasurable

lemma aestronglyMeasurable_hdensP {U W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U)
    (hW : ContDiff ℝ 1 W) : AEStronglyMeasurable (hdensP ch b U W) (μ.restrict K) := by
  have hG := (continuousOn_gdens0 (ch := ch) b).mono hKU
  have hA := (continuousOn_gdot (ch := ch) b hU).mono hKU
  have hB := (continuousOn_gdot (ch := ch) b hW).mono hKU
  have hM := (continuousOn_gmix (ch := ch) b hU hW).mono hKU
  have h1 : ContinuousOn (fun y => rip (gdot ch b U y) (gdot ch b W y) +
      rip (gdens0 ch b y) (gmix ch b U W y)) K :=
    (ContinuousOn.rip_left hA hB).add (ContinuousOn.rip_left hG hM)
  have h2 : ContinuousOn (fun y => rip (gdens0 ch b y) (gdot ch b U y) *
      rip (gdens0 ch b y) (gdot ch b W y)) K :=
    (ContinuousOn.rip_left hG hA).mul (ContinuousOn.rip_left hG hB)
  have hn := (hG.norm).aestronglyMeasurable hKm (μ := μ)
  exact (((h1.aestronglyMeasurable hKm).aemeasurable.div hn.aemeasurable).sub
    ((h2.aestronglyMeasurable hKm).aemeasurable.div (hn.aemeasurable.pow_const 3))).aestronglyMeasurable

end Measurability

/-! ### The integrated forms -/

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c)
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) (N : V × ℝ → V × ℝ)

/-- `Hess_P(U,W) = Σ_ℓ ∫ υ_ℓ b(U,W) dx` (CKL-JS §2, "The forms on `C¹` fields", `∫_Σ b(U,W)`). -/
def hessP (U W : V × ℝ → V × ℝ) : ℝ :=
  ∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * hdensP (c i) b U W y ∂b.addHaar

/-- `Hess_V(U,W) = Σ_ℓ ∫ υ_ℓ ε_ℓ v_{UW} dx` (`∫_Σ b_V(U,W)`). -/
def hessV (U W : V × ℝ → V × ℝ) : ℝ :=
  ∑ i ∈ σ.s, ∫ y in (c i).U,
    (σ.χ i ((c i).φ y) * orientC (c i) N b y) * vmix (c i) b U W y ∂b.addHaar

/-- **`Hess_h(U,W) = ∫_Σ (b(U,W) − h b_V(U,W))`** (CKL-JS §2, definition before the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality); (V2)). -/
def hessF (h : ℝ) (U W : V × ℝ → V × ℝ) : ℝ := σ.hessP b U W - h * σ.hessV b N U W

variable {σ b N}

lemma hessP_comm (U W : V × ℝ → V × ℝ) : σ.hessP b U W = σ.hessP b W U := by
  simp only [hessP, hdensP_comm U W]

lemma hessV_comm (U W : V × ℝ → V × ℝ) : σ.hessV b N U W = σ.hessV b N W U := by
  simp only [hessV, vmix_comm U W]

/-- `Hess_h` is symmetric (the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality), last claim). -/
lemma hessF_comm (h : ℝ) (U W : V × ℝ → V × ℝ) : σ.hessF b N h U W = σ.hessF b N h W U := by
  simp only [hessF, hessP_comm U W, hessV_comm U W]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma differentiableAt_comp_chart {i : ι} {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) {y : E}
    (hy : y ∈ (c i).U) : DifferentiableAt ℝ (W ∘ (c i).φ) y :=
  (hW.differentiable one_ne_zero _).comp y
    (((c i).contDiff.contDiffAt ((c i).isOpen.mem_nhds hy)).differentiableAt (by norm_num))

/-! #### Integrability in each chart -/

lemma integrableOn_pdot {i : ι} (hi : i ∈ σ.s) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    IntegrableOn (fun y => σ.χ i ((c i).φ y) * pdot (c i) b W y) (c i).U b.addHaar := by
  obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
  have hKm := hKc.isClosed.measurableSet
  obtain ⟨M, -, hM⟩ := exists_nonneg_bound hKc ((continuousOn_gdot (ch := c i) b hW).mono hKU)
  exact integrableOn_weight_mul hKc (c i).isOpen.measurableSet
    (((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mono hKU) hK0
    (aestronglyMeasurable_pdot b hKm hKU _ hW)
    (integrableOn_const hKc.measure_lt_top.ne) fun y hy => (abs_pdot_le b W y).trans (hM y hy)

lemma integrableOn_vdot (hN : IsUnitNormal S c N) {i : ι} (hi : i ∈ σ.s) {W : V × ℝ → V × ℝ}
    (hW : ContDiff ℝ 1 W) :
    IntegrableOn (fun y => (σ.χ i ((c i).φ y) * orientC (c i) N b y) * vdot (c i) b W y)
      (c i).U b.addHaar := by
  obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
  have hKm := hKc.isClosed.measurableSet
  have hv := (continuousOn_vdot (ch := c i) b hW).mono hKU
  obtain ⟨M, -, hM⟩ := exists_nonneg_bound hKc hv
  exact integrableOn_weight_mul hKc (c i).isOpen.measurableSet
    ((((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mul
      (continuousOn_orientC (hN.chart i) b)).mono hKU)
    (fun y hy hyK => by rw [hK0 y hy hyK, zero_mul]) (hv.aestronglyMeasurable hKm)
    (integrableOn_const hKc.measure_lt_top.ne) fun y hy => by simpa using hM y hy

lemma integrableOn_vmix (hN : IsUnitNormal S c N) {i : ι} (hi : i ∈ σ.s) {U W : V × ℝ → V × ℝ}
    (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) :
    IntegrableOn (fun y => (σ.χ i ((c i).φ y) * orientC (c i) N b y) * vmix (c i) b U W y)
      (c i).U b.addHaar := by
  obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
  have hKm := hKc.isClosed.measurableSet
  have hv := (continuousOn_vmix (ch := c i) b hU hW).mono hKU
  obtain ⟨M, -, hM⟩ := exists_nonneg_bound hKc hv
  exact integrableOn_weight_mul hKc (c i).isOpen.measurableSet
    ((((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mul
      (continuousOn_orientC (hN.chart i) b)).mono hKU)
    (fun y hy hyK => by rw [hK0 y hy hyK, zero_mul]) (hv.aestronglyMeasurable hKm)
    (integrableOn_const hKc.measure_lt_top.ne) fun y hy => by simpa using hM y hy

/-- `1/|G|` is integrable on compact parts of charts (the forms δ𝓕_h, Hess_h on C¹ fields (bounds, locality); `n ≥ 2`). -/
lemma integrableOn_inv_norm_gdens0 (hn : 2 ≤ Module.finrank ℂ V) (hN : IsUnitNormal S c N) (i : ι)
    {K : Set E} (hKc : IsCompact K) (hKU : K ⊆ (c i).U) :
    IntegrableOn (fun y => ‖gdens0 (c i) b y‖⁻¹) K b.addHaar := by
  have := integrableOn_inv_norm_gdens hn (hN.chart i) b (W := 0) contDiff_const hKc hKU
  simpa using this

lemma integrableOn_hdensP (hn : 2 ≤ Module.finrank ℂ V) (hN : IsUnitNormal S c N) {i : ι}
    (hi : i ∈ σ.s) {U W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) :
    IntegrableOn (fun y => σ.χ i ((c i).φ y) * hdensP (c i) b U W y) (c i).U b.addHaar := by
  obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
  have hKm := hKc.isClosed.measurableSet
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound hKc ((continuousOn_gmix (ch := c i) b hU hW).mono hKU)
  obtain ⟨A, hA0, hA⟩ := exists_nonneg_bound hKc ((continuousOn_gdot (ch := c i) b hU).mono hKU)
  obtain ⟨B, hB0, hB⟩ := exists_nonneg_bound hKc ((continuousOn_gdot (ch := c i) b hW).mono hKU)
  have hinv := integrableOn_inv_norm_gdens0 (b := b) hn hN i hKc hKU
  refine integrableOn_weight_mul hKc (c i).isOpen.measurableSet
    (((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mono hKU) hK0
    (aestronglyMeasurable_hdensP b hKm hKU _ hU hW)
    ((integrableOn_const (C := M) hKc.measure_lt_top.ne).add (hinv.const_mul (2 * (A * B))))
    fun y hy => ?_
  refine (abs_hdensP_le b U W y).trans ?_
  simp only [Pi.add_apply]
  have h1 := hM y hy
  have h2 : 2 * (‖gdot (c i) b U y‖ * ‖gdot (c i) b W y‖) ≤ 2 * (A * B) := by
    have := mul_le_mul (hA y hy) (hB y hy) (norm_nonneg _) hA0
    linarith
  rw [div_eq_mul_inv]
  have := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (norm_nonneg (gdens0 (c i) b y)))
  linarith

/-! #### `δP₀`, `δV` as integrals; linearity -/

/-- `δP₀[W] = Σ_ℓ ∫ υ_ℓ δp[W]` (the derivative `deltaP` along `Id + sW` exists and is this integral;
`n ≥ 1`, `W ∈ C¹`). -/
theorem deltaP_eq' (hV : 0 < Module.finrank ℂ V) (hN : IsUnitNormal S c N) {W : V × ℝ → V × ℝ}
    (hW : ContDiff ℝ 1 W) :
    σ.deltaP b W = ∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * pdot (c i) b W y ∂b.addHaar := by
  rw [σ.deltaP_eq hV b hN hW]
  simp only [pdensDeriv_zero_eq]

/-- `δV[W] = Σ_ℓ ∫ υ_ℓ ε_ℓ v̇_W` (`W ∈ C¹`). -/
theorem deltaV_eq' (hN : IsUnitNormal S c N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    σ.deltaV b N W = ∑ i ∈ σ.s, ∫ y in (c i).U,
      (σ.χ i ((c i).φ y) * orientC (c i) N b y) * vdot (c i) b W y ∂b.addHaar := by
  rw [σ.deltaV_eq b hN hW]
  simp only [vdensDeriv_zero_eq]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma sum_integral_add {w : ι → E → ℝ} {f g h : ι → E → ℝ}
    (hf : ∀ i ∈ σ.s, IntegrableOn (fun y => w i y * f i y) (c i).U b.addHaar)
    (hg : ∀ i ∈ σ.s, IntegrableOn (fun y => w i y * g i y) (c i).U b.addHaar)
    (hh : ∀ i ∈ σ.s, ∀ y ∈ (c i).U, h i y = f i y + g i y) :
    ∑ i ∈ σ.s, ∫ y in (c i).U, w i y * h i y ∂b.addHaar =
      ∑ i ∈ σ.s, ∫ y in (c i).U, w i y * f i y ∂b.addHaar +
        ∑ i ∈ σ.s, ∫ y in (c i).U, w i y * g i y ∂b.addHaar := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← integral_add (hf i hi) (hg i hi)]
  refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
  simp only [hh i hi y hy, mul_add]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma sum_integral_smul {w : ι → E → ℝ} {f h : ι → E → ℝ} (k : ℝ)
    (hh : ∀ i ∈ σ.s, ∀ y ∈ (c i).U, h i y = k * f i y) :
    ∑ i ∈ σ.s, ∫ y in (c i).U, w i y * h i y ∂b.addHaar =
      k * ∑ i ∈ σ.s, ∫ y in (c i).U, w i y * f i y ∂b.addHaar := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
  simp only [hh i hi y hy]; ring

theorem deltaP_add (hV : 0 < Module.finrank ℂ V) (hN : IsUnitNormal S c N)
    {U W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) :
    σ.deltaP b (U + W) = σ.deltaP b U + σ.deltaP b W := by
  have hUW : ContDiff ℝ 1 (U + W) := hU.add hW
  rw [σ.deltaP_eq' hV hN hUW, σ.deltaP_eq' hV hN hU, σ.deltaP_eq' hV hN hW]
  exact σ.sum_integral_add (fun i hi => σ.integrableOn_pdot hi hU)
    (fun i hi => σ.integrableOn_pdot hi hW) fun i _ y hy =>
      pdot_add (differentiableAt_comp_chart hU hy) (differentiableAt_comp_chart hW hy)

theorem deltaP_smul (hV : 0 < Module.finrank ℂ V) (hN : IsUnitNormal S c N)
    {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) (k : ℝ) :
    σ.deltaP b (k • W) = k * σ.deltaP b W := by
  have hkW : ContDiff ℝ 1 (k • W) := hW.const_smul k
  rw [σ.deltaP_eq' hV hN hkW, σ.deltaP_eq' hV hN hW]
  exact σ.sum_integral_smul k fun i _ y hy => pdot_smul (differentiableAt_comp_chart hW hy) k

theorem deltaV_add (hN : IsUnitNormal S c N) {U W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U)
    (hW : ContDiff ℝ 1 W) : σ.deltaV b N (U + W) = σ.deltaV b N U + σ.deltaV b N W := by
  have hUW : ContDiff ℝ 1 (U + W) := hU.add hW
  rw [σ.deltaV_eq' hN hUW, σ.deltaV_eq' hN hU, σ.deltaV_eq' hN hW]
  exact σ.sum_integral_add (fun i hi => σ.integrableOn_vdot hN hi hU)
    (fun i hi => σ.integrableOn_vdot hN hi hW) fun i _ y hy =>
      vdot_add (differentiableAt_comp_chart hU hy) (differentiableAt_comp_chart hW hy)

theorem deltaV_smul (hN : IsUnitNormal S c N) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) (k : ℝ) :
    σ.deltaV b N (k • W) = k * σ.deltaV b N W := by
  have hkW : ContDiff ℝ 1 (k • W) := hW.const_smul k
  rw [σ.deltaV_eq' hN hkW, σ.deltaV_eq' hN hW]
  exact σ.sum_integral_smul k fun i _ y hy => vdot_smul (differentiableAt_comp_chart hW hy) k

theorem hessP_add_left (hn : 2 ≤ Module.finrank ℂ V) (hN : IsUnitNormal S c N)
    {U U' W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U) (hU' : ContDiff ℝ 1 U') (hW : ContDiff ℝ 1 W) :
    σ.hessP b (U + U') W = σ.hessP b U W + σ.hessP b U' W :=
  σ.sum_integral_add (fun i hi => σ.integrableOn_hdensP hn hN hi hU hW)
    (fun i hi => σ.integrableOn_hdensP hn hN hi hU' hW) fun i _ y hy =>
      hdensP_add_left (differentiableAt_comp_chart hU hy) (differentiableAt_comp_chart hU' hy)

theorem hessP_smul_left {U W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U) (k : ℝ) :
    σ.hessP b (k • U) W = k * σ.hessP b U W :=
  σ.sum_integral_smul k fun i _ y hy => hdensP_smul_left (differentiableAt_comp_chart hU hy) k

theorem hessV_add_left (hN : IsUnitNormal S c N) {U U' W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U)
    (hU' : ContDiff ℝ 1 U') (hW : ContDiff ℝ 1 W) :
    σ.hessV b N (U + U') W = σ.hessV b N U W + σ.hessV b N U' W :=
  σ.sum_integral_add (fun i hi => σ.integrableOn_vmix hN hi hU hW)
    (fun i hi => σ.integrableOn_vmix hN hi hU' hW) fun i _ y hy =>
      vmix_add_left (differentiableAt_comp_chart hU hy) (differentiableAt_comp_chart hU' hy)

theorem hessV_smul_left {U W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U) (k : ℝ) :
    σ.hessV b N (k • U) W = k * σ.hessV b N U W :=
  σ.sum_integral_smul k fun i _ y hy => vmix_smul_left (differentiableAt_comp_chart hU hy) k

theorem hessF_add_left (hn : 2 ≤ Module.finrank ℂ V) (hN : IsUnitNormal S c N) (h : ℝ)
    {U U' W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U) (hU' : ContDiff ℝ 1 U') (hW : ContDiff ℝ 1 W) :
    σ.hessF b N h (U + U') W = σ.hessF b N h U W + σ.hessF b N h U' W := by
  simp only [hessF, σ.hessP_add_left hn hN hU hU' hW, σ.hessV_add_left hN hU hU' hW]; ring

theorem hessF_smul_left (h : ℝ) {U W : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U) (k : ℝ) :
    σ.hessF b N h (k • U) W = k * σ.hessF b N h U W := by
  simp only [hessF, σ.hessP_smul_left hU, σ.hessV_smul_left hU]; ring

/-! #### The forms on the diagonal are second derivatives along `Id + sU` -/

/-- **(V2), diagonal, perimeter part**: for `U ∈ C²` (`n ≥ 2`),
`Hess_P(U,U) = d²/ds²|₀ P₀((Id + sU)Ω)` (a genuine second derivative, `hasDerivAt_deriv_Pc_affFam`). -/
theorem hessP_self (hn : 2 ≤ Module.finrank ℂ V) (hN : IsUnitNormal S c N) {U : V × ℝ → V × ℝ}
    (hU : ContDiff ℝ 2 U) : σ.hessP b U U = deriv (deriv fun s => σ.Pc b (affFam U s)) 0 := by
  rw [(σ.hasDerivAt_deriv_Pc_affFam hn b hN hU).deriv]
  simp only [hessP, pdens2_zero_eq]

/-- **(V2), diagonal, volume part**: `Hess_V(U,U) = d²/ds²|₀ |(Id + sU)Ω|` (`U ∈ C¹`). -/
theorem hessV_self (hN : IsUnitNormal S c N) {U : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U) :
    σ.hessV b N U U = deriv (deriv fun s => σ.Vc b N (affFam U s)) 0 := by
  rw [(σ.hasDerivAt_deriv_Vc_affFam b hN hU 0).deriv]
  simp only [hessV, vdensDeriv2_zero_eq]

/-- **(V2) on the diagonal**: `Hess_h(U,U) = d²/ds²|₀ 𝓕_h((Id + sU)Ω)` for `U ∈ C²`. -/
theorem hessF_self (hn : 2 ≤ Module.finrank ℂ V) (hN : IsUnitNormal S c N) (h : ℝ)
    {U : V × ℝ → V × ℝ} (hU : ContDiff ℝ 2 U) :
    σ.hessF b N h U U = deriv (deriv fun s => σ.Pc b (affFam U s)) 0 -
      h * deriv (deriv fun s => σ.Vc b N (affFam U s)) 0 := by
  rw [hessF, σ.hessP_self hn hN hU, σ.hessV_self hN (hU.of_le (by norm_num))]

end HPerimeterData

end PansuC2
