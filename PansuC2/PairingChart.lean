/-
CKL-JS Proposition 2.9 in one chart (the `C³` route).

In a chart whose domain is noncharacteristic, with `N∘φ ∈ C²`, for ambient fields `W₁, W₂` with
`W_i∘φ ∈ C²` vanishing off a compact `K` of the chart domain on which `H₀ ≡ h`:
`∫ (b(W₁,W₂) − h ε v_{W₁W₂}) dy = ∫ |G| (⟨∇φ₁, ∇φ₂⟩ − q φ₁φ₂) dy`
(the `C³`-route identity; the `C²` route proves it as `chart_pairing_C2` in `PairingC2.lean`, from the lemmas
below).

* `integral_hd_tangent`: the tangential part integrates to zero (`hdensP_tangent`, `vmix_tangent`, the
  first-variation identities `pdot_sub_divB_pVec`, `vdotJ_sub_divB`, and `H₀ = h` on `K`);
* the normal part gives the Jacobi form (`hdensP_normal`, `integral_orient_vmix_eq`,
  `sum_detCol_normal`, `divB_zVec`, `trace_shapeEnd_sq`);
* the decomposition `W∘φ = φ_W ν̃ + Dφ ξ`, `ξ = c⁻¹ Σ_k det[n₀, ∂φ with ∂_kφ ← W∘φ − φ_W ν̃] b_k`.
-/
module

public import PansuC2.ChartLocality
public import PansuC2.PairingNormal
public import PansuC2.PairingTangent
public import PansuC2.PairingVolume
public import PansuC2.SublevelChart

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff
open Matrix (vecCons)

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-! ### Regularity of the first-variation densities and fluxes -/

section Reg

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

lemma contDiffAt_gdot_Wof (hinj : InjOn ch.φ ch.U) {w : E → V × ℝ} {y : E} (hy : y ∈ ch.U)
    (hw : ContDiffAt ℝ 2 w y) : ContDiffAt ℝ 1 (gdot ch b (Wof ch w)) y := by
  have : gdot ch b (Wof ch w) = fun x => ∑ a, (-(fderiv ℝ detP (gA ch b a x)
      (gB ch (Wof ch w) b a x))) • eV a := rfl
  rw [this]
  have hD : ContDiff ℝ 1 (fderiv ℝ (detP (k := 𝔪 + 1))) :=
    (contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)
  refine ContDiffAt.sum fun a _ => ?_
  exact (((hD.contDiffAt.comp y (contDiffAt_gA ch b a hy)).clm_apply
    (contDiffAt_gB_Wof b hinj hy hw a)).neg).smul contDiffAt_const

lemma contDiffAt_pdot_Wof (hinj : InjOn ch.φ ch.U) {w : E → V × ℝ} {y : E} (hy : y ∈ ch.U)
    (hw : ContDiffAt ℝ 2 w y) (hG : gdens0 ch b y ≠ 0) :
    ContDiffAt ℝ 1 (pdot ch b (Wof ch w)) y := by
  have hG1 := contDiffAt_gdens0 (ch := ch) b hy
  have hn : ContDiffAt ℝ 1 (fun x => ‖gdens0 ch b x‖) y := (contDiffAt_norm ℝ hG).comp y hG1
  have hr : ContDiffAt ℝ 1 (fun x => rip (gdens0 ch b x) (gdot ch b (Wof ch w) x)) y := by
    simp only [rip_eq_real_inner]
    exact hG1.inner ℝ (contDiffAt_gdot_Wof b hinj hy hw)
  have : pdot ch b (Wof ch w) = fun x =>
      rip (gdens0 ch b x) (gdot ch b (Wof ch w) x) * (‖gdens0 ch b x‖)⁻¹ := by
    funext x; rw [pdot, div_eq_mul_inv]
  rw [this]
  exact hr.mul (hn.inv (norm_ne_zero_iff.mpr hG))

lemma contDiffAt_vA {y : E} (hy : y ∈ ch.U) : ContDiffAt ℝ 1 (vA ch b) y := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ ch.φ) y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).fderiv_right (m := 1) (by norm_num)
  refine contDiffAt_pi.mpr fun k => contDiffAt_pi.mpr fun j => ?_
  simp only [vA, rip_eq_real_inner]
  exact contDiffAt_const.inner ℝ (hD.clm_apply contDiffAt_const).fst

lemma contDiffAt_vB_Wof (hinj : InjOn ch.φ ch.U) {w : E → V × ℝ} {y : E} (hy : y ∈ ch.U)
    (hw : ContDiffAt ℝ 2 w y) : ContDiffAt ℝ 1 (vB ch (Wof ch w) b) y := by
  have hev : vB ch (Wof ch w) b =ᶠ[𝓝 y] fun x => zmat (fun j => fderiv ℝ w x (b j)) := by
    filter_upwards [ch.isOpen.mem_nhds hy] with x hx
    rw [vB_eq_zmat, fderiv_Wof_comp hinj w hx]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hD : ContDiffAt ℝ 1 (fderiv ℝ w) y := hw.fderiv_right (m := 1) (by norm_num)
  refine contDiffAt_pi.mpr fun k => contDiffAt_pi.mpr fun j => ?_
  simp only [zmat, rip_eq_real_inner]
  exact contDiffAt_const.inner ℝ (hD.clm_apply contDiffAt_const).fst

lemma contDiffAt_vdot_Wof (hinj : InjOn ch.φ ch.U) {w : E → V × ℝ} {y : E} (hy : y ∈ ch.U)
    (hw : ContDiffAt ℝ 2 w y) : ContDiffAt ℝ 1 (vdot ch b (Wof ch w)) y := by
  have hφ : ContDiffAt ℝ 1 ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).of_le (by norm_num)
  have hev : vdot ch b (Wof ch w) =ᶠ[𝓝 y] fun x => (w x).2 * detP (vA ch b x) +
      (ch.φ x).2 * fderiv ℝ detP (vA ch b x) (vB ch (Wof ch w) b x) := by
    filter_upwards [ch.isOpen.mem_nhds hy] with x hx
    rw [vdot, Wof_apply hinj w hx]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hD : ContDiff ℝ 1 (fderiv ℝ (detP (k := 𝔪))) :=
    (contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)
  exact ((hw.of_le (by norm_num)).snd.mul ((contDiff_detP (n := 1)).contDiffAt.comp y
    (contDiffAt_vA b hy))).add
    (hφ.snd.mul ((hD.contDiffAt.comp y (contDiffAt_vA b hy)).clm_apply
      (contDiffAt_vB_Wof b hinj hy hw)))

end Reg

/-! ### Linearity of `divB` and the volume flux identity for chart-level fields -/

section DivLin

variable (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

omit [FiniteDimensional ℂ V] in
lemma divB_add {A B : E → E} {y : E} (hA : DifferentiableAt ℝ A y) (hB : DifferentiableAt ℝ B y) :
    divB b (fun x => A x + B x) y = divB b A y + divB b B y := by
  simp only [divB, fderiv_fun_add hA hB, add_apply, map_add,
    Finset.sum_add_distrib]

omit [FiniteDimensional ℂ V] in
lemma divB_sub {A B : E → E} {y : E} (hA : DifferentiableAt ℝ A y) (hB : DifferentiableAt ℝ B y) :
    divB b (fun x => A x - B x) y = divB b A y - divB b B y := by
  simp only [divB, fderiv_fun_sub hA hB, sub_apply, map_sub,
    Finset.sum_sub_distrib]

omit [FiniteDimensional ℂ V] in
lemma divB_const_smul {A : E → E} {y : E} (hA : DifferentiableAt ℝ A y) (c : ℝ) :
    divB b (fun x => c • A x) y = c * divB b A y := by
  simp only [divB, fderiv_fun_const_smul hA c, smul_apply, map_smul,
    smul_eq_mul, Finset.mul_sum]

omit [FiniteDimensional ℂ V] in
lemma divB_congr {A B : E → E} {y : E} (h : A =ᶠ[𝓝 y] B) : divB b A y = divB b B y := by
  simp only [divB, h.fderiv_eq]

variable [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- The volume field `Σ_k det[e_t, ∂φ, (t∘φ) Y (slot k)] b_k` of a chart-level field. -/
def volVecJ (ch : C2Chart E S) (Y : E → V × ℝ) : E → E :=
  colVec b (fun _ => eT) (fun z => (ch.φ z).2 • Y z) ch.φ

lemma vdot_Wof_eq (hinj : InjOn ch.φ ch.U) {Y : E → V × ℝ} {y : E} (hy : y ∈ ch.U) :
    vdot ch b (Wof ch Y) y = vdotJ b ch.φ Y y := by
  rw [vdot_eq_detCol, vdotJ, Wof_apply hinj Y hy, fderiv_Wof_comp hinj Y hy]

/-- **The volume flux identity for a chart-level field**: `v̇[Y] − div(volVecJ Y) = det[Y, ∂φ]`. -/
lemma vdot_sub_divB_volVecJ (hinj : InjOn ch.φ ch.U) {Y : E → V × ℝ} {y : E} (hy : y ∈ ch.U)
    (hY : DifferentiableAt ℝ Y y) :
    vdot ch b (Wof ch Y) y - divB b (volVecJ b ch Y) y = detCol (colsD b ch.φ y) (Y y) := by
  rw [vdot_Wof_eq b hinj hy]
  exact vdotJ_sub_divB b (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)) hY

end DivLin

/-! ### The tangential part integrates to zero -/

section TangentInt

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

lemma gdens0_ne_zero (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : gdens0 ch b y ≠ 0 := by
  rw [gdens0_chart b hN hy]
  exact smul_ne_zero (neg_ne_zero.mpr (chartDet_ne_zero hN b hy)) hreg

/-- **The tangential part of the Hessian integrates to zero** (`H₀ ≡ h` on the support): for a tangent
chart field `u = Dφ ξ` (`ξ ∈ C¹` vanishing off `K`) and `w ∈ C²`,
`∫ (b(u, w) − h ε v_{uw}) = 0`. -/
theorem integral_hd_tangent (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    (hinj : InjOn ch.φ ch.U) (hreg : ∀ y ∈ ch.U, (N (ch.φ y)).1 ≠ 0) {w : E → V × ℝ}
    {ξ : E → E} (hw : ContDiffOn ℝ 2 w ch.U) (hξ : ContDiffOn ℝ 1 ξ ch.U) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ ch.U) (hξ0 : ∀ y ∈ ch.U, y ∉ K → ξ y = 0) {h : ℝ}
    (hH : ∀ y ∈ K, H0C ch N y = h) :
    ∫ y in ch.U, (hdensP ch b (Wof ch fun x => fderiv ℝ ch.φ x (ξ x)) (Wof ch w) y -
      h * (orientC ch N b y * vmix ch b (Wof ch fun x => fderiv ℝ ch.φ x (ξ x)) (Wof ch w) y)) ∂μ
      = 0 := by
  set ε := orientC ch N b
  set Y : E → V × ℝ := fun x => fderiv ℝ w x (ξ x)
  have hwA : ∀ y ∈ ch.U, ContDiffAt ℝ 2 w y := fun y hy => hw.contDiffAt (ch.isOpen.mem_nhds hy)
  have hξA : ∀ y ∈ ch.U, ContDiffAt ℝ 1 ξ y := fun y hy => hξ.contDiffAt (ch.isOpen.mem_nhds hy)
  have hYA : ∀ y ∈ ch.U, ContDiffAt ℝ 1 Y y := fun y hy =>
    ((hwA y hy).fderiv_right (m := 1) (by norm_num)).clm_apply (hξA y hy)
  -- the flux, with the orientation frozen at a point
  set Fl : E → E := fun x => (pdot ch b (Wof ch w) x - h * (ε x * vdot ch b (Wof ch w) x)) • ξ x -
    pVec b ch (Wof ch Y) x + h • (ε x • volVecJ b ch Y x)
  have hεev : ∀ y ∈ ch.U, ε =ᶠ[𝓝 y] fun _ => ε y := fun y hy => orientC_eventually_eq b hN hy
  set Fly : E → E → E := fun y x =>
    (pdot ch b (Wof ch w) x • ξ x - (h * ε y) • (vdot ch b (Wof ch w) x • ξ x)) -
      pVec b ch (Wof ch Y) x + (h * ε y) • volVecJ b ch Y x
  have hFly : ∀ y ∈ ch.U, Fl =ᶠ[𝓝 y] Fly y := by
    intro y hy
    filter_upwards [hεev y hy] with x hx
    simp only [Fl, Fly]
    rw [hx]
    module
  -- regularity of the pieces
  have hpA : ∀ y ∈ ch.U, ContDiffAt ℝ 1 (pdot ch b (Wof ch w)) y := fun y hy =>
    contDiffAt_pdot_Wof b hinj hy (hwA y hy) (gdens0_ne_zero b hN hy (hreg y hy))
  have hvA : ∀ y ∈ ch.U, ContDiffAt ℝ 1 (vdot ch b (Wof ch w)) y := fun y hy =>
    contDiffAt_vdot_Wof b hinj hy (hwA y hy)
  have hPA : ∀ y ∈ ch.U, ContDiffAt ℝ 1 (pVec b ch (Wof ch Y)) y := by
    intro y hy
    have hc : ContDiffOn ℝ 1 (colVec b (aFun b ch) (Wof ch Y ∘ ch.φ) ch.φ) ch.U :=
      contDiffOn_colVec (b := b) ch.isOpen ch.contDiff
        (fun x hx => (contDiffAt_aFun b hN hx (hreg x hx)).contDiffWithinAt)
        ((contDiffOn_Wof_comp hinj (fun x hx => (hYA x hx).contDiffWithinAt)))
    exact (hc.contDiffAt (ch.isOpen.mem_nhds hy)).neg
  have hVA : ∀ y ∈ ch.U, ContDiffAt ℝ 1 (volVecJ b ch Y) y := by
    intro y hy
    have hc : ContDiffOn ℝ 1 (volVecJ b ch Y) ch.U :=
      contDiffOn_colVec (b := b) ch.isOpen ch.contDiff contDiffOn_const
        (((ch.contDiff.of_le (by norm_num)).snd).smul (fun x hx => (hYA x hx).contDiffWithinAt))
    exact hc.contDiffAt (ch.isOpen.mem_nhds hy)
  have hFlyA : ∀ y ∈ ch.U, ContDiffAt ℝ 1 (Fly y) y := by
    intro y hy
    have e1 : ContDiffAt ℝ 1 (fun x => pdot ch b (Wof ch w) x • ξ x) y := (hpA y hy).smul (hξA y hy)
    have e2 : ContDiffAt ℝ 1 (fun x => vdot ch b (Wof ch w) x • ξ x) y := (hvA y hy).smul (hξA y hy)
    have e3 : ContDiffAt ℝ 1 (fun x => (h * ε y) • (vdot ch b (Wof ch w) x • ξ x)) y :=
      e2.const_smul (h * ε y)
    have e4 : ContDiffAt ℝ 1 (fun x => (h * ε y) • volVecJ b ch Y x) y :=
      (hVA y hy).const_smul (h * ε y)
    exact ((e1.sub e3).sub (hPA y hy)).add e4
  have hFl : ContDiffOn ℝ 1 Fl ch.U := fun y hy =>
    ((hFlyA y hy).congr_of_eventuallyEq (hFly y hy)).contDiffWithinAt
  have hFl0 : ∀ y ∈ ch.U, y ∉ K → Fl y = 0 := by
    intro y hy hyK
    have hY0 : Y y = 0 := by simp [Y, hξ0 y hy hyK]
    simp only [Fl, hξ0 y hy hyK, smul_zero, zero_sub, pVec, volVecJ, colVec, Function.comp_apply,
      Wof_apply hinj Y hy, hY0, detCol_update_zero, zero_smul, Finset.sum_const_zero, neg_zero,
      add_zero]
  -- the pointwise identity
  have hpt : ∀ y ∈ ch.U, hdensP ch b (Wof ch fun x => fderiv ℝ ch.φ x (ξ x)) (Wof ch w) y -
      h * (ε y * vmix ch b (Wof ch fun x => fderiv ℝ ch.φ x (ξ x)) (Wof ch w) y) = divB b Fl y := by
    intro y hy
    have hT1 : hdensP ch b (Wof ch fun x => fderiv ℝ ch.φ x (ξ x)) (Wof ch w) y +
        pdot ch b (Wof ch Y) y = divB b (fun x => pdot ch b (Wof ch w) x • ξ x) y :=
      hdensP_tangent b hinj hy (gdens0_ne_zero b hN hy (hreg y hy)) (hwA y hy) (hξA y hy)
    have hT2 : vmix ch b (Wof ch fun x => fderiv ℝ ch.φ x (ξ x)) (Wof ch w) y +
        vdot ch b (Wof ch Y) y = divB b (fun x => vdot ch b (Wof ch w) x • ξ x) y :=
      vmix_tangent b hinj hy (hwA y hy) (hξA y hy)
    have hYφ : DifferentiableAt ℝ (Wof ch Y ∘ ch.φ) y :=
      ((hYA y hy).differentiableAt one_ne_zero).congr_of_eventuallyEq (Wof_comp_eventually hinj Y hy)
    have hF1 := pdot_sub_divB_pVec b hE hN hy (hreg y hy) hYφ
    have hF2 := vdot_sub_divB_volVecJ b hinj hy ((hYA y hy).differentiableAt one_ne_zero)
    have hd1 : DifferentiableAt ℝ (fun x => pdot ch b (Wof ch w) x • ξ x) y :=
      ((hpA y hy).differentiableAt one_ne_zero).smul ((hξA y hy).differentiableAt one_ne_zero)
    have hd2 : DifferentiableAt ℝ (fun x => vdot ch b (Wof ch w) x • ξ x) y :=
      ((hvA y hy).differentiableAt one_ne_zero).smul ((hξA y hy).differentiableAt one_ne_zero)
    have hd2' : DifferentiableAt ℝ (fun x => (h * ε y) • (vdot ch b (Wof ch w) x • ξ x)) y :=
      hd2.const_smul (h * ε y)
    have hd3 : DifferentiableAt ℝ (pVec b ch (Wof ch Y)) y := (hPA y hy).differentiableAt one_ne_zero
    have hd4 : DifferentiableAt ℝ (volVecJ b ch Y) y := (hVA y hy).differentiableAt one_ne_zero
    have hd4' : DifferentiableAt ℝ (fun x => (h * ε y) • volVecJ b ch Y x) y :=
      hd4.const_smul (h * ε y)
    have hd12 : DifferentiableAt ℝ (fun x => pdot ch b (Wof ch w) x • ξ x -
        (h * ε y) • (vdot ch b (Wof ch w) x • ξ x)) y := hd1.sub hd2'
    have hd123 : DifferentiableAt ℝ (fun x => pdot ch b (Wof ch w) x • ξ x -
        (h * ε y) • (vdot ch b (Wof ch w) x • ξ x) - pVec b ch (Wof ch Y) x) y := hd12.sub hd3
    rw [divB_congr b (hFly y hy)]
    simp only [Fly]
    rw [divB_add b hd123 hd4', divB_sub b hd12 hd3, divB_sub b hd1 hd2',
      divB_const_smul b hd2, divB_const_smul b hd4]
    rw [← hT1, ← hT2]
    rw [Wof_apply hinj Y hy] at hF1
    rw [detCol_cols_eq b hN hy] at hF2
    have hlast : |chartDet ch N b y| * H0C ch N y * g1pair (ofProd (ch.φ y)) (N (ch.φ y)) (Y y) =
        h * (ε y * (g1pair (ofProd (ch.φ y)) (N (ch.φ y)) (Y y) * chartDet ch N b y)) := by
      by_cases hyK : y ∈ K
      · rw [hH y hyK, ← sign_mul_self (chartDet ch N b y)]
        simp only [ε, orientC]; ring
      · have hY0 : Y y = 0 := by simp [Y, hξ0 y hy hyK]
        rw [hY0, show g1pair (ofProd (ch.φ y)) (N (ch.φ y)) 0 = 0 by simp [g1pair_eq, Θc]]
        ring
    linear_combination -hF1 + h * ε y * hF2 - hlast
  rw [setIntegral_congr_fun ch.isOpen.measurableSet hpt]
  exact integral_divB_eq_zero b μ ch.isOpen hK hKU hFl hFl0

end TangentInt

/-! ### The normal part gives the Jacobi form -/

section NormalInt

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

end NormalInt

/-! ### Tools for the decomposition -/

section Decomp

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

lemma densities_congr {U U' W W' : V × ℝ → V × ℝ} {y : E}
    (hU : (U ∘ ch.φ) =ᶠ[𝓝 y] (U' ∘ ch.φ)) (hW : (W ∘ ch.φ) =ᶠ[𝓝 y] (W' ∘ ch.φ)) :
    hdensP ch b U W y = hdensP ch b U' W' y ∧ vmix ch b U W y = vmix ch b U' W' y := by
  have e1 : U (ch.φ y) = U' (ch.φ y) := hU.eq_of_nhds
  have e2 : W (ch.φ y) = W' (ch.φ y) := hW.eq_of_nhds
  exact ⟨by simp only [hdensP, gdot, gmix, gB_congr b hU, gB_congr b hW],
    by simp only [vmix, vB_congr b hU, vB_congr b hW, e1, e2]⟩

lemma continuousOn_gB' {W : V × ℝ → V × ℝ} (hW : ContDiffOn ℝ 1 (W ∘ ch.φ) ch.U) (a : Fin 𝔪) :
    ContinuousOn (gB ch W b a) ch.U := by
  have hD : ContinuousOn (fderiv ℝ (W ∘ ch.φ)) ch.U :=
    hW.continuousOn_fderiv_of_isOpen ch.isOpen le_rfl
  refine continuousOn_coordMat_entry fun col => ?_
  cases col using Fin.cases with
  | zero =>
    simp only [Matrix.cons_val_zero]
    exact continuousOn_const.prodMk (ContinuousOn.rip_left (continuousOn_const.smul
      hW.continuousOn.fst) continuousOn_const).neg
  | succ j =>
    simp only [Matrix.cons_val_succ]
    exact hD.clm_apply continuousOn_const

lemma continuousOn_gdens0' : ContinuousOn (gdens0 ch b) ch.U := fun y hy =>
  (contDiffAt_gdens0 (ch := ch) b hy).continuousAt.continuousWithinAt

lemma continuousOn_hdensP' {U W : V × ℝ → V × ℝ} (hU : ContDiffOn ℝ 1 (U ∘ ch.φ) ch.U)
    (hW : ContDiffOn ℝ 1 (W ∘ ch.φ) ch.U) (hG : ∀ y ∈ ch.U, gdens0 ch b y ≠ 0) :
    ContinuousOn (hdensP ch b U W) ch.U := by
  have hD : Continuous (fderiv ℝ (detP (k := 𝔪 + 1))) :=
    (contDiff_detP (n := 1)).continuous_fderiv (by norm_num)
  have hDD : Continuous (fderiv ℝ (fderiv ℝ (detP (k := 𝔪 + 1)))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hdU : ContinuousOn (gdot ch b U) ch.U := continuousOn_finsetSum _ fun a _ =>
    (((hD.comp_continuousOn (continuousOn_gA b a)).clm_apply (continuousOn_gB' b hU a)).neg).smul
      continuousOn_const
  have hdW : ContinuousOn (gdot ch b W) ch.U := continuousOn_finsetSum _ fun a _ =>
    (((hD.comp_continuousOn (continuousOn_gA b a)).clm_apply (continuousOn_gB' b hW a)).neg).smul
      continuousOn_const
  have hm : ContinuousOn (gmix ch b U W) ch.U := continuousOn_finsetSum _ fun a _ =>
    ((((hDD.comp_continuousOn (continuousOn_gA b a)).clm_apply (continuousOn_gB' b hU a)).clm_apply
      (continuousOn_gB' b hW a)).neg).smul continuousOn_const
  have hG0 := continuousOn_gdens0' (ch := ch) b
  have hn : ContinuousOn (fun y => ‖gdens0 ch b y‖) ch.U := hG0.norm
  have hn0 : ∀ y ∈ ch.U, ‖gdens0 ch b y‖ ≠ 0 := fun y hy => norm_ne_zero_iff.mpr (hG y hy)
  refine (((ContinuousOn.rip_left hdU hdW).add (ContinuousOn.rip_left hG0 hm)).div hn hn0).sub
    (((ContinuousOn.rip_left hG0 hdU).mul (ContinuousOn.rip_left hG0 hdW)).div (hn.pow 3)
      fun y hy => pow_ne_zero 3 (hn0 y hy))

lemma continuousOn_vmix' {U W : V × ℝ → V × ℝ} (hU : ContDiffOn ℝ 1 (U ∘ ch.φ) ch.U)
    (hW : ContDiffOn ℝ 1 (W ∘ ch.φ) ch.U) : ContinuousOn (vmix ch b U W) ch.U := by
  have h0 := (continuousOn_vmixr' b hU hW).comp
    ((continuous_const.prodMk continuous_id).continuousOn (s := ch.U) (f := fun y : E => ((0 : ℝ), y)))
    (fun y hy => (⟨mem_univ _, hy⟩ : ((0 : ℝ), y) ∈ univ ×ˢ ch.U))
  refine h0.congr fun y _ => ?_
  simp [vmixr, vmix]

/-- The coordinate vector `n₀ = ofFrameC(φ, N∘φ)` along the chart is `C¹`. -/
lemma contDiffOn_n0 (hN : ChartNormal ch N) :
    ContDiffOn ℝ 1 (fun z => ofFrameC (ch.φ z) (N (ch.φ z))) ch.U := by
  have h1 : ContDiffOn ℝ 1 (N ∘ ch.φ) ch.U := hN.contDiff
  have hφ : ContDiffOn ℝ 1 ch.φ ch.U := ch.contDiff.of_le (by norm_num)
  have : (fun z => ofFrameC (ch.φ z) (N (ch.φ z))) = fun z =>
      ((N (ch.φ z)).1, (N (ch.φ z)).2 - inner ℝ (I • (ch.φ z).1) (N (ch.φ z)).1) := by
    funext z; simp [ofFrameC, rip_eq_real_inner]
  rw [this]
  exact h1.fst.prodMk (h1.snd.sub ((hφ.fst.const_smul I).inner ℝ h1.fst))

lemma contDiffOn_chartDet (hN : ChartNormal ch N) : ContDiffOn ℝ 1 (chartDet ch N b) ch.U := by
  have : chartDet ch N b = fun y => detΩ (vecCons (ofFrameC (ch.φ y) (N (ch.φ y))) (colsD b ch.φ y)) := by
    funext y; rw [chartDet, detCol_eq_detΩ]; rfl
  rw [this]
  simp only [← detΩc_apply]
  refine (ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (n := 1) (detΩc (V := V))).comp_contDiffOn
    (contDiffOn_pi.mpr fun c => ?_)
  cases c using Fin.cases with
  | zero => simpa using contDiffOn_n0 hN
  | succ l =>
    simp only [Matrix.cons_val_succ]
    exact contDiffOn_colsD_apply ch.isOpen ch.contDiff l

/-- **The tangential coordinates of a tangent field**: `ξ = c⁻¹ Σ_k det[n₀, ∂φ with ∂_kφ ← t] b_k`
satisfies `Dφ ξ = t` and is `C¹` for `t ∈ C¹` tangent. -/
def tanCoord (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (t : E → V × ℝ) (x : E) : E :=
  (chartDet ch N b x)⁻¹ • colVec b (fun z => ofFrameC (ch.φ z) (N (ch.φ z))) t ch.φ x

lemma fderiv_tanCoord (hN : ChartNormal ch N) {t : E → V × ℝ} {x : E} (hx : x ∈ ch.U)
    (ht : g1pair (ofProd (ch.φ x)) (N (ch.φ x)) (t x) = 0) :
    fderiv ℝ ch.φ x (tanCoord b ch N t x) = t x := by
  rw [tanCoord, map_smul, fderiv_colVec, detCol_cols_eq b hN hx (t x), ht, zero_mul, zero_smul,
    sub_zero]
  have hc : detCol (colsD b ch.φ x) (ofFrameC (ch.φ x) (N (ch.φ x))) = chartDet ch N b x := rfl
  rw [hc, smul_smul, inv_mul_cancel₀ (chartDet_ne_zero hN b hx), one_smul]

lemma contDiffOn_tanCoord (hN : ChartNormal ch N) {t : E → V × ℝ} (ht : ContDiffOn ℝ 1 t ch.U) :
    ContDiffOn ℝ 1 (tanCoord b ch N t) ch.U := by
  have hc := contDiffOn_colVec (b := b) ch.isOpen ch.contDiff (contDiffOn_n0 hN) ht
  exact ((contDiffOn_chartDet b hN).inv fun x hx => chartDet_ne_zero hN b hx).smul hc

lemma tanCoord_zero {t : E → V × ℝ} {x : E} (ht : t x = 0) : tanCoord b ch N t x = 0 := by
  simp [tanCoord, colVec, ht, detCol_update_zero]

end Decomp

/-! ### The single-chart identity -/

section ChartPairing

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

end ChartPairing

end PansuC2
