/-
CKL-JS Proposition 2.9 in one chart (the `C³` route).

In a chart whose domain is noncharacteristic, with `N∘φ ∈ C²`, for ambient fields `W₁, W₂` with
`W_i∘φ ∈ C²` vanishing off a compact `K` of the chart domain on which `H₀ ≡ h`:
`∫ (b(W₁,W₂) − h ε v_{W₁W₂}) dy = ∫ |G| (⟨∇φ₁, ∇φ₂⟩ − q φ₁φ₂) dy` (`chart_pairing`).

* `integral_hd_tangent`: the tangential part integrates to zero (`hdensP_tangent`, `vmix_tangent`, the
  first-variation identities `pdot_sub_divB_pVec`, `vdotJ_sub_divB`, and `H₀ = h` on `K`);
* `integral_hd_normal`: the normal part gives the Jacobi form (`hdensP_normal`, `integral_orient_vmix_eq`,
  `sum_detCol_normal`, `divB_zVec`, `trace_shapeEnd_sq`);
* the decomposition `W∘φ = φ_W ν̃ + Dφ ξ`, `ξ = c⁻¹ Σ_k det[n₀, ∂φ with ∂_kφ ← W∘φ − φ_W ν̃] b_k`.
-/
module

public import PansuC2.PairingTangent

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

lemma contDiffOn_nuC_two (hN : ChartNormal ch N) (hreg : ∀ y ∈ ch.U, (N (ch.φ y)).1 ≠ 0)
    (h2N : ContDiffOn ℝ 2 (N ∘ ch.φ) ch.U) : ContDiffOn ℝ 2 (nuC ch N) ch.U := by
  intro y hy
  have hNφ : ContDiffAt ℝ 2 (fun z => (N (ch.φ z)).1) y :=
    (h2N.contDiffAt (ch.isOpen.mem_nhds hy)).fst
  have hn : ContDiffAt ℝ 2 (fun z => ‖(N (ch.φ z)).1‖) y :=
    (contDiffAt_norm ℝ (hreg y hy)).comp y hNφ
  have : nuC ch N = fun z => ‖(N (ch.φ z)).1‖⁻¹ • (N (ch.φ z)).1 := by
    funext z; rw [nuC, nuOf_eq_smul]
  rw [this]
  exact ((hn.inv (norm_ne_zero_iff.mpr (hreg y hy))).smul hNφ).contDiffWithinAt

lemma contDiffOn_nuHor_two (hN : ChartNormal ch N) (hreg : ∀ y ∈ ch.U, (N (ch.φ y)).1 ≠ 0)
    (h2N : ContDiffOn ℝ 2 (N ∘ ch.φ) ch.U) : ContDiffOn ℝ 2 (nuHor ch N) ch.U := by
  have hν := contDiffOn_nuC_two hN hreg h2N
  have hφ := ch.contDiff
  have : nuHor ch N = fun z => ((nuC ch N z), -inner ℝ (I • (ch.φ z).1) (nuC ch N z)) := by
    funext z; simp [nuHor, hor, rip_eq_real_inner]
  rw [this]
  exact hν.prodMk ((hφ.fst.const_smul I).inner ℝ hν).neg

/-- **The normal part of the Hessian is the Jacobi form**: for `f_i ∘ φ ∈ C²` vanishing off `K`
(`H₀ ≡ h` on `K`), with `n_i = (f_i∘φ) ν̃`,
`∫ (b(n₁, n₂) − h ε v_{n₁n₂}) = ∫ |G| (⟨∇f₁, ∇f₂⟩ − q f₁f₂)`. -/
theorem integral_hd_normal (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    (hinj : InjOn ch.φ ch.U) (hreg : ∀ y ∈ ch.U, (N (ch.φ y)).1 ≠ 0)
    (h2N : ContDiffOn ℝ 2 (N ∘ ch.φ) ch.U) {f₁ f₂ : V × ℝ → ℝ}
    (h₁ : ContDiffOn ℝ 2 (fun x => f₁ (ch.φ x)) ch.U) (h₂ : ContDiffOn ℝ 2 (fun x => f₂ (ch.φ x)) ch.U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U)
    (h₁0 : ∀ y ∈ ch.U, y ∉ K → f₁ (ch.φ y) = 0) (h₂0 : ∀ y ∈ ch.U, y ∉ K → f₂ (ch.φ y) = 0)
    {h : ℝ} (hH : ∀ y ∈ K, H0C ch N y = h) :
    ∫ y in ch.U, (hdensP ch b (Wof ch fun x => f₁ (ch.φ x) • nuHor ch N x)
        (Wof ch fun x => f₂ (ch.φ x) • nuHor ch N x) y -
      h * (orientC ch N b y * vmix ch b (Wof ch fun x => f₁ (ch.φ x) • nuHor ch N x)
        (Wof ch fun x => f₂ (ch.φ x) • nuHor ch N x) y)) ∂μ =
      ∫ y in ch.U, sigmaHDensity ch N b y *
        (gradPair ch N f₁ f₂ y - qC ch N y * f₁ (ch.φ y) * f₂ (ch.φ y)) ∂μ := by
  have hUm : MeasurableSet ch.U := ch.isOpen.measurableSet
  set ψ₁ : E → ℝ := fun x => f₁ (ch.φ x)
  set ψ₂ : E → ℝ := fun x => f₂ (ch.φ x)
  set n₁ : E → V × ℝ := fun x => ψ₁ x • nuHor ch N x
  set n₂ : E → V × ℝ := fun x => ψ₂ x • nuHor ch N x
  set ε := orientC ch N b
  set χ : E → ℝ := fun x => ψ₁ x * ψ₂ x
  have hν2 := contDiffOn_nuHor_two hN hreg h2N
  have hn₁ : ContDiffOn ℝ 2 n₁ ch.U := h₁.smul hν2
  have hn₂ : ContDiffOn ℝ 2 n₂ ch.U := h₂.smul hν2
  have hχ : ContDiffOn ℝ 1 χ ch.U := (h₁.of_le (by norm_num)).mul (h₂.of_le (by norm_num))
  have hev₁ : ∀ y ∈ ch.U, y ∉ K → ψ₁ =ᶠ[𝓝 y] fun _ => 0 := fun y hy hyK => by
    filter_upwards [(ch.isOpen.sdiff hK.isClosed).mem_nhds ⟨hy, hyK⟩] with z hz
    exact h₁0 z hz.1 hz.2
  have hev₂ : ∀ y ∈ ch.U, y ∉ K → ψ₂ =ᶠ[𝓝 y] fun _ => 0 := fun y hy hyK => by
    filter_upwards [(ch.isOpen.sdiff hK.isClosed).mem_nhds ⟨hy, hyK⟩] with z hz
    exact h₂0 z hz.1 hz.2
  -- the flux `χ zVec`
  have hzA : ∀ y ∈ ch.U, ContDiffAt ℝ 1 (zVec ch N b) y := fun y hy =>
    contDiffAt_zVec b hN hy (hreg y hy)
  have hFl : ContDiffOn ℝ 1 (fun x => χ x • zVec ch N b x) ch.U := fun y hy =>
    ((hχ.contDiffAt (ch.isOpen.mem_nhds hy)).smul (hzA y hy)).contDiffWithinAt
  have hFl0 : ∀ y ∈ ch.U, y ∉ K → χ y • zVec ch N b y = 0 := fun y hy hyK => by
    simp [χ, ψ₁, h₁0 y hy hyK]
  -- the pointwise identity
  set L : E → ℝ := fun y => hdensP ch b (Wof ch n₁) (Wof ch n₂) y -
    h * (ε y * vmix ch b (Wof ch n₁) (Wof ch n₂) y)
  set R : E → ℝ := fun y => sigmaHDensity ch N b y *
    (gradPair ch N f₁ f₂ y - qC ch N y * f₁ (ch.φ y) * f₂ (ch.φ y))
  set Dv : E → ℝ := fun y => divB b (fun x => χ x • zVec ch N b x) y
  set Vd : E → ℝ := fun y => ε y * ∑ k, detCol (Function.update (colsD b ch.φ y) k
    (fderiv ℝ n₁ y (b k))) (n₂ y)
  set Vm : E → ℝ := fun y => ε y * vmix ch b (Wof ch n₁) (Wof ch n₂) y
  have hpt : ∀ y ∈ ch.U, L y = R y + 2 * Dv y + h * (Vd y - Vm y) := by
    intro y hy
    have hr := hreg y hy
    have hd₁ : DifferentiableAt ℝ ψ₁ y :=
      (h₁.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
    have hd₂ : DifferentiableAt ℝ ψ₂ y :=
      (h₂.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
    have hP := hdensP_normal b hE hN hinj hy hr hd₁ hd₂
    have hT := trace_shapeEnd_sq hE hN hy hr
    have hDz := divB_zVec b hN hy hr
    have hzv := zVec_eq b hN hy hr
    have hVd : ∑ k, detCol (Function.update (colsD b ch.φ y) k (fderiv ℝ n₁ y (b k))) (n₂ y) =
        ψ₁ y * ψ₂ y * H0C ch N y * (‖(N (ch.φ y)).1‖ * chartDet ch N b y) :=
      sum_detCol_normal b hE hN hy hr hd₁ (ψ₂ y)
    have hχd : DifferentiableAt ℝ χ y := hd₁.mul hd₂
    have hDv : Dv y = χ y * divB b (zVec ch N b) y + fderiv ℝ χ y (zVec ch N b y) :=
      divB_smul b hχd ((hzA y hy).differentiableAt one_ne_zero)
    have hfχ : fderiv ℝ χ y = ψ₁ y • fderiv ℝ ψ₂ y + ψ₂ y • fderiv ℝ ψ₁ y := fderiv_fun_mul hd₁ hd₂
    have hα : alphaC ch N y = alphaN ch N y := alphaC_eq_alphaN hN hy
    have hσ := sigmaH_eq b hN hy
    have hε : ε y * chartDet ch N b y = |chartDet ch N b y| := by
      rw [← sign_mul_self (chartDet ch N b y)]; rfl
    have hlast : sigmaHDensity ch N b y * (ψ₁ y * ψ₂ y) * H0C ch N y * (H0C ch N y - h) = 0 := by
      by_cases hyK : y ∈ K
      · rw [hH y hyK, sub_self, mul_zero]
      · simp [ψ₁, h₁0 y hy hyK]
    simp only [L, R, Dv, Vd, Vm] at *
    rw [hP, hDv, hfχ, hDz, hzv, hVd, hT]
    simp only [add_apply, smul_apply, map_smul,
      smul_eq_mul, qC, hα, ZalphaC]
    rw [gradPair]
    simp only [horDer]
    rw [hσ] at hlast ⊢
    have hε' : ε y * (ψ₁ y * ψ₂ y * H0C ch N y * (‖(N (ch.φ y)).1‖ * chartDet ch N b y)) =
        |chartDet ch N b y| * ‖(N (ch.φ y)).1‖ * (ψ₁ y * ψ₂ y) * H0C ch N y := by
      rw [← hε]; ring
    rw [hε']
    linear_combination hlast
  -- integrability
  have hregU : ∀ y ∈ ch.U, y ∈ {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} := fun y hy => ⟨hy, hreg y hy⟩
  have hRc : ContinuousOn R ch.U := by
    have hg := (continuousOn_gradPair hE hN ((h₁.of_le (by norm_num)).mono fun y hy => hy.1)
      ((h₂.of_le (by norm_num)).mono fun y hy => hy.1)).mono hregU
    have hq := (continuousOn_qC hE hN).mono hregU
    exact (continuousOn_sigmaHDensity hN b).mul (hg.sub ((hq.mul h₁.continuousOn).mul h₂.continuousOn))
  have hR0 : ∀ y ∈ ch.U, y ∉ K → R y = 0 := by
    intro y hy hyK
    simp only [R, gradPair_eq_zero_of_eventually (hev₂ y hy hyK), h₂0 y hy hyK, mul_zero, sub_zero]
  have hDc : ContinuousOn Dv ch.U := by
    have hD := hFl.continuousOn_fderiv_of_isOpen ch.isOpen le_rfl
    exact continuousOn_finsetSum _ fun k _ =>
      (LinearMap.continuous_of_finiteDimensional (b.coord k)).comp_continuousOn
        (hD.clm_apply continuousOn_const)
  have hD0 : ∀ y ∈ ch.U, y ∉ K → Dv y = 0 := by
    intro y hy hyK
    have hev : (fun x => χ x • zVec ch N b x) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(ch.isOpen.sdiff hK.isClosed).mem_nhds ⟨hy, hyK⟩] with z hz
      exact hFl0 z hz.1 hz.2
    rw [show Dv y = divB b (fun _ => (0 : E)) y from divB_congr b hev]
    simp [divB]
  have hε : ContinuousOn ε ch.U := continuousOn_orientC hN b
  have hDφ : ContinuousOn (fderiv ℝ ch.φ) ch.U :=
    ch.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen (by norm_num)
  have hDn : ContinuousOn (fderiv ℝ n₁) ch.U := hn₁.continuousOn_fderiv_of_isOpen ch.isOpen (by norm_num)
  have hVdc : ContinuousOn Vd ch.U := by
    refine hε.mul (continuousOn_finsetSum _ fun k _ => continuousOn_detCol (fun j => ?_)
      hn₂.continuousOn)
    by_cases hjk : j = k
    · rw [hjk]; simp only [Function.update_self]
      exact hDn.clm_apply continuousOn_const
    · simp only [Function.update_of_ne hjk, colsD]
      exact hDφ.clm_apply continuousOn_const
  have hVd0 : ∀ y ∈ ch.U, y ∉ K → Vd y = 0 := by
    intro y hy hyK
    simp [Vd, n₂, ψ₂, h₂0 y hy hyK]
  have hU1 : ContDiffOn ℝ 1 (Wof ch n₁ ∘ ch.φ) ch.U := contDiffOn_Wof_comp hinj (hn₁.of_le (by norm_num))
  have hU2 : ContDiffOn ℝ 1 (Wof ch n₂ ∘ ch.φ) ch.U := contDiffOn_Wof_comp hinj (hn₂.of_le (by norm_num))
  have hVmc : ContinuousOn Vm ch.U := by
    have h0 := (continuousOn_vmixr' b hU1 hU2).comp
      ((continuous_const.prodMk continuous_id).continuousOn (s := ch.U) (f := fun y : E => ((0 : ℝ), y)))
      (fun y hy => (⟨mem_univ _, hy⟩ : ((0 : ℝ), y) ∈ univ ×ˢ ch.U))
    refine hε.mul (h0.congr fun y _ => ?_)
    simp [vmixr, vmix]
  have hVm0 : ∀ y ∈ ch.U, y ∉ K → Vm y = 0 := by
    intro y hy hyK
    have hn20 : n₂ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hev₂ y hy hyK] with z hz
      simp [n₂, hz]
    have hB : vB ch (Wof ch n₂) b y = 0 := by
      ext k j
      simp [vB, fderiv_Wof_comp hinj n₂ hy, hn20.fderiv_eq]
    simp [Vm, vmix, Wof_apply hinj _ hy, hn20.self_of_nhds, hB]
  have iR := integrableOn_of_continuousOn_zero_off μ ch.isOpen hK hKU hRc hR0
  have iD := integrableOn_of_continuousOn_zero_off μ ch.isOpen hK hKU hDc hD0
  have iVd := integrableOn_of_continuousOn_zero_off μ ch.isOpen hK hKU hVdc hVd0
  have iVm := integrableOn_of_continuousOn_zero_off μ ch.isOpen hK hKU hVmc hVm0
  have hDint : ∫ y in ch.U, Dv y ∂μ = 0 := integral_divB_eq_zero b μ ch.isOpen hK hKU hFl hFl0
  have hVint : ∫ y in ch.U, Vm y ∂μ = ∫ y in ch.U, Vd y ∂μ :=
    integral_orient_vmix_eq b μ hN hinj hn₁ (hn₂.of_le (by norm_num)) hK hKU
      fun y hy hyK => by simp [n₂, ψ₂, h₂0 y hy hyK]
  have i1 : IntegrableOn (fun y => R y + 2 * Dv y) ch.U μ := iR.add (iD.const_mul 2)
  have i2 : IntegrableOn (fun y => h * (Vd y - Vm y)) ch.U μ := (iVd.sub iVm).const_mul h
  have i3 : IntegrableOn (fun y => 2 * Dv y) ch.U μ := iD.const_mul 2
  have i4 : IntegrableOn (fun y => Vd y - Vm y) ch.U μ := iVd.sub iVm
  show ∫ y in ch.U, L y ∂μ = ∫ y in ch.U, R y ∂μ
  rw [setIntegral_congr_fun hUm hpt, integral_add i1 i2, integral_add iR i3, integral_const_mul,
    integral_const_mul, integral_sub iVd iVm, hDint, hVint]
  ring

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

/-- The speed along the chart is `C²` when `W∘φ` and `N∘φ` are. -/
lemma contDiffOn_speed (hreg : ∀ y ∈ ch.U, (N (ch.φ y)).1 ≠ 0)
    (h2N : ContDiffOn ℝ 2 (N ∘ ch.φ) ch.U) {W : V × ℝ → V × ℝ}
    (hW : ContDiffOn ℝ 2 (W ∘ ch.φ) ch.U) :
    ContDiffOn ℝ 2 (fun x => speedFn N W (ch.φ x)) ch.U := by
  intro y hy
  have hNφ : ContDiffAt ℝ 2 (N ∘ ch.φ) y := h2N.contDiffAt (ch.isOpen.mem_nhds hy)
  have hWφ : ContDiffAt ℝ 2 (W ∘ ch.φ) y := hW.contDiffAt (ch.isOpen.mem_nhds hy)
  have hφ : ContDiffAt ℝ 2 ch.φ y := ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  have hn : ContDiffAt ℝ 2 (fun z => ‖(N (ch.φ z)).1‖) y :=
    (contDiffAt_norm ℝ (hreg y hy)).comp y hNφ.fst
  have hg : ContDiffAt ℝ 2 (fun z => g1pair (ofProd (ch.φ z)) (N (ch.φ z)) (W (ch.φ z))) y := by
    have : (fun z => g1pair (ofProd (ch.φ z)) (N (ch.φ z)) (W (ch.φ z))) = fun z =>
        inner ℝ (N (ch.φ z)).1 (W (ch.φ z)).1 + (N (ch.φ z)).2 *
          ((W (ch.φ z)).2 + inner ℝ (I • (ch.φ z).1) (W (ch.φ z)).1) := by
      funext z; rw [g1pair_eq]; simp [Θc, rip_eq_real_inner]
    rw [this]
    exact (hNφ.fst.inner ℝ hWφ.fst).add (hNφ.snd.mul (hWφ.snd.add
      ((hφ.fst.const_smul I).inner ℝ hWφ.fst)))
  have : (fun x => speedFn N W (ch.φ x)) = fun z =>
      g1pair (ofProd (ch.φ z)) (N (ch.φ z)) (W (ch.φ z)) * (‖(N (ch.φ z)).1‖)⁻¹ := by
    funext z; rw [speedFn, div_eq_mul_inv]
  rw [this]
  exact (hg.mul (hn.inv (norm_ne_zero_iff.mpr (hreg y hy)))).contDiffWithinAt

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

/-- **CKL-JS Proposition 2.9 in one chart.** In an injective chart whose domain is noncharacteristic,
with `N∘φ ∈ C²`, for fields with `W_i∘φ ∈ C²` vanishing off a compact `K` of the chart domain on which
`H₀ ≡ h`: `∫ (b(W₁,W₂) − h ε v_{W₁W₂}) = ∫ |G| (⟨∇φ_{W₁}, ∇φ_{W₂}⟩ − q φ_{W₁}φ_{W₂})`. -/
theorem chart_pairing (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    (hinj : InjOn ch.φ ch.U) (hreg : ∀ y ∈ ch.U, (N (ch.φ y)).1 ≠ 0)
    (h2N : ContDiffOn ℝ 2 (N ∘ ch.φ) ch.U) {W₁ W₂ : V × ℝ → V × ℝ}
    (hW₁ : ContDiffOn ℝ 2 (W₁ ∘ ch.φ) ch.U) (hW₂ : ContDiffOn ℝ 2 (W₂ ∘ ch.φ) ch.U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U)
    (hW₁0 : ∀ y ∈ ch.U, y ∉ K → W₁ (ch.φ y) = 0) (hW₂0 : ∀ y ∈ ch.U, y ∉ K → W₂ (ch.φ y) = 0)
    {h : ℝ} (hH : ∀ y ∈ K, H0C ch N y = h) :
    ∫ y in ch.U, (hdensP ch b W₁ W₂ y - h * (orientC ch N b y * vmix ch b W₁ W₂ y)) ∂μ =
      ∫ y in ch.U, sigmaHDensity ch N b y * (gradPair ch N (speedFn N W₁) (speedFn N W₂) y -
        qC ch N y * speedFn N W₁ (ch.φ y) * speedFn N W₂ (ch.φ y)) ∂μ := by
  have hUm : MeasurableSet ch.U := ch.isOpen.measurableSet
  set ε := orientC ch N b
  set ψ₁ : E → ℝ := fun x => speedFn N W₁ (ch.φ x)
  set ψ₂ : E → ℝ := fun x => speedFn N W₂ (ch.φ x)
  have hψ₁ : ContDiffOn ℝ 2 ψ₁ ch.U := contDiffOn_speed hreg h2N hW₁
  have hψ₂ : ContDiffOn ℝ 2 ψ₂ ch.U := contDiffOn_speed hreg h2N hW₂
  have hψ0 : ∀ {W : V × ℝ → V × ℝ}, (∀ y ∈ ch.U, y ∉ K → W (ch.φ y) = 0) →
      ∀ y ∈ ch.U, y ∉ K → speedFn N W (ch.φ y) = 0 := by
    intro W hW y hy hyK
    simp [speedFn, hW y hy hyK, g1pair_eq, Θc]
  set n₁ : E → V × ℝ := fun x => ψ₁ x • nuHor ch N x
  set n₂ : E → V × ℝ := fun x => ψ₂ x • nuHor ch N x
  have hν2 := contDiffOn_nuHor_two hN hreg h2N
  have hn₁ : ContDiffOn ℝ 2 n₁ ch.U := hψ₁.smul hν2
  have hn₂ : ContDiffOn ℝ 2 n₂ ch.U := hψ₂.smul hν2
  set t₁ : E → V × ℝ := fun x => W₁ (ch.φ x) - n₁ x
  set t₂ : E → V × ℝ := fun x => W₂ (ch.φ x) - n₂ x
  have ht₁ : ContDiffOn ℝ 1 t₁ ch.U := (hW₁.sub hn₁).of_le (by norm_num)
  have ht₂ : ContDiffOn ℝ 1 t₂ ch.U := (hW₂.sub hn₂).of_le (by norm_num)
  have htan : ∀ {W : V × ℝ → V × ℝ}, ∀ x ∈ ch.U,
      g1pair (ofProd (ch.φ x)) (N (ch.φ x)) (W (ch.φ x) - speedFn N W (ch.φ x) • nuHor ch N x) = 0 := by
    intro W x hx
    have hn : ‖(N (ch.φ x)).1‖ ≠ 0 := norm_ne_zero_iff.mpr (hreg x hx)
    rw [← g1Lin_apply, map_sub, map_smul, g1Lin_apply, g1Lin_apply, nuHor_apply,
      g1pair_hor_nu (hreg x hx), rip_nuC_self (hreg x hx), speedFn, smul_eq_mul]
    field_simp
    ring
  set ξ₁ := tanCoord b ch N t₁
  set ξ₂ := tanCoord b ch N t₂
  have hξ₁ : ContDiffOn ℝ 1 ξ₁ ch.U := contDiffOn_tanCoord b hN ht₁
  have hξ₂ : ContDiffOn ℝ 1 ξ₂ ch.U := contDiffOn_tanCoord b hN ht₂
  have hu₁ : ∀ x ∈ ch.U, fderiv ℝ ch.φ x (ξ₁ x) = t₁ x := fun x hx =>
    fderiv_tanCoord b hN hx (htan x hx)
  have hu₂ : ∀ x ∈ ch.U, fderiv ℝ ch.φ x (ξ₂ x) = t₂ x := fun x hx =>
    fderiv_tanCoord b hN hx (htan x hx)
  have ht0 : ∀ {W : V × ℝ → V × ℝ}, (∀ y ∈ ch.U, y ∉ K → W (ch.φ y) = 0) →
      ∀ y ∈ ch.U, y ∉ K → W (ch.φ y) - speedFn N W (ch.φ y) • nuHor ch N y = 0 := by
    intro W hW y hy hyK
    rw [hW y hy hyK, hψ0 hW y hy hyK, zero_smul, sub_zero]
  have hξ₁0 : ∀ y ∈ ch.U, y ∉ K → ξ₁ y = 0 := fun y hy hyK => tanCoord_zero b (ht0 hW₁0 y hy hyK)
  have hξ₂0 : ∀ y ∈ ch.U, y ∉ K → ξ₂ y = 0 := fun y hy hyK => tanCoord_zero b (ht0 hW₂0 y hy hyK)
  set u₁ : E → V × ℝ := fun x => fderiv ℝ ch.φ x (ξ₁ x)
  set u₂ : E → V × ℝ := fun x => fderiv ℝ ch.φ x (ξ₂ x)
  have hu₁C : ContDiffOn ℝ 1 u₁ ch.U := ht₁.congr fun x hx => hu₁ x hx
  have hu₂C : ContDiffOn ℝ 1 u₂ ch.U := ht₂.congr fun x hx => hu₂ x hx
  set w₂ : E → V × ℝ := W₂ ∘ ch.φ
  -- the densities and their regularity
  set HD : (V × ℝ → V × ℝ) → (V × ℝ → V × ℝ) → E → ℝ := fun U W y =>
    hdensP ch b U W y - h * (ε y * vmix ch b U W y)
  have hcomp : ∀ {g : E → V × ℝ}, ContDiffOn ℝ 1 g ch.U → ContDiffOn ℝ 1 (Wof ch g ∘ ch.φ) ch.U :=
    fun hg => contDiffOn_Wof_comp hinj hg
  have hG : ∀ y ∈ ch.U, gdens0 ch b y ≠ 0 := fun y hy => gdens0_ne_zero b hN hy (hreg y hy)
  have hHDc : ∀ {U W : V × ℝ → V × ℝ}, ContDiffOn ℝ 1 (U ∘ ch.φ) ch.U →
      ContDiffOn ℝ 1 (W ∘ ch.φ) ch.U → ContinuousOn (HD U W) ch.U := fun hU hW =>
    (continuousOn_hdensP' b hU hW hG).sub (continuousOn_const.mul
      ((continuousOn_orientC hN b).mul (continuousOn_vmix' b hU hW)))
  have hHD0 : ∀ {g : E → V × ℝ} (W : V × ℝ → V × ℝ), (∀ y ∈ ch.U, y ∉ K → g y = 0) →
      ∀ y ∈ ch.U, y ∉ K → HD (Wof ch g) W y = 0 := by
    intro g W hg y hy hyK
    have hev : (Wof ch g ∘ ch.φ) =ᶠ[𝓝 y] ((0 : V × ℝ → V × ℝ) ∘ ch.φ) := by
      filter_upwards [(ch.isOpen.sdiff hK.isClosed).mem_nhds ⟨hy, hyK⟩] with z hz
      simp [Wof_apply hinj g hz.1, hg z hz.1 hz.2]
    obtain ⟨e1, e2, -, -⟩ := densities_eq_zero_of_eventually b hev W
    simp [HD, e1, e2]
  -- the pointwise decomposition
  have hdiff : ∀ {g : E → V × ℝ}, ContDiffOn ℝ 1 g ch.U → ∀ y ∈ ch.U,
      DifferentiableAt ℝ (Wof ch g ∘ ch.φ) y := fun hg y hy =>
    ((hcomp hg).contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt one_ne_zero
  have hpt : ∀ y ∈ ch.U, HD W₁ W₂ y = HD (Wof ch n₁) (Wof ch n₂) y + HD (Wof ch u₂) (Wof ch n₁) y +
      HD (Wof ch u₁) (Wof ch w₂) y := by
    intro y hy
    have hn₁1 : ContDiffOn ℝ 1 n₁ ch.U := hn₁.of_le (by norm_num)
    have hn₂1 : ContDiffOn ℝ 1 n₂ ch.U := hn₂.of_le (by norm_num)
    have hev1 : (W₁ ∘ ch.φ) =ᶠ[𝓝 y] ((Wof ch n₁ + Wof ch u₁) ∘ ch.φ) := by
      filter_upwards [ch.isOpen.mem_nhds hy] with z hz
      simp only [Function.comp_apply, Pi.add_apply, Wof_apply hinj _ hz, u₁, hu₁ z hz, t₁]
      abel
    have hev2 : (W₂ ∘ ch.φ) =ᶠ[𝓝 y] (Wof ch w₂ ∘ ch.φ) := by
      filter_upwards [ch.isOpen.mem_nhds hy] with z hz
      simp [Wof_apply hinj _ hz, w₂]
    have hev3 : (Wof ch w₂ ∘ ch.φ) =ᶠ[𝓝 y] ((Wof ch n₂ + Wof ch u₂) ∘ ch.φ) := by
      filter_upwards [ch.isOpen.mem_nhds hy] with z hz
      simp only [Function.comp_apply, Pi.add_apply, Wof_apply hinj _ hz, u₂, hu₂ z hz, t₂, w₂]
      abel
    obtain ⟨c1, c2⟩ := densities_congr b hev1 hev2
    have hA := hdensP_add_left (b := b) (W := Wof ch w₂) (hdiff hn₁1 y hy) (hdiff hu₁C y hy)
    have hA' := vmix_add_left (b := b) (W := Wof ch w₂) (hdiff hn₁1 y hy) (hdiff hu₁C y hy)
    obtain ⟨c3, c4⟩ := densities_congr b (U := Wof ch n₁) (U' := Wof ch n₁)
      (Eventually.of_forall fun _ => rfl) hev3
    have hB := hdensP_add_left (b := b) (W := Wof ch n₁) (hdiff hn₂1 y hy) (hdiff hu₂C y hy)
    have hB' := vmix_add_left (b := b) (W := Wof ch n₁) (hdiff hn₂1 y hy) (hdiff hu₂C y hy)
    simp only [HD]
    rw [c1, c2, hA, hA', c3, c4, hdensP_comm (Wof ch n₁), vmix_comm (Wof ch n₁), hB, hB',
      hdensP_comm (Wof ch n₂), vmix_comm (Wof ch n₂)]
    ring
  -- integrability of the three pieces
  have hn₁1 : ContDiffOn ℝ 1 n₁ ch.U := hn₁.of_le (by norm_num)
  have hn₂1 : ContDiffOn ℝ 1 n₂ ch.U := hn₂.of_le (by norm_num)
  have hw₂1 : ContDiffOn ℝ 1 w₂ ch.U := hW₂.of_le (by norm_num)
  have hn₁0 : ∀ y ∈ ch.U, y ∉ K → n₁ y = 0 := fun y hy hyK => by
    simp [n₁, ψ₁, hψ0 hW₁0 y hy hyK]
  have hu₁0 : ∀ y ∈ ch.U, y ∉ K → u₁ y = 0 := fun y hy hyK => by simp [u₁, hξ₁0 y hy hyK]
  have hu₂0 : ∀ y ∈ ch.U, y ∉ K → u₂ y = 0 := fun y hy hyK => by simp [u₂, hξ₂0 y hy hyK]
  have i1 := integrableOn_of_continuousOn_zero_off μ ch.isOpen hK hKU
    (hHDc (hcomp hn₁1) (hcomp hn₂1)) (hHD0 (Wof ch n₂) hn₁0)
  have i2 := integrableOn_of_continuousOn_zero_off μ ch.isOpen hK hKU
    (hHDc (hcomp hu₂C) (hcomp hn₁1)) (hHD0 (Wof ch n₁) hu₂0)
  have i3 := integrableOn_of_continuousOn_zero_off μ ch.isOpen hK hKU
    (hHDc (hcomp hu₁C) (hcomp hw₂1)) (hHD0 (Wof ch w₂) hu₁0)
  have v1 := integral_hd_normal b μ hE hN hinj hreg h2N (f₁ := speedFn N W₁) (f₂ := speedFn N W₂)
    hψ₁ hψ₂ hK hKU (hψ0 hW₁0) (hψ0 hW₂0) hH
  have v2 := integral_hd_tangent b μ hE hN hinj hreg (w := n₁) (ξ := ξ₂) hn₁ hξ₂ hK hKU hξ₂0 hH
  have v3 := integral_hd_tangent b μ hE hN hinj hreg (w := w₂) (ξ := ξ₁) hW₂ hξ₁ hK hKU hξ₁0 hH
  show ∫ y in ch.U, HD W₁ W₂ y ∂μ = _
  have i12 : IntegrableOn (fun y => HD (Wof ch n₁) (Wof ch n₂) y + HD (Wof ch u₂) (Wof ch n₁) y)
      ch.U μ := i1.add i2
  rw [setIntegral_congr_fun hUm hpt, integral_add i12 i3, integral_add i1 i2]
  have e1 : ∫ y in ch.U, HD (Wof ch n₁) (Wof ch n₂) y ∂μ = _ := v1
  have e2 : ∫ y in ch.U, HD (Wof ch u₂) (Wof ch n₁) y ∂μ = 0 := v2
  have e3 : ∫ y in ch.U, HD (Wof ch u₁) (Wof ch w₂) y ∂μ = 0 := v3
  rw [e1, e2, e3, add_zero, add_zero]

end ChartPairing

end PansuC2
