/-
**CKL-JS Proposition 2.9 in one chart for `C²` hypersurfaces** (the `C²` route).

The `C³`-route form of this identity (`PairingChart.lean`) assumes `N∘φ ∈ C²`, which is used only to make the normal fields
`n_i = ψ_i ν̃` `C²` in two integrated identities, both of which hold for an *arbitrary* `C²` field in the
relevant slot:

* `integral_orient_vmix_eq` (Cartan for `φ + rV₁`, `V₁ ∈ C²`);
* `integral_hd_tangent` (`∫ (b(Dφξ, w) − hεv_{Dφξ,w}) = 0`, `w ∈ C²`).

Both sides are integrals of densities that depend on the approximated field only through its 1-jet, with
jointly continuous coefficients (`hdJ`, `vmixJ`: the densities with `(W∘φ, D(W∘φ))(y)` replaced by a free
jet `(v, L)`). Approximating the field in `C¹` with the chart fixed (`FieldApprox.lean`) gives
`integral_orient_vmix_eq_C1`, `integral_hd_tangent_C1`, hence `integral_hd_normal_C1` and
`chart_pairing_C2`: the single-chart local pairing with `N∘φ ∈ C¹` only. The chart is never perturbed, so
`H₀` is never perturbed either (no remainder `(H₀^{(j)} − h)R_j`, no CKL-JS Lemma 2.8).
-/
module

public import PansuC2.ChartLocality
public import PansuC2.FieldApprox
public import PansuC2.PairingAlgebra
public import PansuC2.PairingChart
public import PansuC2.PairingNormal
public import PansuC2.WeakCalculus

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

/-! ### Jet forms of the densities in the second field -/

section Jet

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- `gB` with `(W∘φ, D(W∘φ))(y)` replaced by a jet `(v, L)`. -/
def gBJ (v : V × ℝ) (L : E →L[ℝ] V × ℝ) (a : Fin 𝔪) : Fin (𝔪 + 1) → Fin (𝔪 + 1) → ℝ :=
  fun r c => coordMat (vecCons ((0 : V), -rip (I • v.1) (eV a)) fun j => L (b j)) r c

/-- `vB` with `D(W∘φ)(y)` replaced by `L`. -/
def vBJ (L : E →L[ℝ] V × ℝ) : Fin 𝔪 → Fin 𝔪 → ℝ := fun k j => rip (eV k) (L (b j)).1

variable (ch : C2Chart E S)

/-- `gdot` in jet form. -/
def gdotJ (y : E) (v : V × ℝ) (L : E →L[ℝ] V × ℝ) : V :=
  ∑ a, (-(fderiv ℝ detP (gA ch b a y) (gBJ b v L a))) • eV a

/-- `gmix U ·` in jet form. -/
def gmixJ (U : V × ℝ → V × ℝ) (y : E) (v : V × ℝ) (L : E →L[ℝ] V × ℝ) : V :=
  ∑ a, (-(fderiv ℝ (fderiv ℝ detP) (gA ch b a y) (gB ch U b a y) (gBJ b v L a))) • eV a

/-- `hdensP U ·` in jet form. -/
def hdJ (U : V × ℝ → V × ℝ) (y : E) (v : V × ℝ) (L : E →L[ℝ] V × ℝ) : ℝ :=
  (rip (gdot ch b U y) (gdotJ b ch y v L) + rip (gdens0 ch b y) (gmixJ b ch U y v L)) /
      ‖gdens0 ch b y‖ -
    rip (gdens0 ch b y) (gdot ch b U y) * rip (gdens0 ch b y) (gdotJ b ch y v L) / ‖gdens0 ch b y‖ ^ 3

/-- `vmix U ·` in jet form. -/
def vmixJ (U : V × ℝ → V × ℝ) (y : E) (v : V × ℝ) (L : E →L[ℝ] V × ℝ) : ℝ :=
  (U (ch.φ y)).2 * fderiv ℝ detP (vA ch b y) (vBJ b L) +
    v.2 * fderiv ℝ detP (vA ch b y) (vB ch U b y) +
    (ch.φ y).2 * fderiv ℝ (fderiv ℝ detP) (vA ch b y) (vB ch U b y) (vBJ b L)

variable {ch}

lemma hdensP_eq_J (U W : V × ℝ → V × ℝ) (y : E) :
    hdensP ch b U W y = hdJ b ch U y (W (ch.φ y)) (fderiv ℝ (W ∘ ch.φ) y) := rfl

lemma vmix_eq_J (U W : V × ℝ → V × ℝ) (y : E) :
    vmix ch b U W y = vmixJ b ch U y (W (ch.φ y)) (fderiv ℝ (W ∘ ch.φ) y) := rfl

lemma hdensP_Wof_eq_J (hinj : InjOn ch.φ ch.U) (U : V × ℝ → V × ℝ) (w : E → V × ℝ) {y : E}
    (hy : y ∈ ch.U) : hdensP ch b U (Wof ch w) y = hdJ b ch U y (w y) (fderiv ℝ w y) := by
  rw [hdensP_eq_J, Wof_apply hinj w hy, fderiv_Wof_comp hinj w hy]

lemma vmix_Wof_eq_J (hinj : InjOn ch.φ ch.U) (U : V × ℝ → V × ℝ) (w : E → V × ℝ) {y : E}
    (hy : y ∈ ch.U) : vmix ch b U (Wof ch w) y = vmixJ b ch U y (w y) (fderiv ℝ w y) := by
  rw [vmix_eq_J, Wof_apply hinj w hy, fderiv_Wof_comp hinj w hy]

/-! #### Continuity of the jet forms -/

variable {b}

omit [FiniteDimensional ℝ E] in
lemma continuous_gBJ (a : Fin 𝔪) :
    Continuous (fun p : (V × ℝ) × (E →L[ℝ] V × ℝ) => gBJ b p.1 p.2 a) := by
  rw [← continuousOn_univ]
  refine continuousOn_coordMat_entry fun col => ?_
  cases col using Fin.cases with
  | zero =>
    simp only [Matrix.cons_val_zero]
    exact continuousOn_const.prodMk (ContinuousOn.rip_left (continuousOn_const.smul
      continuous_fst.fst.continuousOn) continuousOn_const).neg
  | succ j =>
    simp only [Matrix.cons_val_succ]
    exact (continuous_snd.clm_apply continuous_const).continuousOn

omit [FiniteDimensional ℝ E] in
lemma continuous_vBJ : Continuous (fun L : E →L[ℝ] V × ℝ => vBJ b L) := by
  rw [← continuousOn_univ]
  refine continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun j => ?_
  exact ContinuousOn.rip_const ((continuous_id.clm_apply continuous_const).fst.continuousOn) (eV k)

lemma continuousOn_hdJ {U : V × ℝ → V × ℝ} (hU : ContDiffOn ℝ 1 (U ∘ ch.φ) ch.U)
    (hG : ∀ y ∈ ch.U, gdens0 ch b y ≠ 0) :
    ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => hdJ b ch U q.1 q.2.1 q.2.2)
      (ch.U ×ˢ univ) := by
  have hD : Continuous (fderiv ℝ (detP (k := 𝔪 + 1))) :=
    (contDiff_detP (n := 1)).continuous_fderiv (by norm_num)
  have hDD : Continuous (fderiv ℝ (fderiv ℝ (detP (k := 𝔪 + 1)))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hfst : MapsTo (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => q.1) (ch.U ×ˢ univ) ch.U :=
    fun q hq => hq.1
  have hgA : ∀ a, ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => gA ch b a q.1)
      (ch.U ×ˢ univ) := fun a => (continuousOn_gA b a).comp continuousOn_fst hfst
  have hgB : ∀ a, ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => gB ch U b a q.1)
      (ch.U ×ˢ univ) := fun a => (continuousOn_gB' b hU a).comp continuousOn_fst hfst
  have hgBJ : ∀ a, ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => gBJ b q.2.1 q.2.2 a)
      (ch.U ×ˢ univ) := fun a => ((continuous_gBJ a).comp continuous_snd).continuousOn
  have hdU : ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => gdot ch b U q.1)
      (ch.U ×ˢ univ) := continuousOn_finsetSum _ fun a _ =>
    (((hD.comp_continuousOn (hgA a)).clm_apply (hgB a)).neg).smul continuousOn_const
  have hdW : ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => gdotJ b ch q.1 q.2.1 q.2.2)
      (ch.U ×ˢ univ) := continuousOn_finsetSum _ fun a _ =>
    (((hD.comp_continuousOn (hgA a)).clm_apply (hgBJ a)).neg).smul continuousOn_const
  have hm : ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => gmixJ b ch U q.1 q.2.1 q.2.2)
      (ch.U ×ˢ univ) := continuousOn_finsetSum _ fun a _ =>
    ((((hDD.comp_continuousOn (hgA a)).clm_apply (hgB a)).clm_apply (hgBJ a)).neg).smul
      continuousOn_const
  have hG0 : ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => gdens0 ch b q.1)
      (ch.U ×ˢ univ) := (continuousOn_gdens0' (ch := ch) b).comp continuousOn_fst hfst
  have hn : ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => ‖gdens0 ch b q.1‖)
      (ch.U ×ˢ univ) := hG0.norm
  have hn0 : ∀ q ∈ ch.U ×ˢ (univ : Set ((V × ℝ) × (E →L[ℝ] V × ℝ))), ‖gdens0 ch b q.1‖ ≠ 0 :=
    fun q hq => norm_ne_zero_iff.mpr (hG q.1 hq.1)
  exact (((ContinuousOn.rip_left hdU hdW).add (ContinuousOn.rip_left hG0 hm)).div hn hn0).sub
    (((ContinuousOn.rip_left hG0 hdU).mul (ContinuousOn.rip_left hG0 hdW)).div (hn.pow 3)
      fun q hq => pow_ne_zero 3 (hn0 q hq))

lemma continuousOn_vmixJ {U : V × ℝ → V × ℝ} (hU : ContDiffOn ℝ 1 (U ∘ ch.φ) ch.U) :
    ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => vmixJ b ch U q.1 q.2.1 q.2.2)
      (ch.U ×ˢ univ) := by
  have hD : Continuous (fderiv ℝ (detP (k := 𝔪))) :=
    (contDiff_detP (n := 1)).continuous_fderiv (by norm_num)
  have hDD : Continuous (fderiv ℝ (fderiv ℝ (detP (k := 𝔪)))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hfst : MapsTo (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => q.1) (ch.U ×ˢ univ) ch.U :=
    fun q hq => hq.1
  have hvA := (continuousOn_vA (ch := ch) b).comp continuousOn_fst hfst
  have hvB := (continuousOn_vB' b hU).comp continuousOn_fst hfst
  have hvBJ : ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => vBJ b q.2.2) (ch.U ×ˢ univ) :=
    (continuous_vBJ.comp continuous_snd.snd).continuousOn
  have hU0 : ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => (U (ch.φ q.1)).2)
      (ch.U ×ˢ univ) := (hU.continuousOn.comp continuousOn_fst hfst).snd
  have hφ0 : ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => (ch.φ q.1).2) (ch.U ×ˢ univ) :=
    (ch.contDiff.continuousOn.comp continuousOn_fst hfst).snd
  exact ((hU0.mul ((hD.comp_continuousOn hvA).clm_apply hvBJ)).add
    (continuous_snd.fst.snd.continuousOn.mul ((hD.comp_continuousOn hvA).clm_apply hvB))).add
    (hφ0.mul (((hDD.comp_continuousOn hvA).clm_apply hvB).clm_apply hvBJ))

/-! #### Vanishing where the first field vanishes -/

lemma hdJ_eq_zero {U : V × ℝ → V × ℝ} {y : E}
    (h : (U ∘ ch.φ) =ᶠ[𝓝 y] ((0 : V × ℝ → V × ℝ) ∘ ch.φ)) (v : V × ℝ) (L : E →L[ℝ] V × ℝ) :
    hdJ b ch U y v L = 0 := by
  have hg : ∀ a, gB ch U b a y = 0 := fun a => (gB_congr b h a).trans (gB_zero b a y)
  have hd : gdot ch b U y = 0 := by simp [gdot, hg]
  simp [hdJ, gmixJ, hg, hd]

lemma vmixJ_eq_zero {U : V × ℝ → V × ℝ} {y : E}
    (h : (U ∘ ch.φ) =ᶠ[𝓝 y] ((0 : V × ℝ → V × ℝ) ∘ ch.φ)) (v : V × ℝ) (L : E →L[ℝ] V × ℝ) :
    vmixJ b ch U y v L = 0 := by
  have hv : vB ch U b y = 0 := (vB_congr b h).trans (vB_zero b y)
  have hU0 : U (ch.φ y) = 0 := h.eq_of_nhds
  simp [vmixJ, hv, hU0]

end Jet

/-! ### The two integrated identities for `C¹` fields -/

section C1

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

lemma eventually_Wof_zero (hinj : InjOn ch.φ ch.U) {g : E → V × ℝ} {K : Set E} (hK : IsCompact K)
    (hg0 : ∀ y ∈ ch.U, y ∉ K → g y = 0) {y : E} (hy : y ∈ ch.U) (hyK : y ∉ K) :
    (Wof ch g ∘ ch.φ) =ᶠ[𝓝 y] ((0 : V × ℝ → V × ℝ) ∘ ch.φ) := by
  filter_upwards [(ch.isOpen.sdiff hK.isClosed).mem_nhds ⟨hy, hyK⟩] with z hz
  simp [Wof_apply hinj g hz.1, hg0 z hz.1 hz.2]

/-- **`integral_orient_vmix_eq` for a `C¹` first field** (chart fixed, `V₁` approximated in `C¹`). -/
theorem integral_orient_vmix_eq_C1 (μ : Measure E) [μ.IsAddHaarMeasure] (hN : ChartNormal ch N)
    (hinj : InjOn ch.φ ch.U) {V₁ V₂ : E → V × ℝ} (h₁ : ContDiffOn ℝ 1 V₁ ch.U)
    (h₂ : ContDiffOn ℝ 1 V₂ ch.U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U)
    (h₂0 : ∀ y ∈ ch.U, y ∉ K → V₂ y = 0) :
    ∫ y in ch.U, orientC ch N b y * vmix ch b (Wof ch V₁) (Wof ch V₂) y ∂μ =
      ∫ y in ch.U, orientC ch N b y *
        ∑ k, detCol (Function.update (colsD b ch.φ y) k (fderiv ℝ V₁ y (b k))) (V₂ y) ∂μ := by
  have hUm := ch.isOpen.measurableSet
  have hU2 : ContDiffOn ℝ 1 (Wof ch V₂ ∘ ch.φ) ch.U := contDiffOn_Wof_comp hinj h₂
  have hfst : MapsTo (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => q.1) (ch.U ×ˢ univ) ch.U :=
    fun q hq => hq.1
  have hε := (continuousOn_orientC hN b).comp continuousOn_fst hfst
  -- the two jet densities
  have c1 : ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) =>
      orientC ch N b q.1 * vmixJ b ch (Wof ch V₂) q.1 q.2.1 q.2.2) (ch.U ×ˢ univ) :=
    hε.mul (continuousOn_vmixJ hU2)
  have c2 : ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => orientC ch N b q.1 *
      ∑ k, detCol (Function.update (colsD b ch.φ q.1) k (q.2.2 (b k))) (V₂ q.1)) (ch.U ×ˢ univ) := by
    refine hε.mul (continuousOn_finsetSum _ fun k _ => continuousOn_detCol (fun j => ?_)
      (h₂.continuousOn.comp continuousOn_fst hfst))
    by_cases hjk : j = k
    · subst hjk; simp only [Function.update_self]
      exact (continuous_snd.snd.clm_apply continuous_const).continuousOn
    · simp only [Function.update_of_ne hjk, colsD]
      exact ((ch.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen (by norm_num)).clm_apply
        continuousOn_const).comp continuousOn_fst hfst
  have z1 : ∀ y ∈ ch.U, y ∉ K → ∀ v L, orientC ch N b y * vmixJ b ch (Wof ch V₂) y v L = 0 :=
    fun y hy hyK v L => by
      rw [vmixJ_eq_zero (b := b) (eventually_Wof_zero hinj hK h₂0 hy hyK), mul_zero]
  have z2 : ∀ y ∈ ch.U, y ∉ K → ∀ (v : V × ℝ) (L : E →L[ℝ] V × ℝ), orientC ch N b y *
      ∑ k, detCol (Function.update (colsD b ch.φ y) k (L (b k))) (V₂ y) = 0 :=
    fun y hy hyK v L => by simp [h₂0 y hy hyK]
  have hL : ∀ g : E → V × ℝ, ∫ y in ch.U, orientC ch N b y * vmix ch b (Wof ch g) (Wof ch V₂) y ∂μ =
      ∫ y in ch.U, orientC ch N b y * vmixJ b ch (Wof ch V₂) y (g y) (fderiv ℝ g y) ∂μ := by
    intro g
    refine setIntegral_congr_fun hUm fun y hy => ?_
    rw [vmix_comm, vmix_Wof_eq_J b hinj _ g hy]
  rw [hL V₁]
  exact integral_jet_eq_of_smooth (F := V × ℝ) μ ch.isOpen hK hKU
    (Φ₁ := fun y v L => orientC ch N b y * vmixJ b ch (Wof ch V₂) y v L)
    (Φ₂ := fun y _ L => orientC ch N b y *
      ∑ k, detCol (Function.update (colsD b ch.φ y) k (L (b k))) (V₂ y)) c1 c2 z1 z2
    (fun g' hg' => by
      rw [← hL g']
      exact integral_orient_vmix_eq b μ hN hinj
        ((hg'.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn) h₂ hK hKU h₂0) h₁

/-- **`integral_hd_tangent` for a `C¹` second field** (chart fixed, `w` approximated in `C¹`). -/
theorem integral_hd_tangent_C1 (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    (hinj : InjOn ch.φ ch.U) (hreg : ∀ y ∈ ch.U, (N (ch.φ y)).1 ≠ 0) {w : E → V × ℝ}
    {ξ : E → E} (hw : ContDiffOn ℝ 1 w ch.U) (hξ : ContDiffOn ℝ 1 ξ ch.U) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ ch.U) (hξ0 : ∀ y ∈ ch.U, y ∉ K → ξ y = 0) {h : ℝ}
    (hH : ∀ y ∈ K, H0C ch N y = h) :
    ∫ y in ch.U, (hdensP ch b (Wof ch fun x => fderiv ℝ ch.φ x (ξ x)) (Wof ch w) y -
      h * (orientC ch N b y * vmix ch b (Wof ch fun x => fderiv ℝ ch.φ x (ξ x)) (Wof ch w) y)) ∂μ
      = 0 := by
  have hUm := ch.isOpen.measurableSet
  set u : E → V × ℝ := fun x => fderiv ℝ ch.φ x (ξ x)
  set U := Wof ch u
  have hu : ContDiffOn ℝ 1 u ch.U :=
    ((ch.contDiff.fderiv_of_isOpen ch.isOpen (m := 1) (by norm_num)).clm_apply hξ)
  have hU1 : ContDiffOn ℝ 1 (U ∘ ch.φ) ch.U := contDiffOn_Wof_comp hinj hu
  have hu0 : ∀ y ∈ ch.U, y ∉ K → u y = 0 := fun y hy hyK => by simp [u, hξ0 y hy hyK]
  have hG : ∀ y ∈ ch.U, gdens0 ch b y ≠ 0 := fun y hy => gdens0_ne_zero b hN hy (hreg y hy)
  have hfst : MapsTo (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => q.1) (ch.U ×ˢ univ) ch.U :=
    fun q hq => hq.1
  have hε := (continuousOn_orientC hN b).comp continuousOn_fst hfst
  have c1 : ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) =>
      hdJ b ch U q.1 q.2.1 q.2.2 - h * (orientC ch N b q.1 * vmixJ b ch U q.1 q.2.1 q.2.2))
      (ch.U ×ˢ univ) :=
    (continuousOn_hdJ hU1 hG).sub (continuousOn_const.mul (hε.mul (continuousOn_vmixJ hU1)))
  have z1 : ∀ y ∈ ch.U, y ∉ K → ∀ v L,
      hdJ b ch U y v L - h * (orientC ch N b y * vmixJ b ch U y v L) = 0 := by
    intro y hy hyK v L
    have hev := eventually_Wof_zero hinj hK hu0 hy hyK
    rw [hdJ_eq_zero (b := b) hev, vmixJ_eq_zero (b := b) hev]; ring
  have hL : ∀ g : E → V × ℝ, ∫ y in ch.U, (hdensP ch b U (Wof ch g) y -
      h * (orientC ch N b y * vmix ch b U (Wof ch g) y)) ∂μ =
      ∫ y in ch.U, (hdJ b ch U y (g y) (fderiv ℝ g y) -
        h * (orientC ch N b y * vmixJ b ch U y (g y) (fderiv ℝ g y))) ∂μ := by
    intro g
    refine setIntegral_congr_fun hUm fun y hy => ?_
    rw [hdensP_Wof_eq_J b hinj U g hy, vmix_Wof_eq_J b hinj U g hy]
  rw [hL w]
  have key := integral_jet_eq_of_smooth (F := V × ℝ) μ ch.isOpen hK hKU
    (Φ₁ := fun y v L => hdJ b ch U y v L - h * (orientC ch N b y * vmixJ b ch U y v L))
    (Φ₂ := fun _ _ _ => (0 : ℝ)) c1 continuousOn_const z1 (fun _ _ _ _ _ => rfl)
    (fun g' hg' => by
      rw [← hL g', integral_zero]
      exact integral_hd_tangent b μ hE hN hinj hreg
        ((hg'.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn) hξ hK hKU hξ0 hH) hw
  rw [key, integral_zero]

end C1

/-! ### The normal part and the single-chart pairing for `C²` hypersurfaces -/

section ChartPairingC2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- The speed along the chart is `C¹` when `W∘φ` and `N∘φ` are. -/
lemma contDiffOn_speed_C1 (hN : ChartNormal ch N) (hreg : ∀ y ∈ ch.U, (N (ch.φ y)).1 ≠ 0)
    {W : V × ℝ → V × ℝ} (hW : ContDiffOn ℝ 1 (W ∘ ch.φ) ch.U) :
    ContDiffOn ℝ 1 (fun x => speedFn N W (ch.φ x)) ch.U := by
  intro y hy
  have hNφ : ContDiffAt ℝ 1 (N ∘ ch.φ) y := hN.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  have hWφ : ContDiffAt ℝ 1 (W ∘ ch.φ) y := hW.contDiffAt (ch.isOpen.mem_nhds hy)
  have hφ : ContDiffAt ℝ 1 ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).of_le (by norm_num)
  have hn : ContDiffAt ℝ 1 (fun z => ‖(N (ch.φ z)).1‖) y :=
    (contDiffAt_norm ℝ (hreg y hy)).comp y hNφ.fst
  have hg : ContDiffAt ℝ 1 (fun z => g1pair (ofProd (ch.φ z)) (N (ch.φ z)) (W (ch.φ z))) y := by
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

/-- **The normal part of the Hessian is the Jacobi form** (`C²` hypersurfaces, `N∘φ ∈ C¹`): for `f_i ∘ φ ∈ C¹` vanishing off `K`
(`H₀ ≡ h` on `K`), with `n_i = (f_i∘φ) ν̃`,
`∫ (b(n₁, n₂) − h ε v_{n₁n₂}) = ∫ |G| (⟨∇f₁, ∇f₂⟩ − q f₁f₂)`. -/
theorem integral_hd_normal_C1 (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    (hinj : InjOn ch.φ ch.U) (hreg : ∀ y ∈ ch.U, (N (ch.φ y)).1 ≠ 0)
    {f₁ f₂ : V × ℝ → ℝ}
    (h₁ : ContDiffOn ℝ 1 (fun x => f₁ (ch.φ x)) ch.U) (h₂ : ContDiffOn ℝ 1 (fun x => f₂ (ch.φ x)) ch.U)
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
  have hν1 : ContDiffOn ℝ 1 (nuHor ch N) ch.U := fun y hy =>
    (contDiffAt_nuHor hN hy (hreg y hy)).contDiffWithinAt
  have hn₁ : ContDiffOn ℝ 1 n₁ ch.U := h₁.smul hν1
  have hn₂ : ContDiffOn ℝ 1 n₂ ch.U := h₂.smul hν1
  have hχ : ContDiffOn ℝ 1 χ ch.U := h₁.mul h₂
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
      (h₁.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt one_ne_zero
    have hd₂ : DifferentiableAt ℝ ψ₂ y :=
      (h₂.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt one_ne_zero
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
    have hg := (continuousOn_gradPair hE hN (h₁.mono fun y hy => hy.1)
      (h₂.mono fun y hy => hy.1)).mono hregU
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
  have hDn : ContinuousOn (fderiv ℝ n₁) ch.U := hn₁.continuousOn_fderiv_of_isOpen ch.isOpen le_rfl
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
  have hU1 : ContDiffOn ℝ 1 (Wof ch n₁ ∘ ch.φ) ch.U := contDiffOn_Wof_comp hinj hn₁
  have hU2 : ContDiffOn ℝ 1 (Wof ch n₂ ∘ ch.φ) ch.U := contDiffOn_Wof_comp hinj hn₂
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
    integral_orient_vmix_eq_C1 b μ hN hinj hn₁ hn₂ hK hKU
      fun y hy hyK => by simp [n₂, ψ₂, h₂0 y hy hyK]
  have i1 : IntegrableOn (fun y => R y + 2 * Dv y) ch.U μ := iR.add (iD.const_mul 2)
  have i2 : IntegrableOn (fun y => h * (Vd y - Vm y)) ch.U μ := (iVd.sub iVm).const_mul h
  have i3 : IntegrableOn (fun y => 2 * Dv y) ch.U μ := iD.const_mul 2
  have i4 : IntegrableOn (fun y => Vd y - Vm y) ch.U μ := iVd.sub iVm
  show ∫ y in ch.U, L y ∂μ = ∫ y in ch.U, R y ∂μ
  rw [setIntegral_congr_fun hUm hpt, integral_add i1 i2, integral_add iR i3, integral_const_mul,
    integral_const_mul, integral_sub iVd iVm, hDint, hVint]
  ring


/-- **CKL-JS Proposition 2.9 in one chart** (`C²` hypersurfaces). In an injective chart whose domain is
noncharacteristic (`N∘φ ∈ C¹` only), for fields with `W_i∘φ ∈ C²` vanishing off a compact `K` of the chart domain on which
`H₀ ≡ h`: `∫ (b(W₁,W₂) − h ε v_{W₁W₂}) = ∫ |G| (⟨∇φ_{W₁}, ∇φ_{W₂}⟩ − q φ_{W₁}φ_{W₂})`. -/
theorem chart_pairing_C2 (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    (hinj : InjOn ch.φ ch.U) (hreg : ∀ y ∈ ch.U, (N (ch.φ y)).1 ≠ 0)
    {W₁ W₂ : V × ℝ → V × ℝ}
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
  have hψ₁ : ContDiffOn ℝ 1 ψ₁ ch.U := contDiffOn_speed_C1 hN hreg (hW₁.of_le (by norm_num))
  have hψ₂ : ContDiffOn ℝ 1 ψ₂ ch.U := contDiffOn_speed_C1 hN hreg (hW₂.of_le (by norm_num))
  have hψ0 : ∀ {W : V × ℝ → V × ℝ}, (∀ y ∈ ch.U, y ∉ K → W (ch.φ y) = 0) →
      ∀ y ∈ ch.U, y ∉ K → speedFn N W (ch.φ y) = 0 := by
    intro W hW y hy hyK
    simp [speedFn, hW y hy hyK, g1pair_eq, Θc]
  set n₁ : E → V × ℝ := fun x => ψ₁ x • nuHor ch N x
  set n₂ : E → V × ℝ := fun x => ψ₂ x • nuHor ch N x
  have hν1 : ContDiffOn ℝ 1 (nuHor ch N) ch.U := fun y hy =>
    (contDiffAt_nuHor hN hy (hreg y hy)).contDiffWithinAt
  have hn₁ : ContDiffOn ℝ 1 n₁ ch.U := hψ₁.smul hν1
  have hn₂ : ContDiffOn ℝ 1 n₂ ch.U := hψ₂.smul hν1
  set t₁ : E → V × ℝ := fun x => W₁ (ch.φ x) - n₁ x
  set t₂ : E → V × ℝ := fun x => W₂ (ch.φ x) - n₂ x
  have ht₁ : ContDiffOn ℝ 1 t₁ ch.U := (hW₁.of_le (by norm_num)).sub hn₁
  have ht₂ : ContDiffOn ℝ 1 t₂ ch.U := (hW₂.of_le (by norm_num)).sub hn₂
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
    have hn₁1 : ContDiffOn ℝ 1 n₁ ch.U := hn₁
    have hn₂1 : ContDiffOn ℝ 1 n₂ ch.U := hn₂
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
  have hn₁1 : ContDiffOn ℝ 1 n₁ ch.U := hn₁
  have hn₂1 : ContDiffOn ℝ 1 n₂ ch.U := hn₂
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
  have v1 := integral_hd_normal_C1 b μ hE hN hinj hreg (f₁ := speedFn N W₁) (f₂ := speedFn N W₂)
    hψ₁ hψ₂ hK hKU (hψ0 hW₁0) (hψ0 hW₂0) hH
  have v2 := integral_hd_tangent_C1 b μ hE hN hinj hreg (w := n₁) (ξ := ξ₂) hn₁ hξ₂ hK hKU hξ₂0 hH
  have v3 := integral_hd_tangent b μ hE hN hinj hreg (w := w₂) (ξ := ξ₁) hW₂ hξ₁ hK hKU hξ₁0 hH
  show ∫ y in ch.U, HD W₁ W₂ y ∂μ = _
  have i12 : IntegrableOn (fun y => HD (Wof ch n₁) (Wof ch n₂) y + HD (Wof ch u₂) (Wof ch n₁) y)
      ch.U μ := i1.add i2
  rw [setIntegral_congr_fun hUm hpt, integral_add i12 i3, integral_add i1 i2]
  have e1 : ∫ y in ch.U, HD (Wof ch n₁) (Wof ch n₂) y ∂μ = _ := v1
  have e2 : ∫ y in ch.U, HD (Wof ch u₂) (Wof ch n₁) y ∂μ = 0 := v2
  have e3 : ∫ y in ch.U, HD (Wof ch u₁) (Wof ch w₂) y ∂μ = 0 := v3
  rw [e1, e2, e3, add_zero, add_zero]

end ChartPairingC2

end PansuC2
