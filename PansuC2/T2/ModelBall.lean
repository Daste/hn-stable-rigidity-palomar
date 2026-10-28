/-
T2, step A0: **an atlas of the unit Pansu sphere `𝒮 = ∂𝔅` adapted to the second variation.**

Charts (modelled on `V`, `dim_ℝ V = 2n`), all with values in `surfP = 𝒮`:
* the two polar (cap) graph charts `z ↦ (z, ±g(|z|))` over the open unit ball (`ModelAtlas.lean`);
* one **meridian chart** `w ↦ ι(|w| − π/2, w/|w|)` over the punctured ball `0 < |w| < π`, which
  covers all of `𝒮_reg = 𝒮 ∖ {poles}` (the equatorial chart of `ModelAtlas.lean` only covers the
  band `|u| < 1/2`).

Results:
* `ballAtlasP`: the atlas of `surfP`, its cover and injectivity, `Nmod` (the outward unit normal of
  CKL-RIG Proposition 2.1) is a `C¹` unit normal along it (`ballAtlasP_isUnitNormal`), and `H₀ ≡ 2n` on
  `𝒮_reg` in every chart (`ballAtlasP_HZeroEq`; CKL-RIG Proposition 2.1);
* `ballAtlas n`: the same atlas as an atlas of `frontier (pansuBall n)`;
* `unitN_eq_Nmod`: for **every** global defining function `ρ` of the unit Pansu ball (the data of
  T1), the unit normal `unitN ρ` is `Nmod` on `𝒮`. Both are unit normals; on the cap charts the
  sign of the `t`-component is constant (`graph_sign_const`) and fixed at the poles by `ρ < 0` inside
  (`∂_t ρ ≥ 0` at the north pole, `≤ 0` at the south pole); on the equator by continuity;
* hence `ballAtlas_HZeroEq_unitN`: `HZeroEq (ballAtlas n) (unitN ρ) (2n)`.
-/
module

public import PansuC2.ModelPotential
public import PansuC2.T2.Variation
public import PansuC2.Intermediate

@[expose] public section

open Complex Filter Topology Set Function

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

/-! ### Charts of a set given by an equality of sets -/

/-- Transport of a chart along an equality of the target sets. -/
def C2Chart.ofEq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S S' : Set (V × ℝ)}
    (h : S = S') (ch : C2Chart E S) : C2Chart E S' where
  U := ch.U
  φ := ch.φ
  isOpen := ch.isOpen
  contDiff := ch.contDiff
  immersion := ch.immersion
  mapsTo := h ▸ ch.mapsTo
  nhds_image := h ▸ ch.nhds_image

namespace MB

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

lemma ltr_one (x : V × ℝ) : ltr (1 : Heis V) x = x := by
  simp [ltr, Heis.toProd_ofProd]

lemma ltr_inv_one (x : V × ℝ) : ltr (1 : Heis V)⁻¹ x = x := by
  rw [inv_one, ltr_one]

lemma modelSet_one : modelSet (1 : Heis V) = (surfP : Set (V × ℝ)) := by
  ext x; rw [mem_modelSet_iff, ltr_inv_one]

lemma modelNormal_one : modelNormal (1 : Heis V) = Nmod := by
  funext p; simp only [modelNormal, ltr_inv_one]

/-! ### The meridian chart over `0 < |w| < π` -/

/-- The punctured ball `0 < |w| < π`. -/
def bigDom : Set V := {w | 0 < ‖w‖ ∧ ‖w‖ < Real.pi}

omit [InnerProductSpace ℂ V] in
lemma isOpen_bigDom : IsOpen (bigDom (V := V)) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

omit [InnerProductSpace ℂ V] in
lemma ne_zero_of_mem_bigDom {w : V} (hw : w ∈ bigDom) : w ≠ 0 := by
  intro h; have := hw.1; rw [h, norm_zero] at this; exact lt_irrefl _ this

/-- `w ↦ (|w| − π/2, w/|w|)`. -/
def polarB (w : V) : ℝ × V := (‖w‖ - Real.pi / 2, ‖w‖⁻¹ • w)

lemma contDiffAt_polarB {w : V} (hw : w ≠ 0) : ContDiffAt ℝ ⊤ (polarB (V := V)) w := by
  have hn : ContDiffAt ℝ ⊤ (fun x : V => ‖x‖) w := contDiffAt_norm ℝ hw
  exact (hn.sub contDiffAt_const).prodMk ((hn.inv (norm_ne_zero_iff.mpr hw)).smul contDiffAt_id)

lemma polarB_leftInverse {w : V} (hw : w ≠ 0) :
    (fun x : ℝ × V => (x.1 + Real.pi / 2) • x.2) (polarB w) = w := by
  simp only [polarB, sub_add_cancel, smul_smul]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]

lemma norm_polarB_snd {w : V} (hw : w ≠ 0) : ‖(polarB w).2‖ = 1 := by
  simp only [polarB, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)

lemma abs_polarB_fst_lt {w : V} (hw : w ∈ bigDom) : |(polarB w).1| < Real.pi / 2 := by
  simp only [polarB]; rw [abs_lt]; constructor <;> linarith [hw.1, hw.2]

/-- `polarB (r ζ) = (r − π/2, ζ)` for `|ζ| = 1`, `r > 0`. -/
lemma polarB_smul {r : ℝ} (hr : 0 < r) {ζ : V} (hζ : ‖ζ‖ = 1) :
    polarB (r • ζ) = (r - Real.pi / 2, ζ) := by
  have hn : ‖r • ζ‖ = r := by rw [norm_smul, hζ, mul_one, Real.norm_of_nonneg hr.le]
  simp only [polarB, hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- The meridian map `w ↦ ι(|w| − π/2, w/|w|)` in product coordinates. -/
def meridB (w : V) : V × ℝ := merid (polarB w)

lemma meridB_contDiffOn : ContDiffOn ℝ 2 (meridB (V := V)) bigDom := fun w hw =>
  ((contDiff_merid.contDiffAt.comp w (contDiffAt_polarB (ne_zero_of_mem_bigDom hw))).of_le
    le_top).contDiffWithinAt

lemma fderiv_meridB {w : V} (hw : w ∈ bigDom) :
    fderiv ℝ (meridB (V := V)) w = (fderiv ℝ merid (polarB w)).comp (fderiv ℝ polarB w) :=
  fderiv_comp w (contDiff_merid.differentiable (by simp) _)
    ((contDiffAt_polarB (ne_zero_of_mem_bigDom hw)).differentiableAt (by simp))

lemma meridB_immersion {w : V} (hw : w ∈ bigDom) :
    Function.Injective (fderiv ℝ (meridB (V := V)) w) := by
  have h0 := ne_zero_of_mem_bigDom hw
  have hinj : Function.Injective (fderiv ℝ polarB w) := by
    apply injective_fderiv_of_leftInverse (ψ := fun x : ℝ × V => (x.1 + Real.pi / 2) • x.2)
    · exact (contDiffAt_polarB h0).differentiableAt (by simp)
    · exact (((contDiff_fst.add contDiff_const).smul contDiff_snd :
        ContDiff ℝ 1 (fun x : ℝ × V => (x.1 + Real.pi / 2) • x.2))).differentiable one_ne_zero _
    · filter_upwards [isOpen_compl_singleton.mem_nhds h0] with w' hw' using
        polarB_leftInverse hw'
  rw [fderiv_meridB hw]
  intro v v' h
  apply hinj
  simp only [ContinuousLinearMap.comp_apply] at h
  set x := fderiv ℝ polarB w v
  set x' := fderiv ℝ polarB w v'
  have hd : fderiv ℝ merid (polarB w) (x - x') = 0 := by rw [map_sub, h, sub_self]
  have e : x - x' = ((x - x').1, (x - x').2) := rfl
  rw [e, fderiv_merid_apply] at hd
  obtain ⟨h1, h2⟩ := Xc_injective (abs_polarB_fst_lt hw) _ hd
  exact sub_eq_zero.mp (Prod.ext h1 h2)

lemma meridB_mapsTo : MapsTo (meridB (V := V)) bigDom surfP := by
  intro w hw
  exact ι_mem_surf (abs_polarB_fst_lt hw).le (norm_polarB_snd (ne_zero_of_mem_bigDom hw))

lemma rip_polarB_fderiv {w : V} (hw : w ≠ 0) (v : V) :
    rip (polarB w).2 (fderiv ℝ polarB w v).2 = 0 := by
  have hd : DifferentiableAt ℝ polarB w := (contDiffAt_polarB hw).differentiableAt (by simp)
  have hx := hasDerivAt_line hd v
  have hs : HasDerivAt (fun s : ℝ => (polarB (w + s • v)).2) (fderiv ℝ polarB w v).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hx
  have h1 := hasDerivAt_rip hs hs
  have h0v : w + (0 : ℝ) • v = w := by simp
  simp only [h0v] at h1
  have hconst : (fun s : ℝ => rip (polarB (w + s • v)).2 (polarB (w + s • v)).2) =ᶠ[𝓝 0]
      fun _ => 1 := by
    have hc : ContinuousAt (fun s : ℝ => w + s • v) 0 := by fun_prop
    have hU : ∀ᶠ s in 𝓝 (0 : ℝ), w + s • v ∈ ({0}ᶜ : Set V) :=
      hc.preimage_mem_nhds (by rw [h0v]; exact isOpen_compl_singleton.mem_nhds hw)
    filter_upwards [hU] with s hs'
    rw [rip_self, norm_polarB_snd hs']; norm_num
  have hzero := h1.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hconst)
  rw [rip_comm (fderiv ℝ polarB w v).2] at hzero
  linarith

lemma meridB_perp {w : V} (hw : w ∈ bigDom) (v : V) :
    g1pair (Heis.ofProd (meridB w)) (Nmod (meridB w)) (fderiv ℝ meridB w v) = 0 := by
  have h0 := ne_zero_of_mem_bigDom hw
  have hζ := norm_polarB_snd h0
  rw [fderiv_meridB hw, ContinuousLinearMap.comp_apply]
  set x := fderiv ℝ polarB w v
  have e : x = (x.1, x.2) := rfl
  rw [e, fderiv_merid_apply]
  have e2 : meridB w = toProd (ι (polarB w).1 (polarB w).2) := rfl
  rw [e2, Nmod_ι (abs_polarB_fst_lt hw) hζ, Heis.ofProd_toProd, g1pair_Xc hζ,
    rip_polarB_fderiv h0, mul_zero]

lemma contDiff_Nm_uncurry : ContDiff ℝ ⊤ (fun x : ℝ × V => Nm x.1 x.2) := by
  have e : (fun x : ℝ × V => Nm x.1 x.2) =
      fun x => ((Real.cos x.1 : ℂ) • eJ (-(2 * x.1)) • x.2, Real.sin x.1) := rfl
  rw [e]
  refine ContDiff.prodMk ?_ (Real.contDiff_sin.comp contDiff_fst)
  refine ContDiff.smul (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp contDiff_fst)) ?_
  exact ContDiff.smul (contDiff_eJ.comp (contDiff_fst.const_smul (2 : ℝ)).neg) contDiff_snd

lemma Nmod_meridB {w : V} (hw : w ∈ bigDom) : Nmod (meridB w) = Nm (polarB w).1 (polarB w).2 :=
  Nmod_ι (abs_polarB_fst_lt hw) (norm_polarB_snd (ne_zero_of_mem_bigDom hw))

lemma meridB_normal_contDiffOn :
    ContDiffOn ℝ 1 (fun w : V => Nmod (meridB w)) bigDom := by
  refine ContDiffOn.congr (f := fun w : V => Nm (polarB w).1 (polarB w).2) ?_ ?_
  · intro w hw
    exact ((contDiff_Nm_uncurry.contDiffAt.comp w
      (contDiffAt_polarB (ne_zero_of_mem_bigDom hw))).of_le le_top).contDiffWithinAt
  · intro w hw
    exact Nmod_meridB hw

/-! ### The meridian chart of `𝒮_a` and `H₀ = 2n` in it -/

variable [FiniteDimensional ℂ V]

/-- The meridian chart `w ↦ a·ι(|w| − π/2, w/|w|)` over `0 < |w| < π`. -/
def meridChart (a : Heis V) : C2Chart V (modelSet a) :=
  modelChart a bigDom meridB isOpen_bigDom meridB_contDiffOn (fun _ hw => meridB_immersion hw)
    meridB_mapsTo

lemma meridChart_chartNormal (a : Heis V) : ChartNormal (meridChart a) (modelNormal a) where
  unit p hp := Nmod_unit ((mem_modelSet_iff a p).mp hp)
  normal := modelChart_normal a isOpen_bigDom meridB_contDiffOn
    (fun _ hw => meridB_immersion hw) meridB_mapsTo fun w hw v => meridB_perp hw v
  contDiff := modelChart_contDiff a isOpen_bigDom meridB_contDiffOn
    (fun _ hw => meridB_immersion hw) meridB_mapsTo meridB_normal_contDiffOn

lemma meridChart_φ (a : Heis V) (w : V) : (meridChart a).φ w = ltr a (meridB w) := rfl

lemma modelNormal_meridChart (a : Heis V) {w : V} (hw : w ∈ bigDom) :
    modelNormal a ((meridChart a).φ w) = Nm (polarB w).1 (polarB w).2 := by
  rw [meridChart_φ, modelNormal_ltr]; exact Nmod_meridB hw

/-- In the meridian chart, a horizontal tangent vector `X ∈ 𝒟 ∩ T𝒮` at `ι(u, ζ)` lifts to a chart
vector `v` with `dpolarB(v) = (a', w')`, `X = (Xc u a' ζ w').1` and `⟨ζ, w'⟩_ℂ = 0`. -/
lemma lift_meridChart (a : Heis V) {w : V} (hw : w ∈ bigDom) {X : V}
    (hX : X ∈ horSpace (Nm (polarB w).1 (polarB w).2)) :
    let x := fderiv ℝ polarB w (lift (meridChart a) w X)
    (Xc (polarB w).1 x.1 (polarB w).2 x.2).1 = X ∧ inner ℂ (polarB w).2 x.2 = 0 := by
  intro x
  have h0 := ne_zero_of_mem_bigDom hw
  set u := (polarB w).1
  set ζ := (polarB w).2
  have hu : |u| < Real.pi / 2 := abs_polarB_fst_lt hw
  have hζ : ‖ζ‖ = 1 := norm_polarB_snd h0
  set v := lift (meridChart a) w X
  have hb' : X ∈ horSpace (modelNormal a ((meridChart a).φ w)) := by
    rw [modelNormal_meridChart a hw]; exact hX
  have hd := fderiv_lift (finrank_real_of_complex V) (meridChart_chartNormal a) hw hb'
  change fderiv ℝ (meridChart a).φ w v = hor ((meridChart a).φ w) X at hd
  have hfd : fderiv ℝ (meridChart a).φ w v = dL a (fderiv ℝ meridB w v) :=
    fderiv_modelChart_apply a isOpen_bigDom meridB_contDiffOn
      (fun _ hw => meridB_immersion hw) meridB_mapsTo hw v
  rw [hfd, meridChart_φ, hor_ltr] at hd
  have hd' := dL_injective a hd
  rw [fderiv_meridB hw, ContinuousLinearMap.comp_apply] at hd'
  change fderiv ℝ merid (polarB w) x = _ at hd'
  have ex : x = (x.1, x.2) := rfl
  rw [ex, fderiv_merid_apply] at hd'
  have hX' : (Xc u x.1 ζ x.2).1 = X := by rw [hd']; rfl
  have hΘ : Θ (ι u ζ) (Xc u x.1 ζ x.2) = 0 := by
    have := Θc_hor (meridB w) X
    rw [← hd'] at this
    exact this
  rw [Θ_Xc hζ] at hΘ
  have hc := cos_pos_of_abs_lt hu
  have him : (inner ℂ ζ x.2).im = 0 := by
    rcases mul_eq_zero.mp hΘ with h | h
    · exact absurd h (pow_pos hc 2).ne'
    · exact h
  have hre : (inner ℂ ζ x.2).re = 0 := rip_polarB_fderiv h0 v
  exact ⟨hX', Complex.ext hre him⟩

/-- `ν_H` along the meridian chart is `nuMap ∘ polarB`. -/
lemma nuC_meridChart (a : Heis V) {w : V} (hw : w ∈ bigDom) :
    nuC (meridChart a) (modelNormal a) =ᶠ[𝓝 w] nuMap ∘ polarB := by
  filter_upwards [isOpen_bigDom.mem_nhds hw] with x hx
  show nuOf (modelNormal a ((meridChart a).φ x)) = nuMap (polarB x)
  rw [modelNormal_meridChart a hx, nuOf_Nm (abs_polarB_fst_lt hx)
    (norm_polarB_snd (ne_zero_of_mem_bigDom hx))]
  rfl

/-- `⟨∇_X ν_H, X⟩ = |X|² + ⟨X, Z⟩²` in the meridian chart. -/
lemma rip_fderiv_nuC_meridChart (a : Heis V) {w : V} (hw : w ∈ bigDom) {X : V}
    (hX : X ∈ horSpace (Nm (polarB w).1 (polarB w).2)) :
    rip (fderiv ℝ (nuC (meridChart a) (modelNormal a)) w (lift (meridChart a) w X)) X =
      ‖X‖ ^ 2 + rip X (Zm (polarB w).1 (polarB w).2) ^ 2 := by
  have h0 := ne_zero_of_mem_bigDom hw
  set u := (polarB w).1
  set ζ := (polarB w).2
  have hu : |u| < Real.pi / 2 := abs_polarB_fst_lt hw
  have hζ : ‖ζ‖ = 1 := norm_polarB_snd h0
  obtain ⟨hX', hin⟩ := lift_meridChart a hw hX
  set x := fderiv ℝ polarB w (lift (meridChart a) w X)
  have hdν : fderiv ℝ (nuC (meridChart a) (modelNormal a)) w =
      (fderiv ℝ nuMap (polarB w)).comp (fderiv ℝ polarB w) := by
    rw [(nuC_meridChart a hw).fderiv_eq]
    exact fderiv_comp w (contDiff_nuMap.differentiable (by simp) _)
      ((contDiffAt_polarB h0).differentiableAt (by simp))
  rw [hdν, ContinuousLinearMap.comp_apply]
  change rip (fderiv ℝ nuMap (polarB w) x) X = _
  have ex : x = (x.1, x.2) := rfl
  rw [ex, fderiv_nuMap_apply]
  have hs := shapeForm_model hζ hu (a := x.1) (b := x.1) hin hin
  rw [hX'] at hs
  rw [rip_self] at hs
  linarith

/-- CKL-RIG Proposition 2.1 in the meridian chart: `H₀ = 2n`. -/
theorem model_H0C_merid (a : Heis V) {w : V} (hw : w ∈ (meridChart a).U) :
    H0C (meridChart a) (modelNormal a) w = 2 * Module.finrank ℂ V := by
  have hw' : w ∈ bigDom := hw
  have h0 := ne_zero_of_mem_bigDom hw'
  set u := (polarB w).1
  set ζ := (polarB w).2
  have hu : |u| < Real.pi / 2 := abs_polarB_fst_lt hw'
  have hζ : ‖ζ‖ = 1 := norm_polarB_snd h0
  have hN : modelNormal a ((meridChart a).φ w) = Nm u ζ := modelNormal_meridChart a hw'
  have hreg : (Nm u ζ).1 ≠ 0 := Nm_H_ne_zero hu hζ
  rw [H0C, hN, frameSum]
  have hsum : ∀ k, rip (fderiv ℝ (nuC (meridChart a) (modelNormal a)) w
      (lift (meridChart a) w (hframe (Nm u ζ) k : V))) (hframe (Nm u ζ) k : V) =
      ‖(hframe (Nm u ζ) k : V)‖ ^ 2 + inner ℝ (hframe (Nm u ζ) k : V) (Zm u ζ) ^ 2 := by
    intro k
    rw [rip_fderiv_nuC_meridChart a hw' (hframe (Nm u ζ) k).2, rip_eq_real_inner]
  simp only [hsum, Finset.sum_add_distrib, sum_norm_hframe_sq hreg, sum_inner_hframe_sq hreg]
  have hZN : rip (Zm u ζ) (Nm u ζ).1 = 0 := by
    simp only [Zm, Nm, rip_real_smul_right]
    rw [rip_I_self, mul_zero]
  rw [hZN, norm_Zm hζ]
  ring

/-! ### The atlas of `surfP` -/

/-- The cap chart `z ↦ (z, σ g(|z|))` as a chart of `surfP`. -/
def capChartP (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : C2Chart V (surfP : Set (V × ℝ)) :=
  (polarChart 1 σ hσ).ofEq modelSet_one

/-- The meridian chart as a chart of `surfP`. -/
def meridChartP : C2Chart V (surfP : Set (V × ℝ)) := (meridChart 1).ofEq modelSet_one

/-- The atlas of `𝒮 = surfP`: the meridian chart (`none`) and the two cap charts (`some true` for
`t > 0`, `some false` for `t < 0`). -/
def ballAtlasP : Option Bool → C2Chart V (surfP : Set (V × ℝ))
  | none => meridChartP
  | some true => capChartP 1 (Or.inl rfl)
  | some false => capChartP (-1) (Or.inr rfl)

lemma capChartP_φ (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (z : V) :
    (capChartP σ hσ).φ z = (z, σ * gprof ‖z‖) := ltr_one _

lemma capChartP_U (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (capChartP (V := V) σ hσ).U = Metric.ball 0 1 := rfl

lemma meridChartP_φ (w : V) : meridChartP.φ w = meridB w := ltr_one _

lemma meridChartP_U : (meridChartP (V := V)).U = bigDom := rfl

lemma isGraphChart_capChartP (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    IsGraphChart (capChartP (V := V) σ hσ) (fun z => σ * gprof ‖z‖) :=
  funext fun z => capChartP_φ σ hσ z

/-- `Nmod` is a `C¹` unit normal of `surfP` along `ballAtlasP`. -/
theorem ballAtlasP_isUnitNormal : IsUnitNormal (surfP : Set (V × ℝ)) ballAtlasP Nmod where
  unit p hp := Nmod_unit hp
  normal i := by
    rcases i with _ | _ | _
    · intro y hy v
      have := (meridChart_chartNormal (1 : Heis V)).normal y hy v
      rwa [modelNormal_one] at this
    · intro y hy v
      have := (modelAtlas_isUnitNormal (1 : Heis V)).normal (some false) y hy v
      rwa [modelNormal_one] at this
    · intro y hy v
      have := (modelAtlas_isUnitNormal (1 : Heis V)).normal (some true) y hy v
      rwa [modelNormal_one] at this
  contDiff i := by
    rcases i with _ | _ | _
    · have := (meridChart_chartNormal (1 : Heis V)).contDiff
      rwa [modelNormal_one] at this
    · have := (modelAtlas_isUnitNormal (1 : Heis V)).contDiff (some false)
      rwa [modelNormal_one] at this
    · have := (modelAtlas_isUnitNormal (1 : Heis V)).contDiff (some true)
      rwa [modelNormal_one] at this

/-- **CKL-RIG Proposition 2.1 for `ballAtlasP`**: `H₀ ≡ 2n` on `𝒮_reg`. -/
theorem ballAtlasP_HZeroEq : HZeroEq (ballAtlasP (V := V)) Nmod (2 * Module.finrank ℂ V) := by
  intro i y hy hreg
  rcases i with _ | _ | _
  · have := model_H0C_merid (1 : Heis V) hy
    rwa [modelNormal_one] at this
  · have := model_HZeroEq (1 : Heis V) (some false) y hy (by rwa [modelNormal_one])
    rwa [modelNormal_one] at this
  · have := model_HZeroEq (1 : Heis V) (some true) y hy (by rwa [modelNormal_one])
    rwa [modelNormal_one] at this

lemma ballAtlasP_injOn (i : Option Bool) : InjOn (ballAtlasP (V := V) i).φ (ballAtlasP i).U := by
  rcases i with _ | _ | _
  · intro w hw w' hw' h
    change meridChartP.φ w = meridChartP.φ w' at h
    rw [meridChartP_φ, meridChartP_φ] at h
    have h' : ι (polarB w).1 (polarB w).2 = ι (polarB w').1 (polarB w').2 := by
      have := congrArg Heis.ofProd h
      simpa [meridB, merid] using this
    obtain ⟨h1, h2⟩ := ι_injective (abs_polarB_fst_lt hw) (abs_polarB_fst_lt hw') h'
    rw [← polarB_leftInverse (ne_zero_of_mem_bigDom hw),
      ← polarB_leftInverse (ne_zero_of_mem_bigDom hw')]
    simp only [h1, h2]
  · intro z _ z' _ h
    change (capChartP (-1) (Or.inr rfl)).φ z = (capChartP (-1) (Or.inr rfl)).φ z' at h
    rw [capChartP_φ, capChartP_φ] at h
    exact congrArg Prod.fst h
  · intro z _ z' _ h
    change (capChartP 1 (Or.inl rfl)).φ z = (capChartP 1 (Or.inl rfl)).φ z' at h
    rw [capChartP_φ, capChartP_φ] at h
    exact congrArg Prod.fst h

/-- Every point of `𝒮` with `z ≠ 0` is `meridB w` for some `w ∈ bigDom`. -/
lemma exists_meridB {q : V × ℝ} (hq : q ∈ (surfP : Set (V × ℝ))) (hz : q.1 ≠ 0) :
    ∃ w ∈ bigDom, meridB w = q := by
  obtain ⟨u, ζ, hu, hζ, he⟩ := surf_eq_ι (p := Heis.ofProd q) hq hz
  have hr : 0 < u + Real.pi / 2 := by linarith [(abs_lt.mp hu).1]
  refine ⟨(u + Real.pi / 2) • ζ, ⟨?_, ?_⟩, ?_⟩
  · rw [norm_smul, hζ, mul_one, Real.norm_of_nonneg hr.le]; exact hr
  · rw [norm_smul, hζ, mul_one, Real.norm_of_nonneg hr.le]; linarith [(abs_lt.mp hu).2]
  · rw [meridB, polarB_smul hr hζ, add_sub_cancel_right]
    show toProd (ι u ζ) = q
    rw [he]; rfl

theorem ballAtlasP_cover :
    ∀ p ∈ (surfP : Set (V × ℝ)), ∃ i, p ∈ (ballAtlasP i).φ '' (ballAtlasP (V := V) i).U := by
  intro q hq
  rcases eq_or_ne q.1 0 with h0 | h0
  · have hsurf : Heis.ofProd q ∈ (surf : Set (Heis V)) := hq
    rcases surf_poles hsurf h0 with ht | ht
    · refine ⟨some true, 0, Metric.mem_ball_self one_pos, ?_⟩
      change (capChartP 1 (Or.inl rfl)).φ 0 = q
      rw [capChartP_φ, norm_zero, gprof_zero, one_mul]
      exact Prod.ext h0.symm ht.symm
    · refine ⟨some false, 0, Metric.mem_ball_self one_pos, ?_⟩
      change (capChartP (-1) (Or.inr rfl)).φ 0 = q
      rw [capChartP_φ, norm_zero, gprof_zero]
      exact Prod.ext h0.symm (by
        have ht' : q.2 = -(Real.pi / 4) := ht
        simp only [ht']; ring)
  · obtain ⟨w, hw, he⟩ := exists_meridB hq h0
    exact ⟨none, w, hw, by change meridChartP.φ w = q; rw [meridChartP_φ, he]⟩

/-! ### Uniqueness of the unit normal on a graph chart -/

/-- Two chart normals of a graph chart over a preconnected domain agree if their `t`-components
have the same sign at one point. -/
lemma graph_normal_unique {S : Set (V × ℝ)} {ch : C2Chart V S} {f : V → ℝ}
    {N N' : V × ℝ → V × ℝ} (hg : IsGraphChart ch f) (hN : ChartNormal ch N)
    (hN' : ChartNormal ch N') (hU : IsPreconnected ch.U) {y₀ : V} (hy₀ : y₀ ∈ ch.U)
    (hs : 0 < (N (ch.φ y₀)).2 * (N' (ch.φ y₀)).2) :
    ∀ z ∈ ch.U, N (ch.φ z) = N' (ch.φ z) := by
  have hq : ∀ z, 0 < 1 / Real.sqrt (1 + ‖graphG f z‖ ^ 2) := fun z =>
    one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have key : ∀ z ∈ ch.U, (N (ch.φ z)).2 = (N' (ch.φ z)).2 := by
    rcases graph_sign_const hg hN hU with h1 | h1 <;>
      rcases graph_sign_const hg hN' hU with h2 | h2
    · intro z hz; rw [h1 z hz, h2 z hz]
    · exfalso; rw [h1 y₀ hy₀, h2 y₀ hy₀] at hs; nlinarith [hq y₀]
    · exfalso; rw [h1 y₀ hy₀, h2 y₀ hy₀] at hs; nlinarith [hq y₀]
    · intro z hz; rw [h1 z hz, h2 z hz]
  intro z hz
  have e2 := key z hz
  have e1 : (N (ch.φ z)).1 = (N' (ch.φ z)).1 := by
    rw [(graph_normal hg hN hz).1, (graph_normal hg hN' hz).1, e2]
  exact Prod.ext e1 e2

end MB

/-! ### The atlas of `∂𝔅` and the identification of the normal -/

namespace MB

variable {n : ℕ}

lemma surfP_eq_frontier (n : ℕ) :
    (surfP : Set (EuclideanSpace ℂ (Fin n) × ℝ)) = frontier (StableRigidity.pansuBall n) :=
  (pansuSphere_eq_surfP n).symm

/-- The atlas `ballAtlasP` as an atlas of `∂𝔅 = frontier (pansuBall n)`. -/
def ballAtlas (n : ℕ) (i : Option Bool) :
    C2Chart (EuclideanSpace ℂ (Fin n)) (frontier (StableRigidity.pansuBall n)) :=
  (ballAtlasP i).ofEq (surfP_eq_frontier n)

lemma ballAtlas_isUnitNormal (n : ℕ) :
    IsUnitNormal (frontier (StableRigidity.pansuBall n)) (ballAtlas n) Nmod where
  unit p hp := Nmod_unit (by rw [surfP_eq_frontier]; exact hp)
  normal i := ballAtlasP_isUnitNormal.normal i
  contDiff i := ballAtlasP_isUnitNormal.contDiff i

lemma ballAtlas_HZeroEq_Nmod (n : ℕ) : HZeroEq (ballAtlas n) Nmod (2 * n) := by
  have h := ballAtlasP_HZeroEq (V := EuclideanSpace ℂ (Fin n))
  rw [finrank_euclideanSpace_fin] at h
  exact h

lemma ballAtlas_injOn (n : ℕ) (i : Option Bool) : InjOn (ballAtlas n i).φ (ballAtlas n i).U :=
  ballAtlasP_injOn i

lemma ballAtlas_cover (n : ℕ) :
    ∀ p ∈ frontier (StableRigidity.pansuBall n), ∃ i, p ∈ (ballAtlas n i).φ '' (ballAtlas n i).U := by
  intro p hp
  rw [← surfP_eq_frontier] at hp
  exact ballAtlasP_cover p hp

lemma isCompact_frontier_pansuBall (n : ℕ) : IsCompact (frontier (StableRigidity.pansuBall n)) := by
  rw [← surfP_eq_frontier]; exact isCompact_surfP

/-- `ballAtlas n` carries a partition of unity. -/
lemma exists_HPerimeterData_ballAtlas (n : ℕ) :
    Nonempty (HPerimeterData (frontier (StableRigidity.pansuBall n)) (ballAtlas n)) := by
  classical
  exact exists_HPerimeterData (ballAtlas n) Finset.univ (isCompact_frontier_pansuBall n)
    (fun p hp => by obtain ⟨i, hi⟩ := ballAtlas_cover n p hp; exact ⟨i, Finset.mem_univ _, hi⟩)
    (fun i _ => ballAtlas_injOn n i)

section Normal

variable {ρ : StableRigidity.Heis n → ℝ} {O : Set (StableRigidity.Heis n)}

lemma unitN_snd (ρ : StableRigidity.Heis n → ℝ) (x : StableRigidity.Heis n) :
    (unitN ρ x).2 = (frameNorm (rawN ρ x))⁻¹ * fderiv ℝ ρ x ((0 : EuclideanSpace ℂ (Fin n)), (1 : ℝ)) := by
  simp [unitN, rawN]

lemma north_mem (n : ℕ) :
    ((0 : EuclideanSpace ℂ (Fin n)), Real.pi / 4) ∈ frontier (StableRigidity.pansuBall n) := by
  rw [← surfP_eq_frontier]
  refine ⟨by simp, ?_⟩
  simp only [norm_zero, gprof_zero]
  exact abs_of_pos (by positivity)

lemma south_mem (n : ℕ) :
    ((0 : EuclideanSpace ℂ (Fin n)), -(Real.pi / 4)) ∈ frontier (StableRigidity.pansuBall n) := by
  rw [← surfP_eq_frontier]
  refine ⟨by simp, ?_⟩
  simp only [norm_zero, gprof_zero, abs_neg]
  exact abs_of_pos (by positivity)

/-- `t ↦ ρ(0, t)` has nonnegative derivative at the north pole (`ρ < 0` just below it). -/
lemma deriv_t_north_nonneg (hD : IsDefFun (StableRigidity.pansuBall n) ρ O) :
    0 ≤ fderiv ℝ ρ ((0 : EuclideanSpace ℂ (Fin n)), Real.pi / 4)
      ((0 : EuclideanSpace ℂ (Fin n)), (1 : ℝ)) := by
  set p : StableRigidity.Heis n := (0, Real.pi / 4)
  set e : StableRigidity.Heis n := (0, 1)
  have hpO : p ∈ O := hD.frontier_subset (north_mem n)
  have hd : DifferentiableAt ℝ ρ p := hD.contDiff.differentiable (by norm_num) p
  have hl : HasDerivAt (fun s : ℝ => p + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  have hg : HasDerivAt (fun s : ℝ => ρ (p + s • e)) (fderiv ℝ ρ p e) 0 := by
    have h1 : HasFDerivAt ρ (fderiv ℝ ρ p) (p + (0 : ℝ) • e) := by simpa using hd.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) hl
  have hg0 : ρ (p + (0 : ℝ) • e) = 0 := by
    simpa using hD.eq_zero_of_mem_frontier' (north_mem n)
  have hcont : ContinuousAt (fun s : ℝ => p + s • e) 0 := hl.continuousAt
  have hO : ∀ᶠ s in 𝓝 (0 : ℝ), p + s • e ∈ O :=
    hcont.preimage_mem_nhds (by simpa using hD.isOpen.mem_nhds hpO)
  have hneg : ∀ᶠ s in 𝓝[<] (0 : ℝ), ρ (p + s • e) < 0 := by
    have hI : ∀ᶠ s in 𝓝[<] (0 : ℝ), -(Real.pi / 2) < s :=
      nhdsWithin_le_nhds (lt_mem_nhds (by linarith [Real.pi_pos]))
    filter_upwards [nhdsWithin_le_nhds hO, hI, self_mem_nhdsWithin] with s hsO hs1 hs2
    have hmem : p + s • e ∈ StableRigidity.pansuBall n := by
      refine ⟨by simp [p, e], ?_⟩
      have h2 : (p + s • e).2 = Real.pi / 4 + s := by simp [p, e]
      have h1 : ‖(p + s • e).1‖ = 0 := by simp [p, e]
      rw [h2, h1]
      show |Real.pi / 4 + s| < gprof 0
      rw [gprof_zero, abs_lt]
      constructor <;> linarith [hs2.out]
    have h3 : p + s • e ∈ StableRigidity.pansuBall n ∩ O := ⟨hmem, hsO⟩
    rw [hD.inter_eq] at h3
    exact h3.2
  have ht := hg.tendsto_slope_zero_left
  refine ge_of_tendsto ht ?_
  filter_upwards [hneg, self_mem_nhdsWithin] with s hs hs0
  rw [zero_add, hg0, sub_zero, smul_eq_mul]
  have hs0' : s < 0 := hs0
  exact (mul_pos_of_neg_of_neg (inv_lt_zero.mpr hs0') hs).le

/-- `t ↦ ρ(0, t)` has nonpositive derivative at the south pole (`ρ < 0` just above it). -/
lemma deriv_t_south_nonpos (hD : IsDefFun (StableRigidity.pansuBall n) ρ O) :
    fderiv ℝ ρ ((0 : EuclideanSpace ℂ (Fin n)), -(Real.pi / 4))
      ((0 : EuclideanSpace ℂ (Fin n)), (1 : ℝ)) ≤ 0 := by
  set p : StableRigidity.Heis n := (0, -(Real.pi / 4))
  set e : StableRigidity.Heis n := (0, 1)
  have hpO : p ∈ O := hD.frontier_subset (south_mem n)
  have hd : DifferentiableAt ℝ ρ p := hD.contDiff.differentiable (by norm_num) p
  have hl : HasDerivAt (fun s : ℝ => p + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  have hg : HasDerivAt (fun s : ℝ => ρ (p + s • e)) (fderiv ℝ ρ p e) 0 := by
    have h1 : HasFDerivAt ρ (fderiv ℝ ρ p) (p + (0 : ℝ) • e) := by simpa using hd.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) hl
  have hg0 : ρ (p + (0 : ℝ) • e) = 0 := by
    simpa using hD.eq_zero_of_mem_frontier' (south_mem n)
  have hcont : ContinuousAt (fun s : ℝ => p + s • e) 0 := hl.continuousAt
  have hO : ∀ᶠ s in 𝓝 (0 : ℝ), p + s • e ∈ O :=
    hcont.preimage_mem_nhds (by simpa using hD.isOpen.mem_nhds hpO)
  have hneg : ∀ᶠ s in 𝓝[>] (0 : ℝ), ρ (p + s • e) < 0 := by
    have hI : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < Real.pi / 2 :=
      nhdsWithin_le_nhds (gt_mem_nhds (by linarith [Real.pi_pos]))
    filter_upwards [nhdsWithin_le_nhds hO, hI, self_mem_nhdsWithin] with s hsO hs1 hs2
    have hmem : p + s • e ∈ StableRigidity.pansuBall n := by
      refine ⟨by simp [p, e], ?_⟩
      have h2 : (p + s • e).2 = -(Real.pi / 4) + s := by simp [p, e]
      have h1 : ‖(p + s • e).1‖ = 0 := by simp [p, e]
      rw [h2, h1]
      show |-(Real.pi / 4) + s| < gprof 0
      rw [gprof_zero, abs_lt]
      constructor <;> linarith [hs2.out]
    have h3 : p + s • e ∈ StableRigidity.pansuBall n ∩ O := ⟨hmem, hsO⟩
    rw [hD.inter_eq] at h3
    exact h3.2
  have ht := hg.tendsto_slope_zero_right
  refine le_of_tendsto ht ?_
  filter_upwards [hneg, self_mem_nhdsWithin] with s hs hs0
  rw [zero_add, hg0, sub_zero, smul_eq_mul]
  have hs0' : 0 < s := hs0
  exact (mul_neg_of_pos_of_neg (inv_pos.mpr hs0') hs).le

/-- On a graph chart over the unit ball centred at a pole, `unitN ρ` and `Nmod` agree as soon as
their `t`-components have the same sign at the pole. -/
lemma unitN_eq_Nmod_graph (hD : IsDefFun (StableRigidity.pansuBall n) ρ O)
    {ch : C2Chart (EuclideanSpace ℂ (Fin n)) (frontier (StableRigidity.pansuBall n))}
    {f : EuclideanSpace ℂ (Fin n) → ℝ} (hg : IsGraphChart ch f) (hU : ch.U = Metric.ball 0 1)
    (hN' : ChartNormal ch Nmod) (hs : 0 ≤ (unitN ρ (ch.φ 0)).2 * (Nmod (ch.φ 0)).2)
    (hs' : (Nmod (ch.φ 0)).2 ≠ 0) :
    ∀ z ∈ ch.U, unitN ρ (ch.φ z) = Nmod (ch.φ z) := by
  have hN := chartNormal_unitN hD ch
  have h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ ch.U := by rw [hU]; exact Metric.mem_ball_self one_pos
  have hne : (unitN ρ (ch.φ 0)).2 ≠ 0 := by
    intro h; have := (graph_normal hg hN h0).2; rw [h] at this; simp at this
  refine graph_normal_unique hg hN hN' (by rw [hU]; exact (convex_ball _ _).isPreconnected) h0 ?_
  exact lt_of_le_of_ne hs (Ne.symm (mul_ne_zero hne hs'))

/-- The cap chart `σ = ±1` of `∂𝔅`. -/
def capChart (n : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    C2Chart (EuclideanSpace ℂ (Fin n)) (frontier (StableRigidity.pansuBall n)) :=
  (capChartP σ hσ).ofEq (surfP_eq_frontier n)

lemma frameNorm_inv_nonneg (M : StableRigidity.Heis n) : 0 ≤ (frameNorm M)⁻¹ :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- `unitN ρ = Nmod` on the northern cap `t = g(|z|)`, `|z| < 1`. -/
lemma unitN_eq_Nmod_north (hD : IsDefFun (StableRigidity.pansuBall n) ρ O)
    {z : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ < 1) :
    unitN ρ (z, 1 * gprof ‖z‖) = Nmod (z, 1 * gprof ‖z‖) := by
  have hN' : ChartNormal (capChart n 1 (Or.inl rfl)) Nmod := (ballAtlas_isUnitNormal n).chart (some true)
  have hφ0 : (capChart n 1 (Or.inl rfl)).φ 0 = (0, Real.pi / 4) := by
    rw [show (capChart n 1 (Or.inl rfl)).φ 0 = (capChartP 1 (Or.inl rfl)).φ 0 from rfl,
      capChartP_φ, norm_zero, gprof_zero, one_mul]
  have hN0 : (Nmod (((0 : EuclideanSpace ℂ (Fin n)), Real.pi / 4))).2 = 1 := by
    simp [Nmod, tiltModel, Real.arccos_zero, show (0 : ℝ) ≤ Real.pi / 4 by positivity]
  have h := unitN_eq_Nmod_graph hD (isGraphChart_capChartP 1 (Or.inl rfl)) rfl hN'
    (by rw [hφ0, hN0, mul_one, unitN_snd]
        exact mul_nonneg (frameNorm_inv_nonneg _) (deriv_t_north_nonneg hD))
    (by rw [hφ0, hN0]; norm_num) z (mem_ball_zero_iff.mpr hz)
  rwa [show (capChart n 1 (Or.inl rfl)).φ z = (capChartP 1 (Or.inl rfl)).φ z from rfl,
    capChartP_φ] at h

/-- `unitN ρ = Nmod` on the southern cap `t = −g(|z|)`, `|z| < 1`. -/
lemma unitN_eq_Nmod_south (hD : IsDefFun (StableRigidity.pansuBall n) ρ O)
    {z : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ < 1) :
    unitN ρ (z, -1 * gprof ‖z‖) = Nmod (z, -1 * gprof ‖z‖) := by
  have hN' : ChartNormal (capChart n (-1) (Or.inr rfl)) Nmod :=
    (ballAtlas_isUnitNormal n).chart (some false)
  have hφ0 : (capChart n (-1) (Or.inr rfl)).φ 0 = (0, -(Real.pi / 4)) := by
    rw [show (capChart n (-1) (Or.inr rfl)).φ 0 = (capChartP (-1) (Or.inr rfl)).φ 0 from rfl,
      capChartP_φ, norm_zero, gprof_zero]
    ring_nf
  have hN0 : (Nmod (((0 : EuclideanSpace ℂ (Fin n)), -(Real.pi / 4)))).2 = -1 := by
    have : ¬ (0 : ℝ) ≤ -(Real.pi / 4) := by linarith [Real.pi_pos]
    simp [Nmod, tiltModel, Real.arccos_zero, this]
  have h := unitN_eq_Nmod_graph hD (isGraphChart_capChartP (-1) (Or.inr rfl)) rfl hN'
    (by rw [hφ0, hN0, unitN_snd]
        have := mul_nonneg (frameNorm_inv_nonneg (rawN ρ (0, -(Real.pi / 4))))
          (neg_nonneg.mpr (deriv_t_south_nonpos hD))
        linarith)
    (by rw [hφ0, hN0]; norm_num) z (mem_ball_zero_iff.mpr hz)
  rwa [show (capChart n (-1) (Or.inr rfl)).φ z = (capChartP (-1) (Or.inr rfl)).φ z from rfl,
    capChartP_φ] at h

lemma continuous_gprof : Continuous gprof := by
  unfold gprof; fun_prop

lemma continuous_capNormal (σ : ℝ) : Continuous (capNormal (V := EuclideanSpace ℂ (Fin n)) σ) := by
  unfold capNormal normSmul; fun_prop

/-- `unitN ρ = Nmod` on the equator `|z| = 1`, `t = 0`, by continuity from the northern cap. -/
lemma unitN_eq_Nmod_equator (hD : IsDefFun (StableRigidity.pansuBall n) ρ O)
    {ζ : EuclideanSpace ℂ (Fin n)} (hζ : ‖ζ‖ = 1) : unitN ρ (ζ, 0) = Nmod (ζ, 0) := by
  have hp : ((ζ, 0) : StableRigidity.Heis n) ∈ frontier (StableRigidity.pansuBall n) := by
    rw [← surfP_eq_frontier]; exact ⟨hζ.le, by rw [hζ, gprof_one, abs_zero]⟩
  set q : ℝ → StableRigidity.Heis n := fun r => (r • ζ, 1 * gprof r)
  have hq1 : q 1 = (ζ, 0) := by simp [q, gprof_one]
  have hqc : Continuous q := by
    exact (continuous_id.smul continuous_const).prodMk (continuous_const.mul continuous_gprof)
  have hU : ContinuousAt (unitN ρ) (ζ, 0) :=
    (contDiffAt_unitN hD.contDiff (hD.fderiv_ne _ (hD.frontier_subset hp))).continuousAt
  have hlim1 : Tendsto (fun r => unitN ρ (q r)) (𝓝[<] 1) (𝓝 (unitN ρ (ζ, 0))) := by
    have hqt : Tendsto q (𝓝 1) (𝓝 ((ζ, 0) : StableRigidity.Heis n)) := by
      have := hqc.tendsto 1
      rwa [hq1] at this
    exact (hU.tendsto.comp hqt).mono_left nhdsWithin_le_nhds
  have hcap : Continuous fun r : ℝ => capNormal 1 (r • ζ) :=
    (continuous_capNormal 1).comp (continuous_id.smul continuous_const)
  have hlim2 : Tendsto (fun r => unitN ρ (q r)) (𝓝[<] 1) (𝓝 (capNormal 1 ((1 : ℝ) • ζ))) := by
    refine (hcap.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    have hI : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r :=
      nhdsWithin_le_nhds (lt_mem_nhds (by norm_num))
    filter_upwards [hI, self_mem_nhdsWithin] with r hr0 hr1
    have hr : ‖r • ζ‖ < 1 := by
      rw [norm_smul, hζ, mul_one, Real.norm_of_nonneg hr0.le]; exact hr1
    have e : q r = (r • ζ, 1 * gprof ‖r • ζ‖) := by
      simp only [q, norm_smul, hζ, mul_one, Real.norm_of_nonneg hr0.le]
    rw [e, unitN_eq_Nmod_north hD hr, Nmod_cap (Or.inl rfl) hr]
  have heq := tendsto_nhds_unique hlim1 hlim2
  rw [heq, one_smul]
  have h1 : Real.sqrt (1 - ‖ζ‖ ^ 2) = 0 := by rw [hζ]; norm_num
  have hz0 : tiltModel ((ζ, 0) : StableRigidity.Heis n) = 0 := by
    simp [tiltModel, hζ, Real.arccos_one]
  simp only [capNormal, normSmul, h1, hζ, mul_zero, zero_smul, sub_zero, one_smul, Nmod, hz0,
    neg_zero, eJ_zero, Real.sin_zero]
  norm_num

/-- **A0: the outward unit normal of any global defining function of the unit Pansu ball is the
model normal `Nmod`** (CKL-RIG Proposition 2.1: `N_𝒮 = (cos u e^{−2iu}ζ, sin u)`, `±T` at the poles). -/
theorem unitN_eq_Nmod (hD : IsDefFun (StableRigidity.pansuBall n) ρ O) :
    ∀ p ∈ frontier (StableRigidity.pansuBall n), unitN ρ p = Nmod p := by
  intro p hp
  rw [← surfP_eq_frontier] at hp
  obtain ⟨hp1, hp2⟩ := hp
  rcases hp1.lt_or_eq with h1 | h1
  · have hg := gprof_pos (norm_nonneg p.1) h1
    rcases le_or_gt 0 p.2 with h2 | h2
    · have e : p = (p.1, 1 * gprof ‖p.1‖) := by
        rw [one_mul, ← hp2, abs_of_nonneg h2]
      rw [e]; exact unitN_eq_Nmod_north hD h1
    · have e : p = (p.1, -1 * gprof ‖p.1‖) := by
        rw [← hp2, abs_of_neg h2]; ring_nf
      rw [e]; exact unitN_eq_Nmod_south hD h1
  · have ht : p.2 = 0 := by rw [h1, gprof_one] at hp2; exact abs_eq_zero.mp hp2
    have e : p = (p.1, 0) := Prod.ext rfl ht
    rw [e]; exact unitN_eq_Nmod_equator hD h1

/-- `H₀` depends on the normal only through its values on `S`. -/
lemma H0C_congr {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (V × ℝ)}
    {ch : C2Chart E S} {N N' : V × ℝ → V × ℝ} (h : ∀ p ∈ S, N p = N' p) {y : E} (hy : y ∈ ch.U) :
    H0C ch N y = H0C ch N' y := by
  have hev : nuC ch N =ᶠ[𝓝 y] nuC ch N' := by
    filter_upwards [ch.isOpen.mem_nhds hy] with x hx
    simp only [nuC, h _ (ch.mapsTo hx)]
  simp only [H0C, hev.fderiv_eq, h _ (ch.mapsTo hy)]

/-- **A0**: `H₀ ≡ 2n` on `(∂𝔅)_reg` for the atlas `ballAtlas n` and the normal `unitN ρ` of any
global defining function. -/
theorem ballAtlas_HZeroEq_unitN (hD : IsDefFun (StableRigidity.pansuBall n) ρ O) :
    HZeroEq (ballAtlas n) (unitN ρ) (2 * n) := by
  intro i y hy hreg
  have hS := unitN_eq_Nmod hD
  rw [H0C_congr hS hy]
  refine ballAtlas_HZeroEq_Nmod n i y hy ?_
  rwa [← hS _ ((ballAtlas n i).mapsTo hy)]

end Normal

end MB

end PansuC2
