/-
Non-vacuity of the converse of CKL-RIG Proposition 2.2: an explicit `C²` atlas of the left translates
`𝒮_a` of the unit Pansu surface, with its outward unit normal (`C¹` along the charts), satisfies
`ZeroCentreEnergy`.

Charts (modelled on `E = V`, `dim_ℝ V = 2n`):
* two polar graph charts `z ↦ (z, ±g(|z|))` over the open unit ball (`g(|z|)` is `C²` there,
  including at `z = 0`, where `g(r) = π/4 − r³/3 + …`);
* one equatorial chart `w ↦ ι(|w| − 1, w/|w|)` over the annulus `1/2 < |w| < 3/2` (meridian chart
  with `u = |w| − 1`, `ζ = w/|w|`).
All are composed with the left translation `x ↦ a·x`.
-/
module

public import PansuC2.ZeroEnergyExample

@[expose] public section

open Complex Filter Topology Set

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

/-! ### The cap profile `z ↦ g(|z|)` is `C²` on the open unit ball -/

lemma rip_eq_inner (a b : V) : rip a b = inner ℝ a b := by
  rw [real_inner_eq_re_inner ℂ]; rfl

/-- The candidate derivative of `z ↦ g(|z|)`: `ż ↦ −(|z|/√(1−|z|²)) ⟨z, ż⟩`. -/
def gcapDeriv (z : V) : V →L[ℝ] ℝ :=
  (-(Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) • innerSL ℝ (normSmul z)

lemma hasFDerivAt_norm_of_ne {z : V} (hz : z ≠ 0) :
    HasFDerivAt (fun x : V => ‖x‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have h1 : HasFDerivAt (fun x : V => ‖x‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hpos : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.mpr hz; positivity
  have h2 := h1.sqrt hpos.ne'
  have e : (fun x : V => Real.sqrt (‖x‖ ^ 2)) = fun x => ‖x‖ := by
    funext x; exact Real.sqrt_sq (norm_nonneg x)
  rw [e] at h2
  convert h2 using 1
  rw [Real.sqrt_sq (norm_nonneg z)]
  ext v
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp

lemma hasFDerivAt_gcap {z : V} (hz : ‖z‖ < 1) :
    HasFDerivAt (fun x : V => gprof ‖x‖) (gcapDeriv z) z := by
  rcases eq_or_ne z 0 with rfl | h0
  · have : gcapDeriv (0 : V) = 0 := by simp [gcapDeriv, normSmul]
    rw [this]; exact hasStrictFDerivAt_gprof_norm_zero.hasFDerivAt
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr h0
    have hg := hasDerivAt_gprof (r := ‖z‖) (by linarith) hz
    have h := hg.comp_hasFDerivAt z (hasFDerivAt_norm_of_ne h0)
    refine HasFDerivAt.congr_fderiv h ?_
    ext v
    simp only [gcapDeriv, normSmul, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, smul_eq_mul, map_smul, inner_smul_left, conj_trivial]
    field_simp

lemma contDiffOn_sqrt_one_sub_norm_sq {n : ℕ∞} :
    ContDiffOn ℝ n (fun z : V => Real.sqrt (1 - ‖z‖ ^ 2)) (Metric.ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  exact ((contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt.sqrt hpos.ne').contDiffWithinAt

omit [InnerProductSpace ℂ V] in
lemma sqrt_one_sub_norm_sq_pos {z : V} (hz : z ∈ Metric.ball (0 : V) 1) :
    0 < Real.sqrt (1 - ‖z‖ ^ 2) := by
  rw [mem_ball_zero_iff] at hz
  exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg z])

lemma contDiffOn_gcapDeriv : ContDiffOn ℝ 1 (gcapDeriv (V := V)) (Metric.ball 0 1) := by
  have h1 : ContDiffOn ℝ 1 (fun z : V => -(Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) (Metric.ball 0 1) :=
    (contDiffOn_sqrt_one_sub_norm_sq.inv fun z hz => (sqrt_one_sub_norm_sq_pos hz).ne').neg
  have h2 : ContDiff ℝ 1 (fun z : V => innerSL ℝ (normSmul z)) :=
    (innerSL ℝ (E := V)).contDiff.comp contDiff_normSmul
  exact h1.smul h2.contDiffOn

/-- The graph function of the caps, `z ↦ g(|z|)`, is `C²` on the open unit ball (at `z = 0` the
derivative `−(|z|/√(1−|z|²))⟨z,·⟩` is `C¹` because `z ↦ |z|z` is). -/
theorem contDiffOn_gcap : ContDiffOn ℝ 2 (fun z : V => gprof ‖z‖) (Metric.ball 0 1) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
  refine ⟨fun z hz => (hasFDerivAt_gcap (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  refine contDiffOn_gcapDeriv.congr fun z hz => ?_
  exact (hasFDerivAt_gcap (mem_ball_zero_iff.mp hz)).fderiv

/-! ### Left translations -/

lemma contDiff_ltr_top (b : Heis V) : ContDiff ℝ ⊤ (ltr b) := by
  have e : ltr b = fun x : V × ℝ => (b.z + x.1, b.t + x.2 + (inner ℂ x.1 b.z).im) := rfl
  rw [e]
  exact (contDiff_const.add contDiff_fst).prodMk
    ((contDiff_const.add contDiff_snd).add (Complex.imCLM.contDiff.comp
      (contDiff_fst.inner ℂ contDiff_const)))

lemma fderiv_ltr_apply (b : Heis V) (x v : V × ℝ) : fderiv ℝ (ltr b) x v = dL b v := by
  have h1 : HasFDerivAt (ltr b) (fderiv ℝ (ltr b) x) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((contDiff_ltr b).differentiable one_ne_zero x).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 := h1.comp_hasDerivAt (0 : ℝ) hl
  have h3 := hasDerivAt_mul_line b (Heis.ofProd x) v
  have e : (fun s : ℝ => toProd (b * line (Heis.ofProd x) v s)) = ltr b ∘ fun s : ℝ => x + s • v := by
    funext s; rfl
  rw [e] at h3
  exact h2.unique h3

lemma dL_injective (b : Heis V) : Function.Injective (dL b) := by
  intro v w h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [dL] at h1 h2
  rw [h1] at h2
  exact Prod.ext h1 (by linarith)

lemma ltr_mem_modelSet (a : Heis V) {q : V × ℝ} (hq : q ∈ (surfP : Set (V × ℝ))) :
    ltr a q ∈ modelSet a := by
  rw [mem_modelSet_iff, ltr_inv_ltr]; exact hq

variable [FiniteDimensional ℂ V]

/-- A chart of `𝒮_a = a·𝒮` from a `C²` immersion `φ : U → 𝒮` (`U ⊆ V` open): `y ↦ a·φ(y)`.
The neighbourhood condition `nhds_image` follows from the inverse function theorem
(`image_mem_nhdsWithin_of_levelSet`), since `𝒮_a` is locally a level set (`modelSet_levelSet`). -/
def modelChart (a : Heis V) (U : Set V) (φ : V → V × ℝ) (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 2 φ U) (himm : ∀ y ∈ U, Function.Injective (fderiv ℝ φ y))
    (hmaps : MapsTo φ U surfP) : C2Chart V (modelSet a) where
  U := U
  φ := fun y => ltr a (φ y)
  isOpen := hU
  contDiff := ((contDiff_ltr_top a).of_le le_top).comp_contDiffOn hφ
  immersion y hy := by
    have hd : DifferentiableAt ℝ φ y :=
      (hφ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
    have hl : DifferentiableAt ℝ (ltr a) (φ y) :=
      (contDiff_ltr a).differentiable one_ne_zero _
    have e : fderiv ℝ (fun y => ltr a (φ y)) y = (fderiv ℝ (ltr a) (φ y)).comp (fderiv ℝ φ y) :=
      fderiv_comp y hl hd
    rw [e]
    intro v w h
    simp only [ContinuousLinearMap.comp_apply, fderiv_ltr_apply] at h
    exact himm y hy (dL_injective a h)
  mapsTo y hy := ltr_mem_modelSet a (hmaps hy)
  nhds_image y hy := by
    have hdim : Module.finrank ℝ (V × ℝ) = Module.finrank ℝ V + 1 := by
      rw [Module.finrank_prod, Module.finrank_self]
    obtain ⟨F, F', n, hF, hn, hFM⟩ := modelSet_levelSet a (ltr_mem_modelSet a (hmaps hy))
    have hU' : U ∈ 𝓝 y := hU.mem_nhds hy
    have hc : ContDiffOn ℝ 2 (fun y => ltr a (φ y)) U :=
      ((contDiff_ltr_top a).of_le le_top).comp_contDiffOn hφ
    have hs : HasStrictFDerivAt (fun y => ltr a (φ y)) (fderiv ℝ (fun y => ltr a (φ y)) y) y :=
      (hc.contDiffAt hU').hasStrictFDerivAt (by norm_num)
    have hinj : Function.Injective (fderiv ℝ (fun y => ltr a (φ y)) y) := by
      have hd : DifferentiableAt ℝ φ y :=
        (hφ.contDiffAt hU').differentiableAt (by norm_num)
      have hl : DifferentiableAt ℝ (ltr a) (φ y) :=
        (contDiff_ltr a).differentiable one_ne_zero _
      have e : fderiv ℝ (fun y => ltr a (φ y)) y =
          (fderiv ℝ (ltr a) (φ y)).comp (fderiv ℝ φ y) := fderiv_comp y hl hd
      rw [e]
      intro v w h
      simp only [ContinuousLinearMap.comp_apply, fderiv_ltr_apply] at h
      exact himm y hy (dL_injective a h)
    have hφM : ∀ᶠ y' in 𝓝 y, ltr a (φ y') ∈ modelSet a := by
      filter_upwards [hU'] with y' hy' using ltr_mem_modelSet a (hmaps hy')
    exact image_mem_nhdsWithin_of_levelSet hdim hs hinj hφM hF hn hFM

/-! ### The polar charts -/

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
lemma gprof_norm_nonneg {z : V} (hz : ‖z‖ ≤ 1) : 0 ≤ gprof ‖z‖ := by
  rcases hz.lt_or_eq with h | h
  · exact (gprof_pos (norm_nonneg z) h).le
  · rw [h, gprof_one]

omit [FiniteDimensional ℂ V] in
lemma capMap_contDiffOn (σ : ℝ) :
    ContDiffOn ℝ 2 (fun z : V => (z, σ * gprof ‖z‖)) (Metric.ball 0 1) :=
  contDiffOn_id.prodMk (contDiffOn_const.mul contDiffOn_gcap)

omit [FiniteDimensional ℂ V] in
lemma capMap_immersion (σ : ℝ) {y : V} (hy : y ∈ Metric.ball (0 : V) 1) :
    Function.Injective (fderiv ℝ (fun z : V => (z, σ * gprof ‖z‖)) y) :=
  injective_fderiv_of_leftInverse (ψ := Prod.fst)
    (((capMap_contDiffOn σ).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt
      (by norm_num)) differentiableAt_fst (Eventually.of_forall fun _ => rfl)

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
lemma capMap_mapsTo {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    MapsTo (fun z : V => (z, σ * gprof ‖z‖)) (Metric.ball 0 1) surfP := by
  intro z hz
  have hz' : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  refine ⟨hz', ?_⟩
  show |σ * gprof ‖z‖| = gprof ‖z‖
  rw [abs_mul, abs_of_nonneg (gprof_norm_nonneg hz')]
  rcases hσ with rfl | rfl <;> simp

/-- Polar chart `z ↦ a·(z, σ g(|z|))`, `σ = ±1`, over the open unit ball. -/
def polarChart (a : Heis V) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : C2Chart V (modelSet a) :=
  modelChart a (Metric.ball 0 1) (fun z : V => (z, σ * gprof ‖z‖)) Metric.isOpen_ball
    (capMap_contDiffOn σ) (fun _ hy => capMap_immersion σ hy) (capMap_mapsTo hσ)

/-! ### The equatorial chart -/

/-- The meridian chart as a map of `(u, ζ)`. -/
def merid (x : ℝ × V) : V × ℝ := toProd (ι x.1 x.2)

omit [FiniteDimensional ℂ V] in
lemma contDiff_eJ : ContDiff ℝ ⊤ eJ := by
  have : eJ = fun θ : ℝ => Complex.exp (θ * I) := funext eJ_eq_exp
  rw [this]
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

omit [FiniteDimensional ℂ V] in
lemma contDiff_tP : ContDiff ℝ ⊤ tP := by
  unfold tP; fun_prop

omit [FiniteDimensional ℂ V] in
lemma contDiff_merid : ContDiff ℝ ⊤ (merid (V := V)) := by
  have e : merid (V := V) = fun x => (((Real.cos x.1 : ℂ) * eJ (-x.1)) • x.2, tP x.1) := rfl
  rw [e]
  refine ContDiff.prodMk ?_ (contDiff_tP.comp contDiff_fst)
  refine ContDiff.smul ?_ contDiff_snd
  exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp contDiff_fst)).mul
    (contDiff_eJ.comp contDiff_fst.neg)

omit [FiniteDimensional ℂ V] in
lemma fderiv_merid_apply (x : ℝ × V) (a : ℝ) (w : V) :
    fderiv ℝ merid x (a, w) = Xc x.1 a x.2 w := by
  have h1 : HasFDerivAt (merid (V := V)) (fderiv ℝ merid x) (x + (0 : ℝ) • (a, w)) := by
    rw [zero_smul, add_zero]
    exact (contDiff_merid.differentiable (by simp) x).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => x + s • ((a, w) : ℝ × V)) (a, w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, w) : ℝ × V)).const_add x
  have h2 := h1.comp_hasDerivAt (0 : ℝ) hl
  have h3 := hasDerivAt_Xc x.1 a x.2 w
  have e : (fun s : ℝ => toProd (ι (x.1 + s * a) (x.2 + s • w))) =
      merid ∘ fun s : ℝ => x + s • ((a, w) : ℝ × V) := by
    funext s; rfl
  rw [e] at h3
  exact h2.unique h3

/-- The annulus `1/2 < |w| < 3/2`. -/
def annulus : Set V := {w | 1 / 2 < ‖w‖ ∧ ‖w‖ < 3 / 2}

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
lemma isOpen_annulus : IsOpen (annulus (V := V)) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
lemma ne_zero_of_mem_annulus {w : V} (hw : w ∈ annulus) : w ≠ 0 := by
  intro h; have := hw.1; rw [h, norm_zero] at this; linarith

/-- `w ↦ (|w| − 1, w/|w|)`. -/
def polarMap (w : V) : ℝ × V := (‖w‖ - 1, ‖w‖⁻¹ • w)

omit [FiniteDimensional ℂ V] in
lemma contDiffAt_polarMap {w : V} (hw : w ≠ 0) : ContDiffAt ℝ ⊤ (polarMap (V := V)) w := by
  have hn : ContDiffAt ℝ ⊤ (fun x : V => ‖x‖) w := contDiffAt_norm ℝ hw
  exact (hn.sub contDiffAt_const).prodMk ((hn.inv (norm_ne_zero_iff.mpr hw)).smul contDiffAt_id)

omit [FiniteDimensional ℂ V] in
lemma polarMap_leftInverse {w : V} (hw : w ≠ 0) :
    (fun x : ℝ × V => (x.1 + 1) • x.2) (polarMap w) = w := by
  simp only [polarMap, sub_add_cancel, smul_smul]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]

omit [FiniteDimensional ℂ V] in
lemma norm_polarMap_snd {w : V} (hw : w ≠ 0) : ‖(polarMap w).2‖ = 1 := by
  simp only [polarMap, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)

omit [FiniteDimensional ℂ V] in
lemma abs_polarMap_fst {w : V} (hw : w ∈ annulus) : |(polarMap w).1| < 1 / 2 := by
  simp only [polarMap]; rw [abs_lt]; constructor <;> linarith [hw.1, hw.2]

omit [FiniteDimensional ℂ V] in
lemma abs_polarMap_fst_lt {w : V} (hw : w ∈ annulus) : |(polarMap w).1| < Real.pi / 2 := by
  have := abs_polarMap_fst hw; linarith [Real.pi_gt_three]

omit [FiniteDimensional ℂ V] in
lemma equatorMap_contDiffOn :
    ContDiffOn ℝ 2 (fun w : V => merid (polarMap w)) annulus := fun w hw =>
  ((contDiff_merid.contDiffAt.comp w (contDiffAt_polarMap (ne_zero_of_mem_annulus hw))).of_le
    le_top).contDiffWithinAt

omit [FiniteDimensional ℂ V] in
lemma fderiv_equatorMap {w : V} (hw : w ∈ annulus) :
    fderiv ℝ (fun w : V => merid (polarMap w)) w =
      (fderiv ℝ merid (polarMap w)).comp (fderiv ℝ polarMap w) :=
  fderiv_comp w (contDiff_merid.differentiable (by simp) _)
    ((contDiffAt_polarMap (ne_zero_of_mem_annulus hw)).differentiableAt (by simp))

omit [FiniteDimensional ℂ V] in
lemma equatorMap_immersion {w : V} (hw : w ∈ annulus) :
    Function.Injective (fderiv ℝ (fun w : V => merid (polarMap w)) w) := by
  have h0 := ne_zero_of_mem_annulus hw
  have hinj : Function.Injective (fderiv ℝ polarMap w) := by
    apply injective_fderiv_of_leftInverse (ψ := fun x : ℝ × V => (x.1 + 1) • x.2)
    · exact (contDiffAt_polarMap h0).differentiableAt (by simp)
    · exact (((contDiff_fst.add contDiff_const).smul contDiff_snd :
        ContDiff ℝ 1 (fun x : ℝ × V => (x.1 + 1) • x.2))).differentiable one_ne_zero _
    · filter_upwards [isOpen_compl_singleton.mem_nhds h0] with w' hw' using
        polarMap_leftInverse hw'
  rw [fderiv_equatorMap hw]
  intro v v' h
  apply hinj
  simp only [ContinuousLinearMap.comp_apply] at h
  set x := fderiv ℝ polarMap w v
  set x' := fderiv ℝ polarMap w v'
  have hd : fderiv ℝ merid (polarMap w) (x - x') = 0 := by rw [map_sub, h, sub_self]
  have e : x - x' = ((x - x').1, (x - x').2) := rfl
  rw [e, fderiv_merid_apply] at hd
  obtain ⟨h1, h2⟩ := Xc_injective (abs_polarMap_fst_lt hw) _ hd
  exact sub_eq_zero.mp (Prod.ext h1 h2)

omit [FiniteDimensional ℂ V] in
lemma equatorMap_mapsTo : MapsTo (fun w : V => merid (polarMap w)) annulus surfP := by
  intro w hw
  exact ι_mem_surf (abs_polarMap_fst_lt hw).le (norm_polarMap_snd (ne_zero_of_mem_annulus hw))

/-- Equatorial chart `w ↦ a·ι(|w| − 1, w/|w|)` over the annulus `1/2 < |w| < 3/2`. -/
def equatorChart (a : Heis V) : C2Chart V (modelSet a) :=
  modelChart a annulus (fun w : V => merid (polarMap w)) isOpen_annulus equatorMap_contDiffOn
    (fun _ hw => equatorMap_immersion hw) equatorMap_mapsTo

/-! ### The outward unit normal of `𝒮_a` -/

/-- The tilt of `𝒮` at `q = (z,t)`: `u = ± arccos|z|` with the sign of `t` (on `𝒮`, `|z| = cos u`,
`t = t_𝒫(u)`). -/
def tiltModel (q : V × ℝ) : ℝ := if 0 ≤ q.2 then Real.arccos ‖q.1‖ else -Real.arccos ‖q.1‖

/-- The outward unit normal of `𝒮` in frame coordinates: `N = (e^{−iu} z, sin u)` (for
`q = ι(u,ζ)` this is `N_𝒮(u,ζ) = (cos u e^{−2iu}ζ, sin u)`; at the poles `(0, ±1)`). -/
def Nmod (q : V × ℝ) : V × ℝ := (eJ (-tiltModel q) • q.1, Real.sin (tiltModel q))

/-- The outward unit normal of `𝒮_a = a·𝒮` (frame coordinates are left-invariant). -/
def modelNormal (a : Heis V) (p : V × ℝ) : V × ℝ := Nmod (ltr a⁻¹ p)

omit [FiniteDimensional ℂ V] in
lemma tiltModel_ι {u : ℝ} (hu : |u| < Real.pi / 2) {ζ : V} (hζ : ‖ζ‖ = 1) :
    tiltModel (toProd (ι u ζ)) = u := by
  have hu' := abs_lt.mp hu
  have hn : ‖(toProd (ι u ζ)).1‖ = Real.cos u := norm_ι_z hu.le hζ
  simp only [tiltModel, hn]
  rcases le_or_gt 0 u with h | h
  · have ht : 0 ≤ (toProd (ι u ζ)).2 := tP_nonneg h hu'.2.le
    rw [ite_eq_left ht, Real.arccos_cos h (by linarith [Real.pi_pos])]
  · have ht : (toProd (ι u ζ)).2 < 0 := by
      have := ι_t_pos (u := -u) (by linarith) (by linarith) (ζ := ζ)
      have e : (toProd (ι u ζ)).2 = -(ι (-u) ζ).t := by
        show tP u = -tP (-u); rw [tP_neg, neg_neg]
      rw [e]; linarith
    rw [ite_eq_right (not_le.mpr ht), ← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith), neg_neg]

omit [FiniteDimensional ℂ V] in
lemma Nmod_ι {u : ℝ} (hu : |u| < Real.pi / 2) {ζ : V} (hζ : ‖ζ‖ = 1) :
    Nmod (toProd (ι u ζ)) = Nm u ζ := by
  simp only [Nmod, tiltModel_ι hu hζ, Nm, nuH]
  ext
  · show eJ (-u) • (((Real.cos u : ℂ) * eJ (-u)) • ζ) = (Real.cos u : ℂ) • eJ (-(2 * u)) • ζ
    rw [smul_smul, smul_smul, show -(2 * u) = -u + -u by ring, eJ_add]; ring_nf
  · rfl

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
lemma cos_tiltModel {q : V × ℝ} (hq : ‖q.1‖ ≤ 1) : Real.cos (tiltModel q) = ‖q.1‖ := by
  unfold tiltModel
  split_ifs
  · exact Real.cos_arccos (by linarith [norm_nonneg q.1]) hq
  · rw [Real.cos_neg]; exact Real.cos_arccos (by linarith [norm_nonneg q.1]) hq

omit [FiniteDimensional ℂ V] in
lemma Nmod_unit {q : V × ℝ} (hq : q ∈ (surfP : Set (V × ℝ))) :
    ‖(Nmod q).1‖ ^ 2 + (Nmod q).2 ^ 2 = 1 := by
  simp only [Nmod, norm_eJ_smul]
  rw [← cos_tiltModel hq.1]; exact Real.cos_sq_add_sin_sq _

/-- The normal along the polar charts, in closed form:
`N(z, σg(|z|)) = (|z|z − σ√(1−|z|²) Jz, σ√(1−|z|²))`. -/
def capNormal (σ : ℝ) (z : V) : V × ℝ :=
  (normSmul z - (σ * Real.sqrt (1 - ‖z‖ ^ 2)) • (I • z), σ * Real.sqrt (1 - ‖z‖ ^ 2))

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
lemma tiltModel_cap {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : V} (hz : ‖z‖ < 1) :
    tiltModel (z, σ * gprof ‖z‖) = σ * Real.arccos ‖z‖ := by
  have hg := gprof_pos (norm_nonneg z) hz
  unfold tiltModel
  rcases hσ with rfl | rfl
  · rw [ite_eq_left (by simp only; linarith)]; ring
  · rw [ite_eq_right (by simp only; linarith)]; ring

omit [FiniteDimensional ℂ V] in
lemma Nmod_cap {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : V} (hz : ‖z‖ < 1) :
    Nmod (z, σ * gprof ‖z‖) = capNormal σ z := by
  have hs : Real.sin (Real.arccos ‖z‖) = Real.sqrt (1 - ‖z‖ ^ 2) := Real.sin_arccos _
  have hc : Real.cos (Real.arccos ‖z‖) = ‖z‖ :=
    Real.cos_arccos (by linarith [norm_nonneg z]) hz.le
  have he : eJ (-(σ * Real.arccos ‖z‖)) =
      ((‖z‖ : ℝ) : ℂ) - ((σ * Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp only [eJ, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    · rcases hσ with rfl | rfl <;> simp [Real.cos_neg, hc]
    · rcases hσ with rfl | rfl <;> simp [Real.sin_neg, hs]
  simp only [Nmod, tiltModel_cap hσ hz, capNormal, normSmul]
  ext
  · simp only
    rw [he, sub_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  · simp only
    rcases hσ with rfl | rfl <;> simp [Real.sin_neg, hs]

omit [FiniteDimensional ℂ V] in
lemma contDiffOn_capNormal (σ : ℝ) :
    ContDiffOn ℝ 1 (capNormal (V := V) σ) (Metric.ball 0 1) := by
  have hs : ContDiffOn ℝ 1 (fun z : V => σ * Real.sqrt (1 - ‖z‖ ^ 2)) (Metric.ball 0 1) :=
    contDiffOn_const.mul contDiffOn_sqrt_one_sub_norm_sq
  have hI : ContDiff ℝ 1 (fun z : V => I • z) := contDiff_id.const_smul I
  exact (contDiff_normSmul.contDiffOn.sub (hs.smul hI.contDiffOn)).prodMk hs

omit [FiniteDimensional ℂ V] in
lemma fderiv_capMap {σ : ℝ} {z : V} (hz : ‖z‖ < 1) (v : V) :
    fderiv ℝ (fun z : V => (z, σ * gprof ‖z‖)) z v = (v, σ * gcapDeriv z v) := by
  have h : HasFDerivAt (fun z : V => (z, σ * gprof ‖z‖))
      ((ContinuousLinearMap.id ℝ V).prod (σ • gcapDeriv z)) z :=
    (hasFDerivAt_id z).prodMk ((hasFDerivAt_gcap hz).const_mul σ)
  rw [h.fderiv]; rfl

omit [FiniteDimensional ℂ V] in
lemma capNormal_perp {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : V} (hz : ‖z‖ < 1) (v : V) :
    g1pair (Heis.ofProd (z, σ * gprof ‖z‖)) (capNormal σ z) (v, σ * gcapDeriv z v) = 0 := by
  have hs := sqrt_one_sub_norm_sq_pos (mem_ball_zero_iff.mpr hz)
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  simp only [g1pair, Θ, capNormal, gcapDeriv, normSmul, Heis.ofProd_z, smul_apply,
    innerSL_apply_apply, smul_eq_mul, rip_sub_left, rip_rsmul_left]
  rw [← rip_eq_inner, rip_rsmul_left]
  set s := Real.sqrt (1 - ‖z‖ ^ 2)
  field_simp
  linear_combination (-(‖z‖ * rip z v)) * hσ2

omit [FiniteDimensional ℂ V] in
lemma g1pair_Xc {u : ℝ} {ζ : V} (hζ : ‖ζ‖ = 1) (a : ℝ) (w : V) :
    g1pair (ι u ζ) (Nm u ζ) (Xc u a ζ w) = Real.cos u ^ 3 * rip ζ w := by
  have h1 := Nm_perp_dιu hζ u
  have h2 := Nm_pair_dιw u ζ w
  simp only [g1pair, Θ, Xc, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, rip_add_right, rip_rsmul_right] at h1 h2 ⊢
  linear_combination a * h1 + h2

omit [FiniteDimensional ℂ V] in
/-- `ζ = w/|w|` is a unit vector, so its derivative is orthogonal to it. -/
lemma rip_polarMap_fderiv {w : V} (hw : w ≠ 0) (v : V) :
    rip (polarMap w).2 (fderiv ℝ polarMap w v).2 = 0 := by
  have hd : DifferentiableAt ℝ polarMap w := (contDiffAt_polarMap hw).differentiableAt (by simp)
  have hx := hasDerivAt_line hd v
  have hs : HasDerivAt (fun s : ℝ => (polarMap (w + s • v)).2) (fderiv ℝ polarMap w v).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hx
  have h1 := hasDerivAt_rip hs hs
  have h0v : w + (0 : ℝ) • v = w := by simp
  simp only [h0v] at h1
  have hconst : (fun s : ℝ => rip (polarMap (w + s • v)).2 (polarMap (w + s • v)).2) =ᶠ[𝓝 0]
      fun _ => 1 := by
    have hc : ContinuousAt (fun s : ℝ => w + s • v) 0 := by fun_prop
    have hU : ∀ᶠ s in 𝓝 (0 : ℝ), w + s • v ∈ ({0}ᶜ : Set V) :=
      hc.preimage_mem_nhds (by rw [h0v]; exact isOpen_compl_singleton.mem_nhds hw)
    filter_upwards [hU] with s hs'
    rw [rip_self, norm_polarMap_snd hs']; norm_num
  have hzero := h1.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hconst)
  rw [rip_comm (fderiv ℝ polarMap w v).2] at hzero
  linarith

omit [FiniteDimensional ℂ V] in
lemma equator_perp {w : V} (hw : w ∈ annulus) (v : V) :
    g1pair (Heis.ofProd (merid (polarMap w))) (Nmod (merid (polarMap w)))
      (fderiv ℝ (fun w : V => merid (polarMap w)) w v) = 0 := by
  have h0 := ne_zero_of_mem_annulus hw
  have hζ := norm_polarMap_snd h0
  rw [fderiv_equatorMap hw, ContinuousLinearMap.comp_apply]
  set x := fderiv ℝ polarMap w v
  have e : x = (x.1, x.2) := rfl
  rw [e, fderiv_merid_apply]
  have e2 : merid (polarMap w) = toProd (ι (polarMap w).1 (polarMap w).2) := rfl
  rw [e2, Nmod_ι (abs_polarMap_fst_lt hw) hζ, Heis.ofProd_toProd, g1pair_Xc hζ,
    rip_polarMap_fderiv h0, mul_zero]

omit [FiniteDimensional ℂ V] in
lemma equator_normal_contDiffOn :
    ContDiffOn ℝ 1 (fun w : V => Nmod (merid (polarMap w))) annulus := by
  have hN : ContDiff ℝ ⊤ (fun x : ℝ × V => Nm x.1 x.2) := by
    have e : (fun x : ℝ × V => Nm x.1 x.2) =
        fun x => ((Real.cos x.1 : ℂ) • eJ (-(2 * x.1)) • x.2, Real.sin x.1) := rfl
    rw [e]
    refine ContDiff.prodMk ?_ (Real.contDiff_sin.comp contDiff_fst)
    refine ContDiff.smul (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp contDiff_fst)) ?_
    exact ContDiff.smul (contDiff_eJ.comp (contDiff_fst.const_smul (2 : ℝ)).neg) contDiff_snd
  refine ContDiffOn.congr (f := fun w : V => Nm (polarMap w).1 (polarMap w).2) ?_ ?_
  · intro w hw
    exact ((hN.contDiffAt.comp w (contDiffAt_polarMap (ne_zero_of_mem_annulus hw))).of_le
      le_top).contDiffWithinAt
  · intro w hw
    exact Nmod_ι (abs_polarMap_fst_lt hw) (norm_polarMap_snd (ne_zero_of_mem_annulus hw))

/-! ### The atlas of `𝒮_a` -/

/-- The atlas of `𝒮_a`: the equatorial chart (`none`) and the two polar charts (`some true` for
`t > 0`, `some false` for `t < 0`). -/
def modelAtlas (a : Heis V) : Option Bool → C2Chart V (modelSet a)
  | none => equatorChart a
  | some true => polarChart a 1 (Or.inl rfl)
  | some false => polarChart a (-1) (Or.inr rfl)

omit [FiniteDimensional ℂ V] in
lemma ofProd_ltr (a : Heis V) (x : V × ℝ) : Heis.ofProd (ltr a x) = a * Heis.ofProd x := rfl

omit [FiniteDimensional ℂ V] in
lemma modelNormal_ltr (a : Heis V) (x : V × ℝ) : modelNormal a (ltr a x) = Nmod x := by
  simp only [modelNormal, ltr_inv_ltr]

/-- Normality and `C¹` regularity along `modelChart a U φ` reduce to the same properties of
`Nmod` along `φ` (frame coordinates are invariant under left translations, `g1pair_dL`). -/
lemma modelChart_normal (a : Heis V) {U : Set V} {φ : V → V × ℝ} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 2 φ U) (himm : ∀ y ∈ U, Function.Injective (fderiv ℝ φ y))
    (hmaps : MapsTo φ U surfP)
    (hperp : ∀ y ∈ U, ∀ v, g1pair (Heis.ofProd (φ y)) (Nmod (φ y)) (fderiv ℝ φ y v) = 0) :
    ∀ y ∈ (modelChart a U φ hU hφ himm hmaps).U, ∀ v,
      g1pair (Heis.ofProd ((modelChart a U φ hU hφ himm hmaps).φ y))
        (modelNormal a ((modelChart a U φ hU hφ himm hmaps).φ y))
        (fderiv ℝ (modelChart a U φ hU hφ himm hmaps).φ y v) = 0 := by
  intro y hy v
  have hd : DifferentiableAt ℝ φ y :=
    (hφ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hl : DifferentiableAt ℝ (ltr a) (φ y) := (contDiff_ltr a).differentiable one_ne_zero _
  have e : fderiv ℝ (fun y => ltr a (φ y)) y = (fderiv ℝ (ltr a) (φ y)).comp (fderiv ℝ φ y) :=
    fderiv_comp y hl hd
  show g1pair (Heis.ofProd (ltr a (φ y))) (modelNormal a (ltr a (φ y)))
    (fderiv ℝ (fun y => ltr a (φ y)) y v) = 0
  rw [e, ContinuousLinearMap.comp_apply, fderiv_ltr_apply, modelNormal_ltr, ofProd_ltr,
    g1pair_dL]
  exact hperp y hy v

lemma modelChart_contDiff (a : Heis V) {U : Set V} {φ : V → V × ℝ} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 2 φ U) (himm : ∀ y ∈ U, Function.Injective (fderiv ℝ φ y))
    (hmaps : MapsTo φ U surfP) (hC : ContDiffOn ℝ 1 (fun y => Nmod (φ y)) U) :
    ContDiffOn ℝ 1 (modelNormal a ∘ (modelChart a U φ hU hφ himm hmaps).φ)
      (modelChart a U φ hU hφ himm hmaps).U := by
  refine hC.congr fun y _ => ?_
  show modelNormal a (ltr a (φ y)) = Nmod (φ y)
  exact modelNormal_ltr a (φ y)

/-- `modelNormal a` is a `C¹` unit normal of `𝒮_a` along the atlas `modelAtlas a`. -/
theorem modelAtlas_isUnitNormal (a : Heis V) :
    IsUnitNormal (modelSet a) (modelAtlas a) (modelNormal a) where
  unit p hp := Nmod_unit ((mem_modelSet_iff a p).mp hp)
  normal i := by
    rcases i with _ | _ | _
    · exact modelChart_normal a isOpen_annulus equatorMap_contDiffOn
        (fun _ hw => equatorMap_immersion hw) equatorMap_mapsTo fun w hw v => equator_perp hw v
    · exact modelChart_normal a Metric.isOpen_ball (capMap_contDiffOn _)
        (fun _ hy => capMap_immersion _ hy) (capMap_mapsTo (Or.inr rfl)) fun z hz v => by
        have hz' := mem_ball_zero_iff.mp hz
        rw [fderiv_capMap hz', Nmod_cap (Or.inr rfl) hz']
        exact capNormal_perp (Or.inr rfl) hz' v
    · exact modelChart_normal a Metric.isOpen_ball (capMap_contDiffOn _)
        (fun _ hy => capMap_immersion _ hy) (capMap_mapsTo (Or.inl rfl)) fun z hz v => by
        have hz' := mem_ball_zero_iff.mp hz
        rw [fderiv_capMap hz', Nmod_cap (Or.inl rfl) hz']
        exact capNormal_perp (Or.inl rfl) hz' v
  contDiff i := by
    rcases i with _ | _ | _
    · exact modelChart_contDiff a isOpen_annulus equatorMap_contDiffOn
        (fun _ hw => equatorMap_immersion hw) equatorMap_mapsTo equator_normal_contDiffOn
    · exact modelChart_contDiff a Metric.isOpen_ball (capMap_contDiffOn _)
        (fun _ hy => capMap_immersion _ hy) (capMap_mapsTo (Or.inr rfl))
        ((contDiffOn_capNormal (-1)).congr fun z hz =>
        Nmod_cap (Or.inr rfl) (mem_ball_zero_iff.mp hz))
    · exact modelChart_contDiff a Metric.isOpen_ball (capMap_contDiffOn _)
        (fun _ hy => capMap_immersion _ hy) (capMap_mapsTo (Or.inl rfl))
        ((contDiffOn_capNormal 1).congr fun z hz =>
        Nmod_cap (Or.inl rfl) (mem_ball_zero_iff.mp hz))

/-- The atlas covers `𝒮_a`. -/
theorem modelAtlas_cover (a : Heis V) :
    ∀ p ∈ modelSet a, ∃ i, p ∈ (modelAtlas a i).φ '' (modelAtlas a i).U := by
  intro p hp
  set q := ltr a⁻¹ p
  have hq : q ∈ (surfP : Set (V × ℝ)) := (mem_modelSet_iff a p).mp hp
  have hpq : p = ltr a q := (ltr_ltr_inv a p).symm
  obtain ⟨hq1, hq2⟩ := hq
  rcases hq1.lt_or_eq with h1 | h1
  · have hg := gprof_pos (norm_nonneg q.1) h1
    rcases le_or_gt 0 q.2 with h2 | h2
    · refine ⟨some true, q.1, mem_ball_zero_iff.mpr h1, ?_⟩
      show ltr a (q.1, 1 * gprof ‖q.1‖) = p
      rw [hpq, one_mul, ← hq2, abs_of_nonneg h2]
    · refine ⟨some false, q.1, mem_ball_zero_iff.mpr h1, ?_⟩
      show ltr a (q.1, -1 * gprof ‖q.1‖) = p
      rw [hpq, ← hq2, abs_of_neg h2, neg_one_mul, neg_neg]
  · have ht : q.2 = 0 := by rw [h1, gprof_one] at hq2; exact abs_eq_zero.mp hq2
    have hq0 : q.1 ≠ 0 := by intro h; rw [h, norm_zero] at h1; norm_num at h1
    refine ⟨none, q.1, ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩, ?_⟩
    show ltr a (merid (polarMap q.1)) = p
    rw [hpq]
    congr 1
    simp only [merid, polarMap, h1, sub_self, inv_one, one_smul]
    ext
    · simp [ι, eJ_zero, toProd]
    · simp [ι, tP, ht, toProd]

omit [FiniteDimensional ℂ V] in
/-- The outward normal: `modelNormal a` is, at every point of `𝒮_a`, its outward unit normal in the
sense of `IsOutwardNormalAt` (the chart normal `N_𝒮(u,ζ)` of CKL-RIG Proposition 2.1, or `±T` at the poles). -/
theorem modelNormal_outward (a : Heis V) :
    ∀ p ∈ modelSet a, IsOutwardNormalAt a p (modelNormal a p) := by
  intro p hp
  set q := ltr a⁻¹ p
  have hq : q ∈ (surfP : Set (V × ℝ)) := (mem_modelSet_iff a p).mp hp
  have hpq : Heis.ofProd p = a * Heis.ofProd q := by
    rw [← ofProd_ltr, ltr_ltr_inv]
  have hN : modelNormal a p = Nmod q := rfl
  rcases eq_or_ne q.1 0 with h0 | h0
  · have hsurf : Heis.ofProd q ∈ (surf : Set (Heis V)) := hq
    rcases surf_poles hsurf h0 with ht | ht
    · right; left
      have hqe : Heis.ofProd q = ⟨0, Real.pi / 4⟩ := Heis.ext h0 ht
      refine ⟨by rw [hpq, hqe], ?_⟩
      have hq' : q = ((0 : V), Real.pi / 4) := Prod.ext h0 ht
      rw [hN, hq']
      have : (0 : ℝ) ≤ Real.pi / 4 := by positivity
      simp [Nmod, tiltModel, this]
    · right; right
      have hqe : Heis.ofProd q = ⟨0, -(Real.pi / 4)⟩ := Heis.ext h0 ht
      refine ⟨by rw [hpq, hqe], ?_⟩
      have hq' : q = ((0 : V), -(Real.pi / 4)) := Prod.ext h0 ht
      rw [hN, hq']
      have : ¬ (0 : ℝ) ≤ -(Real.pi / 4) := by linarith [Real.pi_pos]
      simp [Nmod, tiltModel, this]
  · obtain ⟨u, ζ, hu, hζ, he⟩ := surf_eq_ι (p := Heis.ofProd q) hq h0
    left
    refine ⟨u, ζ, hu, hζ, by rw [hpq, he], ?_⟩
    have hq' : q = toProd (ι u ζ) := by rw [he]; rfl
    rw [hN, hq', Nmod_ι hu hζ]

omit [FiniteDimensional ℂ V] in
lemma gprof_le_pi_div_four {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : gprof r ≤ Real.pi / 4 := by
  rw [← gprof_zero]
  exact gprof_antitoneOn ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0

theorem isCompact_surfP : IsCompact (surfP : Set (V × ℝ)) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · rw [← frontier_bubbleP]; exact isClosed_frontier
  · refine (Metric.isBounded_closedBall (x := (0 : V × ℝ)) (r := 1)).subset ?_
    rintro q ⟨hq1, hq2⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, hq2]
    refine ⟨hq1, ?_⟩
    have := gprof_le_pi_div_four (norm_nonneg q.1) hq1
    linarith [Real.pi_lt_four]

theorem isCompact_modelSet (a : Heis V) : IsCompact (modelSet a) := by
  have : modelSet a = ltr a '' surfP := by
    ext x; rw [mem_modelSet_iff]
    constructor
    · intro h; exact ⟨_, h, ltr_ltr_inv a x⟩
    · rintro ⟨q, hq, rfl⟩; rwa [ltr_inv_ltr]
  rw [this]
  exact isCompact_surfP.image (contDiff_ltr a).continuous

/-- **Non-vacuity of the converse of CKL-RIG Proposition 2.2.** For `n ≥ 2`, the unit Pansu surface
`𝒮_a` with its explicit `C²` atlas `modelAtlas a` and outward unit normal `modelNormal a` satisfies all
hypotheses of `zero_energy`, and has zero centre energy (`𝔢 ≡ 0` on `Σ_reg`), by the converse direction
of `zero_energy` (the properties of the reconstructed centre). -/
theorem model_zeroCentreEnergy (hV : 2 ≤ Module.finrank ℂ V) (a : Heis V) :
    ZeroCentreEnergy (modelAtlas a) (modelNormal a) :=
  (zero_energy hV (finrank_real_of_complex V) (isCompact_modelSet a)
    (isConnected_modelSet (by omega) a) (modelAtlas a) (modelAtlas_cover a)
    (modelAtlas_isUnitNormal a)).mpr ⟨a, rfl, modelNormal_outward a⟩

/-- Both sides of `zero_energy` hold for `𝒮_a ⊂ ℍ²` (`V = ℂ²`). -/
example (a : Heis (EuclideanSpace ℂ (Fin 2))) :
    ZeroCentreEnergy (modelAtlas a) (modelNormal a) ∧
      ∃ b, modelSet a = modelSet b ∧ ∀ p ∈ modelSet a, IsOutwardNormalAt b p (modelNormal a p) :=
  ⟨model_zeroCentreEnergy (by simp) a, a, rfl, modelNormal_outward a⟩

end PansuC2
