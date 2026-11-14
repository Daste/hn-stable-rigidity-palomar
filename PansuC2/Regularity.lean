/-
`C¹` regularity of the inverse Gauss map (the inverse Gauss map of the Pansu sphere, last claim; used in the properties of the reconstructed centre
and CKL-RIG Lemma 3.4).

Proof: `s ↦ arcsin s + s√(1−s²)` has derivative `2√(1−s²)`,
continuous on `[−1,1]`, and `v ↦ |v|v` is `C¹` with derivative of norm `≤ 2|v|`. We show that
`𝒢⁻¹` is the restriction to `𝕊^{2n}` of the map
`IGext(N) = (|N_H|N_H + N_T JN_H, ½(arcsin N_T + N_T √(1−N_T²)))`, which is `C¹` on all of `V × ℝ`
(Mathlib's `arcsin`, `√` are extended constantly outside `[−1,1]`).
-/
module

public import PansuC2.Boundary

@[expose] public section

open Complex Filter Topology Set

noncomputable section

namespace PansuC2

/-- `h(s) = arcsin s + s√(1−s²)`. -/
def hfun (s : ℝ) : ℝ := Real.arcsin s + s * Real.sqrt (1 - s ^ 2)
/-- `h'(s) = 2√(1−s²)`. -/
def kfun (s : ℝ) : ℝ := 2 * Real.sqrt (1 - s ^ 2)

lemma continuous_kfun : Continuous kfun := by unfold kfun; fun_prop
lemma continuous_hfun : Continuous hfun := by unfold hfun; fun_prop

lemma hasDerivAt_hfun_of_lt {s : ℝ} (h1 : -1 < s) (h2 : s < 1) : HasDerivAt hfun (kfun s) s := by
  have hpos : 0 < 1 - s ^ 2 := by nlinarith
  have hq : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * s)) s := by
    refine HasDerivAt.congr_deriv (((hasDerivAt_id s).pow 2).const_sub 1) ?_; simp
  have := (Real.hasDerivAt_arcsin h1.ne' h2.ne).add ((hasDerivAt_id s).mul (hq.sqrt hpos.ne'))
  refine HasDerivAt.congr_deriv this ?_
  have e : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hpos.le
  have hs : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hpos
  simp only [id, kfun]
  field_simp
  nlinarith [e]

lemma hfun_of_one_le {s : ℝ} (h : 1 ≤ s) : hfun s = Real.pi / 2 := by
  rw [hfun, Real.arcsin_of_one_le h, Real.sqrt_eq_zero'.mpr (by nlinarith)]; ring

lemma hfun_of_le_neg_one {s : ℝ} (h : s ≤ -1) : hfun s = -(Real.pi / 2) := by
  rw [hfun, Real.arcsin_of_le_neg_one h, Real.sqrt_eq_zero'.mpr (by nlinarith)]; ring

lemma kfun_of_one_le_abs {s : ℝ} (h : 1 ≤ |s|) : kfun s = 0 := by
  rw [kfun, Real.sqrt_eq_zero'.mpr]; · ring
  have := sq_abs s; nlinarith

/-- `h` has derivative `2√(1−s²)` at every `s ∈ ℝ` (including `s = ±1`). -/
theorem hasDerivAt_hfun (s : ℝ) : HasDerivAt hfun (kfun s) s := by
  rcases lt_trichotomy s 1 with hs1 | rfl | hs1
  · rcases lt_trichotomy s (-1) with hs2 | rfl | hs2
    · -- constant near `s`
      have : hfun =ᶠ[𝓝 s] fun _ => -(Real.pi / 2) := by
        filter_upwards [Iio_mem_nhds hs2] with y hy using hfun_of_le_neg_one hy.le
      rw [kfun_of_one_le_abs (by rw [abs_of_neg (by linarith)]; linarith)]
      exact (hasDerivAt_const s _).congr_of_eventuallyEq this
    · -- `s = -1`: constant on the left, one-sided limit of the derivative on the right
      have hk : kfun (-1) = 0 := kfun_of_one_le_abs (by simp)
      rw [hk]
      have hL : HasDerivWithinAt hfun 0 (Iic (-1)) (-1) :=
        (hasDerivWithinAt_const (-1 : ℝ) _ (-(Real.pi / 2))).congr
          (fun y hy => hfun_of_le_neg_one hy) (hfun_of_le_neg_one le_rfl)
      have hR : HasDerivWithinAt hfun 0 (Ici (-1)) (-1) := by
        apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo (-1) 1)
        · intro y hy; exact (hasDerivAt_hfun_of_lt hy.1 hy.2).differentiableAt.differentiableWithinAt
        · exact continuous_hfun.continuousWithinAt
        · exact Ioo_mem_nhdsGT (by norm_num)
        · rw [← hk]
          refine (continuous_kfun.tendsto _).mono_left nhdsWithin_le_nhds |>.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (show (-1 : ℝ) < 1 by norm_num)] with y hy
          exact (hasDerivAt_hfun_of_lt hy.1 hy.2).deriv.symm
      have := hL.union hR
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · exact hasDerivAt_hfun_of_lt hs2 hs1
  · have hk : kfun 1 = 0 := kfun_of_one_le_abs (by simp)
    rw [hk]
    have hR : HasDerivWithinAt hfun 0 (Ici 1) 1 :=
      (hasDerivWithinAt_const (1 : ℝ) _ (Real.pi / 2)).congr
        (fun y hy => hfun_of_one_le hy) (hfun_of_one_le le_rfl)
    have hL : HasDerivWithinAt hfun 0 (Iic 1) 1 := by
      apply hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo (-1) 1)
      · intro y hy; exact (hasDerivAt_hfun_of_lt hy.1 hy.2).differentiableAt.differentiableWithinAt
      · exact continuous_hfun.continuousWithinAt
      · exact Ioo_mem_nhdsLT (by norm_num)
      · rw [← hk]
        refine (continuous_kfun.tendsto _).mono_left nhdsWithin_le_nhds |>.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with y hy
        exact (hasDerivAt_hfun_of_lt hy.1 hy.2).deriv.symm
    have := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have : hfun =ᶠ[𝓝 s] fun _ => Real.pi / 2 := by
      filter_upwards [Ioi_mem_nhds hs1] with y hy using hfun_of_one_le hy.le
    rw [kfun_of_one_le_abs (by rw [abs_of_pos (by linarith)]; linarith)]
    exact (hasDerivAt_const s _).congr_of_eventuallyEq this

/-- `h` is `C¹` on `ℝ`. -/
theorem contDiff_hfun : ContDiff ℝ 1 hfun := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_hfun s).differentiableAt, ?_⟩
  have : deriv hfun = kfun := funext fun s => (hasDerivAt_hfun s).deriv
  rw [this]; exact continuous_kfun

section NormSmul

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

/-- `φ(v) = |v| v`. -/
def normSmul (v : V) : V := ‖v‖ • v

lemma hasFDerivAt_normSmul_zero : HasFDerivAt (normSmul (V := V)) (0 : V →L[ℝ] V) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, normSmul, norm_zero, zero_smul, sub_zero, zero_apply]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : V) hc] with h hh
  rw [mem_ball_zero_iff] at hh
  rw [norm_smul, norm_norm]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

lemma contDiffAt_normSmul {v : V} (hv : v ≠ 0) : ContDiffAt ℝ 1 (normSmul (V := V)) v := by
  have h1 : ContDiffAt ℝ 1 (fun w : V => ‖w‖) v := contDiffAt_norm ℝ hv
  exact h1.smul contDiffAt_id

lemma differentiable_normSmul : Differentiable ℝ (normSmul (V := V)) := by
  intro v
  rcases eq_or_ne v 0 with rfl | hv
  · exact hasFDerivAt_normSmul_zero.differentiableAt
  · exact (contDiffAt_normSmul hv).differentiableAt one_ne_zero

/-- `‖Dφ(v)‖ ≤ 2|v|` (proof of the inverse Gauss map of the Pansu sphere). -/
lemma norm_fderiv_normSmul_le (v : V) : ‖fderiv ℝ (normSmul (V := V)) v‖ ≤ 2 * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [hasFDerivAt_normSmul_zero.fderiv]; simp
  · have hn : HasFDerivAt (fun w : V => ‖w‖) (fderiv ℝ (fun w : V => ‖w‖) v) v :=
      ((contDiffAt_norm ℝ (n := 1) hv).differentiableAt one_ne_zero).hasFDerivAt
    have h := hn.smul (hasFDerivAt_id v)
    have hφ : (normSmul (V := V)) = (fun w : V => ‖w‖) • id := by
      funext w; simp [normSmul]
    rw [hφ, h.fderiv]
    have hl : ‖fderiv ℝ (fun w : V => ‖w‖) v‖ ≤ 1 := by
      have := norm_fderiv_le_of_lipschitz ℝ (x₀ := v) (lipschitzWith_one_norm (E := V))
      simpa using this
    calc ‖‖v‖ • ContinuousLinearMap.id ℝ V + (fderiv ℝ (fun w : V => ‖w‖) v).smulRight (id v)‖
        ≤ ‖‖v‖ • ContinuousLinearMap.id ℝ V‖ + ‖(fderiv ℝ (fun w : V => ‖w‖) v).smulRight (id v)‖ :=
          norm_add_le _ _
      _ ≤ ‖v‖ * 1 + 1 * ‖v‖ := by
          gcongr
          · rw [norm_smul, norm_norm]; gcongr; exact ContinuousLinearMap.norm_id_le
          · rw [ContinuousLinearMap.norm_smulRight_apply]; gcongr; simp
      _ = 2 * ‖v‖ := by ring

/-- `v ↦ |v| v` is `C¹`. -/
theorem contDiff_normSmul : ContDiff ℝ 1 (normSmul (V := V)) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_normSmul, continuous_iff_continuousAt.mpr fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · rw [ContinuousAt, hasFDerivAt_normSmul_zero.fderiv]
    apply squeeze_zero_norm (fun w => norm_fderiv_normSmul_le w)
    have : Continuous (fun w : V => 2 * ‖w‖) := by fun_prop
    simpa using this.tendsto 0
  · exact (contDiffAt_normSmul hv).continuousAt_fderiv (by norm_num)

end NormSmul

section IGext

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The extension `IGext(N) = (|N_H|N_H + N_T JN_H, ½ h(N_T))` of `𝒢⁻¹` to `V × ℝ`. -/
def IGext (N : V × ℝ) : V × ℝ := (normSmul N.1 + ((N.2 : ℝ) : ℂ) • (I • N.1), hfun N.2 / 2)

/-- `IGext` is `C¹` on `V × ℝ`. -/
theorem contDiff_IGext : ContDiff ℝ 1 (IGext (V := V)) := by
  unfold IGext
  refine ContDiff.prodMk ?_ ?_
  · refine (contDiff_normSmul.comp contDiff_fst).add ?_
    have h1 : ContDiff ℝ 1 (fun N : V × ℝ => ((N.2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ 1 (fun N : V × ℝ => I • N.1) := (contDiff_fst.const_smul I)
    exact h1.smul h2
  · exact (contDiff_hfun.comp contDiff_snd).div_const 2

/-- the inverse Gauss map of the Pansu sphere: on the unit sphere `𝕊^{2n}`, `𝒢⁻¹ = IGext`, so `𝒢⁻¹` is the restriction of a
`C¹` map. -/
theorem IG_eq_IGext {N : V × ℝ} (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) : Heis.toProd (IG N) = IGext N := by
  have hn : ‖N.1‖ = Real.sqrt (1 - N.2 ^ 2) := by
    rw [show 1 - N.2 ^ 2 = ‖N.1‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  simp only [Heis.toProd, IG, IGext, normSmul, hfun, ← hn]
  ext
  · simp only [Complex.coe_smul]
  · rfl

end IGext

section CentreReg

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma contDiff_ω {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → V}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (fun e => ω (f e) (g e)) := by
  unfold ω
  exact Complex.imCLM.contDiff.comp (hg.inner ℂ hf)

/-- The centre as a function of the point `x` and of an arbitrary `N ∈ V × ℝ`, using `IGext`. -/
def CenExt (x N : V × ℝ) : V × ℝ :=
  (x.1 - (IGext N).1, x.2 - (IGext N).2 + ω x.1 (-(IGext N).1))

/-- the properties of the reconstructed centre: `𝒞` is `C¹` in `(x, N)` (hence along a `C²` hypersurface, where `N` is `C¹`,
including at characteristic points): it is the restriction to `|N| = 1` of the `C¹` map `CenExt`. -/
theorem contDiff_CenExt : ContDiff ℝ 1 (fun p : (V × ℝ) × (V × ℝ) => CenExt p.1 p.2) := by
  have hI : ContDiff ℝ 1 (fun p : (V × ℝ) × (V × ℝ) => IGext p.2) := contDiff_IGext.comp contDiff_snd
  unfold CenExt
  refine ContDiff.prodMk ?_ ?_
  · exact (contDiff_fst.comp contDiff_fst).sub (contDiff_fst.comp hI)
  · refine ((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp hI)).add ?_
    exact contDiff_ω (contDiff_fst.comp contDiff_fst) (contDiff_fst.comp hI).neg

theorem Cen_eq_CenExt (x : Heis V) {N : V × ℝ} (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) :
    Heis.toProd (Cen x N) = CenExt (Heis.toProd x) N := by
  have h := IG_eq_IGext hN
  simp only [Heis.toProd, Prod.ext_iff] at h
  simp only [Heis.toProd, Cen, CenExt, Heis.mul_z, Heis.mul_t, Heis.inv_z, Heis.inv_t, ← h.1, ← h.2,
    sub_eq_add_neg]

/-- CKL-RIG Lemma 3.4: the test field `X_F(x) = Dil_{𝒞(x)}(x)` is a polynomial in `(𝒞(x), x)`,
hence `C¹` in `(x, N)`. -/
def XFExt (x N : V × ℝ) : V × ℝ :=
  let c := CenExt x N
  (x.1 - c.1, 2 * (x.2 - c.2 + ω (-c.1) x.1) + ω c.1 (x.1 - c.1))

theorem XF_eq_XFExt (x : Heis V) {N : V × ℝ} (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) :
    Heis.DilAt (Cen x N) x = XFExt (Heis.toProd x) N := by
  have h := Cen_eq_CenExt x hN
  simp only [Heis.toProd, Prod.ext_iff] at h
  simp only [Heis.DilAt, Heis.dL, Heis.Dil, XFExt, Heis.toProd, ← h.1, ← h.2, Heis.mul_z, Heis.mul_t,
    Heis.inv_z, Heis.inv_t]
  ext
  · simp [sub_eq_add_neg, add_comm]
  · simp only [sub_eq_add_neg, add_comm]

theorem contDiff_XFExt : ContDiff ℝ 1 (fun p : (V × ℝ) × (V × ℝ) => XFExt p.1 p.2) := by
  have hC := contDiff_CenExt (V := V)
  have hx : ContDiff ℝ 1 (fun p : (V × ℝ) × (V × ℝ) => p.1) := contDiff_fst
  unfold XFExt
  refine ContDiff.prodMk ?_ ?_
  · exact (contDiff_fst.comp hx).sub (contDiff_fst.comp hC)
  · refine (((contDiff_snd.comp hx).sub (contDiff_snd.comp hC)).add
      (contDiff_ω (contDiff_fst.comp hC).neg (contDiff_fst.comp hx))).const_smul (2 : ℝ) |>.add ?_
      |> fun h => by simpa [smul_eq_mul] using h
    exact contDiff_ω (contDiff_fst.comp hC) ((contDiff_fst.comp hx).sub (contDiff_fst.comp hC))

end CentreReg

end PansuC2
