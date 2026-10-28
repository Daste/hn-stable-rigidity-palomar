/-
The characteristic set of a `C²` hypersurface is Lebesgue-null in every chart (CKL-JS Corollary 2.2, the
consequence "the characteristic set is `σ₁`-null", in chart form; CKL-JS §2, "the same rank bound
holds at the zeros of `G_ι` in every chart").

Proof (chart-intrinsic, no graph chart needed). In a chart `φ` put `θ_v(y) = Θ(dφ_y v)`. The
characteristic points are the common zeros of the `θ_v`. At a characteristic point `y₀`, some `θ_v`
has nonzero differential: otherwise differentiating and antisymmetrizing (second derivatives of `φ`
are symmetric) gives `⟨J dφ_z w, dφ_z v⟩ = 0` for all `v, w`, while `dφ_z` is onto `V` (the argument
of density of the noncharacteristic part, `CharInterior.lean`; this is `rank DG ≥ n ≥ 1` of CKL-JS Corollary 2.2 in the
weakest form). The zero set of a `C¹` function with nonzero differential is null near the point
(`addHaar_zero_set_nhds`, via the Jacobian lemma `addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`
applied to `y ↦ y − h(y) v(y)`, which fixes the zero set and has singular differential there).
-/
module

public import PansuC2.ChartFunctionals

@[expose] public section

open Complex Filter Topology Set MeasureTheory Asymptotics

noncomputable section

namespace PansuC2

section ZeroSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Product rule at a zero of the scalar factor: only continuity of the vector factor is needed. -/
lemma hasFDerivAt_smul_of_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → ℝ} {v : E → F} {h' : E →L[ℝ] ℝ} {y : E}
    (hh : HasFDerivAt h h' y) (h0 : h y = 0) (hv : ContinuousAt v y) :
    HasFDerivAt (fun x => h x • v x) (h'.smulRight (v y)) y := by
  refine HasFDerivAt.of_isLittleO ?_
  have e : (fun x => h x • v x - h y • v y - (h'.smulRight (v y)) (x - y)) =
      fun x => (h x - h y) • (v x - v y) + (h x - h y - h' (x - y)) • v y := by
    funext x
    simp only [ContinuousLinearMap.smulRight_apply, h0, zero_smul, sub_zero, smul_sub, sub_smul]
    abel
  rw [e]
  refine IsLittleO.add ?_ ?_
  · have h1 : (fun x => h x - h y) =O[𝓝 y] fun x => ‖x - y‖ := hh.isBigO_sub.norm_right
    have h2 : (fun x => v x - v y) =o[𝓝 y] fun _ => (1 : ℝ) := by
      rw [isLittleO_one_iff]
      have := hv.tendsto.sub_const (v y)
      simpa using this
    have := h1.smul_isLittleO h2
    simp only [smul_eq_mul, mul_one] at this
    exact this.of_norm_right
  · refine IsBigO.trans_isLittleO ?_ hh.isLittleO
    exact IsBigO.of_bound ‖v y‖ (Eventually.of_forall fun x => by
      rw [norm_smul, mul_comm])

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The zero set of a `C¹` function `h` with `dh(y₀) ≠ 0` is Lebesgue-null near `y₀`.
(`y ↦ y − h(y) v(y)`, `v(y) = v₀/dh_y(v₀)`, fixes `{h = 0}` and has singular differential there.) -/
theorem addHaar_zero_set_nhds (μ : Measure E) [μ.IsAddHaarMeasure] {h : E → ℝ} {y₀ : E}
    (hh : ContDiffAt ℝ 1 h y₀) (hd : fderiv ℝ h y₀ ≠ 0) :
    ∃ u ∈ 𝓝 y₀, μ ({y | h y = 0} ∩ u) = 0 := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, fderiv ℝ h y₀ v₀ ≠ 0 := by
    by_contra hc; push Not at hc; exact hd (ContinuousLinearMap.ext hc)
  have hcont0 : ContinuousAt (fun y => fderiv ℝ h y v₀) y₀ :=
    (hh.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ 1 h y ∧ fderiv ℝ h y v₀ ≠ 0 :=
    (hh.eventually (by simp)).and (hcont0.eventually_ne hv₀)
  set u := interior {y | ContDiffAt ℝ 1 h y ∧ fderiv ℝ h y v₀ ≠ 0}
  have hu : u ∈ 𝓝 y₀ := interior_mem_nhds.mpr hev
  refine ⟨u, hu, ?_⟩
  set s := {y | h y = 0} ∩ u
  have hsu : ∀ y ∈ s, ContDiffAt ℝ 1 h y ∧ fderiv ℝ h y v₀ ≠ 0 := fun y hy =>
    (interior_subset (s := {y | ContDiffAt ℝ 1 h y ∧ fderiv ℝ h y v₀ ≠ 0}) hy.2 :)
  set v : E → E := fun y => (fderiv ℝ h y v₀)⁻¹ • v₀
  set F : E → E := fun y => y - h y • v y
  have hFs : F '' s = s := by
    refine Set.ext fun y => ⟨?_, fun hy => ⟨y, hy, by simp [F, hy.1.out]⟩⟩
    rintro ⟨x, hx, rfl⟩
    simpa [F, hx.1.out] using hx
  rw [← hFs]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (f' := fun y => ContinuousLinearMap.id ℝ E - (fderiv ℝ h y).smulRight (v y)) ?_ ?_
  · intro y hy
    obtain ⟨hC, hne⟩ := hsu y hy
    have hvc : ContinuousAt v y :=
      (((hC.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).inv₀ hne).smul
        continuousAt_const
    have h1 := hasFDerivAt_smul_of_eq_zero (hC.differentiableAt (by norm_num)).hasFDerivAt
      hy.1.out hvc
    exact ((hasFDerivAt_id y).sub h1).hasFDerivWithinAt
  · intro y hy
    obtain ⟨-, hne⟩ := hsu y hy
    rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hker
    have hv : v y ≠ 0 := smul_ne_zero (inv_ne_zero hne) (by rintro rfl; simp at hne)
    apply hv
    have : v y ∈ LinearMap.ker ((ContinuousLinearMap.id ℝ E -
        (fderiv ℝ h y).smulRight (v y) : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, FunLike.coe_sub,
        Pi.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, v,
        map_smul, smul_eq_mul]
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul, sub_self, smul_zero]
    rw [hker] at this
    exact this

end ZeroSet

section Char

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

/-- `θ_v(y) = Θ(dψ_y v)`, the contact form evaluated on the chart vector `∂_v ψ`. -/
def thetaC (ψ : E → V × ℝ) (v : E) (y : E) : ℝ := Θc (ψ y) (fderiv ℝ ψ y v)

lemma contDiffAt_thetaC {ψ : E → V × ℝ} {x : E} (hψ : ContDiffAt ℝ 2 ψ x) (v : E) :
    ContDiffAt ℝ 1 (thetaC ψ v) x := by
  have hD : ContDiffAt ℝ 1 (fun y => fderiv ℝ ψ y v) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hψ1 : ContDiffAt ℝ 1 ψ x := hψ.of_le (by norm_num)
  have e : thetaC ψ v = fun y => (fderiv ℝ ψ y v).2 +
      inner ℝ ((I : ℂ) • (ψ y).1) (fderiv ℝ ψ y v).1 := by
    funext y; simp [thetaC, Θc, rip_eq_real_inner]
  rw [e]
  exact hD.snd.add ((contDiffAt_const.smul hψ1.fst).inner ℝ hD.fst)

/-- At a characteristic point of a `C²` immersion (`dim E = 2n`, `n ≥ 1`) some `θ_v` has nonzero
differential (CKL-JS Corollary 2.2 in its weakest form, `rank DG ≥ 1` at zeros, in any chart). -/
theorem exists_fderiv_thetaC_ne_zero [FiniteDimensional ℂ V] (hV : 0 < Module.finrank ℂ V)
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    {ψ : E → V × ℝ} {x : E} (hψ : ContDiffAt ℝ 2 ψ x)
    (hinj : Function.Injective (fderiv ℝ ψ x)) (hhor : ∀ v, thetaC ψ v x = 0) :
    ∃ v, fderiv ℝ (thetaC ψ v) x ≠ 0 := by
  by_contra hc
  push Not at hc
  set D := fderiv ℝ ψ x
  have hsym := hψ.isSymmSndFDerivAt (by simp [minSmoothness])
  -- the line derivatives of the `θ_v` vanish
  have hA : ∀ v w, (fderiv ℝ (fderiv ℝ ψ) x w v).2 + (rip (I • (ψ x).1)
      (fderiv ℝ (fderiv ℝ ψ) x w v).1 + rip (I • (D w).1) (D v).1) = 0 := by
    intro v w
    have hl : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have hθ : HasFDerivAt (thetaC ψ v) (fderiv ℝ (thetaC ψ v) x) (x + (0 : ℝ) • w) := by
      simpa using ((contDiffAt_thetaC hψ v).differentiableAt (by norm_num)).hasFDerivAt
    have h1 := hθ.comp_hasDerivAt (0 : ℝ) hl
    rw [hc v] at h1
    simp only [zero_apply] at h1
    exact (hasDerivAt_theta_line hψ v w).unique h1
  have key : ∀ v w, rip (I • (D w).1) (D v).1 = 0 := by
    intro v w
    have h1 := hA v w
    have h2 := hA w v
    rw [hsym w v] at h1
    have h3 : rip (I • (D v).1) (D w).1 = -rip (I • (D w).1) (D v).1 := by
      rw [rip_I_left, rip_comm]
    rw [h3] at h2
    linarith
  let L : E →ₗ[ℝ] V := (LinearMap.fst ℝ V ℝ).comp (D : E →ₗ[ℝ] V × ℝ)
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv1 : (D v).1 = 0 := hv
    have hΘ : Θc (ψ x) (D v) = 0 := hhor v
    simp only [Θc, hv1, rip_zero_right, add_zero] at hΘ
    apply hinj
    rw [map_zero]
    exact Prod.ext hv1 hΘ
  have hdim : Module.finrank ℝ E = Module.finrank ℝ V := by
    rw [hE, finrank_real_of_complex]
  have hLsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hLinj
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos hV
  obtain ⟨a, ha⟩ := exists_ne (0 : V)
  obtain ⟨w, hw⟩ := hLsurj a
  obtain ⟨v, hv⟩ := hLsurj (I • a)
  have hw' : (D w).1 = a := hw
  have hv' : (D v).1 = I • a := hv
  have := key v w
  rw [hw', hv', rip_self, norm_smul, norm_I, one_mul] at this
  exact ha (norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this))

variable [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The characteristic set is null in every chart** (CKL-JS Corollary 2.2, consequence "the characteristic
set is `σ₁`-null", for an arbitrary `C²` chart of the atlas and Lebesgue measure on the chart domain).
`n ≥ 1`. -/
theorem addHaar_charSet_eq_zero (hV : 0 < Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) {S : Set (V × ℝ)} {ch : C2Chart E S}
    {N : V × ℝ → V × ℝ} (hN : ChartNormal ch N) (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ {y | y ∈ ch.U ∧ (N (ch.φ y)).1 = 0} = 0 := by
  refine measure_null_of_locally_null _ fun y₀ hy₀ => ?_
  obtain ⟨hy₀U, hy₀c⟩ := hy₀
  have hψ : ContDiffAt ℝ 2 ch.φ y₀ := ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy₀U)
  -- at characteristic points, every `θ_v` vanishes
  have hchar : ∀ y ∈ ch.U, (N (ch.φ y)).1 = 0 → ∀ v, thetaC ch.φ v y = 0 := by
    intro y hy hc v
    have h1 := hN.normal y hy v
    have h2 := hN.unit _ (ch.mapsTo hy)
    rw [g1pair_eq, hc, rip_zero_left, zero_add] at h1
    rw [hc, norm_zero] at h2
    have hN2 : (N (ch.φ y)).2 ≠ 0 := by rintro h; rw [h] at h2; norm_num at h2
    exact (mul_eq_zero.mp h1).resolve_left hN2
  obtain ⟨v, hv⟩ := exists_fderiv_thetaC_ne_zero hV hE hψ (ch.immersion y₀ hy₀U)
    (hchar y₀ hy₀U hy₀c)
  obtain ⟨u, hu, hμ⟩ := addHaar_zero_set_nhds μ (contDiffAt_thetaC hψ v) hv
  refine ⟨{y | y ∈ ch.U ∧ (N (ch.φ y)).1 = 0} ∩ u, inter_mem_nhdsWithin _ hu,
    measure_mono_null ?_ hμ⟩
  rintro y ⟨⟨hyU, hyc⟩, hyu⟩
  exact ⟨hchar y hyU hyc v, hyu⟩

/-- The zero set of the cofactor vector `G_φ` of a chart is the characteristic set, hence null. -/
theorem addHaar_cofG_zero_eq_zero (hV : 0 < Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) {S : Set (V × ℝ)} {ch : C2Chart E S}
    {N : V × ℝ → V × ℝ} (hN : ChartNormal ch N) (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ {y | y ∈ ch.U ∧ cofG b ch.φ y = 0} = 0 := by
  refine measure_mono_null ?_ (addHaar_charSet_eq_zero hV hE hN μ)
  rintro y ⟨hy, h0⟩
  refine ⟨hy, ?_⟩
  rw [cofG_chart hN b hy, neg_smul, neg_eq_zero] at h0
  exact (smul_eq_zero.mp h0).resolve_left (chartDet_ne_zero hN b hy)

end Char

end PansuC2
