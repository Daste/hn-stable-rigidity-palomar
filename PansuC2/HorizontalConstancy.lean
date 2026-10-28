/-
CKL-RIG Lemma 2.4 (context, the characterization of Pansu spheres by zero centre energy), `C²` version.

Setting (as in `CharInterior.lean`): `Σ` is given on a connected open set `U ⊆ E`, `dim_ℝ E = 2n`,
by a `C²` immersion `φ : E → ℍⁿ ≅ V × ℝ`. A function on `Σ` is a function `f` on `U`
(`f = ψ ∘ φ`). At `y ∈ U`, a vector `v ∈ E` is mapped to the tangent vector `dφ_y v`, which is
horizontal iff `Θ(dφ_y v) = 0`; `y` is noncharacteristic iff some `dφ_y v` is not horizontal.
The hypothesis `Xψ = 0 for X ∈ 𝒟 ∩ TΣ*` reads: at noncharacteristic `y`, `df_y v = 0` whenever
`Θ(dφ_y v) = 0`.

Proved: if `n ≥ 2` and **`f` is `C²`** (CKL-RIG Lemma 2.4: `ψ ∈ C¹`), then `f` is constant on `U`.

Proof (pointwise version of the argument `dψ = aΘ_Σ`, `a Θ_Σ ∧ dΘ_Σ = 0`): near a noncharacteristic
point `df = a·θ` with `θ = φ^*Θ`; differentiating and using the symmetry of `D²f` gives
`a(dθ)(v,w) = 0` for `v, w ∈ ker θ`, and `dθ(v,w) = 2⟨J dφ_z w, dφ_z v⟩`, which is `≠ 0` for suitable
`v, w ∈ ker θ` when `n ≥ 2` (`exists_J_pair`). So `df = 0` on the noncharacteristic set, which is
dense (`char_interior`), hence everywhere.

The `C¹` version (as stated in CKL-RIG Lemma 2.4, and as used in CKL-RIG Proposition 2.2 for the `C¹` centre
`𝒞` of a `C²` hypersurface) is `horizontal_constancy_C1` in `HorizontalConstancyC1.lean`, together with
the passage to a connected hypersurface (`horizontal_constancy_hypersurface`).
-/
module

public import PansuC2.NormalData

@[expose] public section

open Complex Filter Topology

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Multiplication by `i` as a real-linear automorphism of `V`. -/
def Jequiv : V ≃ₗ[ℝ] V where
  toFun x := I • x
  invFun x := (-I) • x
  map_add' := smul_add I
  map_smul' r x := smul_comm I r x
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]

/-- For `n ≥ 2`, every real subspace `S ⊆ V` of dimension `≥ 2n − 1` contains `a ≠ 0` with
`Ja ∈ S` (the complex tangent space `𝒟^ℂ_Σ` is nonzero). -/
lemma exists_J_pair [FiniteDimensional ℂ V] (hV : 2 ≤ Module.finrank ℂ V) (S : Submodule ℝ V)
    (hS : 2 * Module.finrank ℂ V ≤ Module.finrank ℝ S + 1) : ∃ a ∈ S, a ≠ 0 ∧ I • a ∈ S := by
  set T := S.map (Jequiv (V := V)).toLinearMap
  have hT : Module.finrank ℝ T = Module.finrank ℝ S := LinearEquiv.finrank_map_eq Jequiv S
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S T
  have h2 : Module.finrank ℝ ↥(S ⊔ T) ≤ 2 * Module.finrank ℂ V := by
    rw [← finrank_real_of_complex]; exact Submodule.finrank_le _
  have h3 : 0 < Module.finrank ℝ ↥(S ⊓ T) := by omega
  have hne : S ⊓ T ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at h3; exact lt_irrefl 0 h3
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨hbS, hbT⟩ := Submodule.mem_inf.mp hb
  obtain ⟨c, hcS, hc⟩ := Submodule.mem_map.mp hbT
  refine ⟨c, hcS, ?_, ?_⟩
  · rintro rfl; apply hb0; rw [← hc]; simp
  · have : I • c = b := hc
    rw [this]; exact hbS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Θc_sub_smul (p a b : V × ℝ) (c : ℝ) : Θc p (a - c • b) = Θc p a - c * Θc p b := by
  simp only [Θc, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    rip_sub_right, rip_rsmul_right]; ring

/-- `θ_y(v) = Θ(dφ_y v)` as a linear functional in `v`. -/
def thetaL (φ : E → V × ℝ) (y : E) : E →ₗ[ℝ] ℝ where
  toFun v := Θc (φ y) (fderiv ℝ φ y v)
  map_add' v w := by simp [Θc, rip_add_right]; ring
  map_smul' c v := by simp [Θc, rip_rsmul_right]; ring

/-- Near a noncharacteristic point, `df = a θ` along every line: the second derivative of `f`
in directions `w, v` with `θ_{y₀}(v) = 0` is `a(y₀)·∂_w(θ v)`. -/
lemma second_deriv_eq {φ : E → V × ℝ} {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    {y0 : E} (hy0 : y0 ∈ U) (hφ0 : ContDiffAt ℝ 2 φ y0) (hf0 : ContDiffAt ℝ 2 f y0)
    (hhor : ∀ y ∈ U, (∃ v, Θc (φ y) (fderiv ℝ φ y v) ≠ 0) →
      ∀ v, Θc (φ y) (fderiv ℝ φ y v) = 0 → fderiv ℝ f y v = 0)
    {v0 : E} (hv0 : Θc (φ y0) (fderiv ℝ φ y0 v0) ≠ 0) {v : E}
    (hv : Θc (φ y0) (fderiv ℝ φ y0 v) = 0) (w : E) :
    fderiv ℝ (fderiv ℝ f) y0 w v =
      fderiv ℝ f y0 v0 / Θc (φ y0) (fderiv ℝ φ y0 v0) *
      ((fderiv ℝ (fderiv ℝ φ) y0 w v).2 + (rip (I • (φ y0).1) (fderiv ℝ (fderiv ℝ φ) y0 w v).1 +
        rip (I • (fderiv ℝ φ y0 w).1) (fderiv ℝ φ y0 v).1)) := by
  set θ : ℝ → E → ℝ := fun s u => Θc (φ (y0 + s • w)) (fderiv ℝ φ (y0 + s • w) u)
  have hθv0 := hasDerivAt_theta_line hφ0 v0 w
  have hθv := hasDerivAt_theta_line hφ0 v w
  have hdf0 := hasDerivAt_fderiv_line hf0 v0 w
  have hdf := hasDerivAt_fderiv_line hf0 v w
  have h00 : θ 0 v0 ≠ 0 := by simpa [θ] using hv0
  have ha := hdf0.div hθv0 h00
  have hprod := ha.mul hθv
  -- eventual identity `df v = a · θ v` along the line
  have hl : Tendsto (fun s : ℝ => y0 + s • w) (𝓝 0) (𝓝 y0) := by
    have : Continuous (fun s : ℝ => y0 + s • w) := by fun_prop
    simpa using this.tendsto 0
  have hev : (fun s : ℝ => fderiv ℝ f (y0 + s • w) v) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => fderiv ℝ f (y0 + s • w) v0 / θ s v0 * θ s v) := by
    have hne : ∀ᶠ s in 𝓝 (0 : ℝ), θ s v0 ≠ 0 :=
      hθv0.continuousAt.eventually_ne h00
    filter_upwards [hne, hl.eventually (hU.mem_nhds hy0)] with s hs hsU
    have hker : Θc (φ (y0 + s • w)) (fderiv ℝ φ (y0 + s • w) (v - (θ s v / θ s v0) • v0)) = 0 := by
      rw [map_sub, map_smul, Θc_sub_smul]
      simp only [θ] at hs ⊢
      field_simp; ring
    have := hhor _ hsU ⟨v0, hs⟩ _ hker
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    rw [this]; field_simp
  have h := hdf.unique (hprod.congr_of_eventuallyEq hev)
  rw [h]
  have hv' : θ 0 v = 0 := by simpa [θ] using hv
  simp only [θ, Pi.div_apply, zero_smul, add_zero] at hv' ⊢
  rw [hv']; ring

/-- At a noncharacteristic point, `df = 0` (for `n ≥ 2`). -/
lemma df_zero_noncharacteristic [FiniteDimensional ℂ V] (hV : 2 ≤ Module.finrank ℂ V)
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    {φ : E → V × ℝ} {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    {y0 : E} (hy0 : y0 ∈ U) (hφ0 : ContDiffAt ℝ 2 φ y0) (hf0 : ContDiffAt ℝ 2 f y0)
    (hinj : Function.Injective (fderiv ℝ φ y0))
    (hhor : ∀ y ∈ U, (∃ v, Θc (φ y) (fderiv ℝ φ y v) ≠ 0) →
      ∀ v, Θc (φ y) (fderiv ℝ φ y v) = 0 → fderiv ℝ f y v = 0)
    (hnc : ∃ v, Θc (φ y0) (fderiv ℝ φ y0 v) ≠ 0) : fderiv ℝ f y0 = 0 := by
  obtain ⟨v0, hv0⟩ := hnc
  set D := fderiv ℝ φ y0
  set a0 := fderiv ℝ f y0 v0 / Θc (φ y0) (D v0)
  set K := LinearMap.ker (thetaL φ y0)
  have hK : ∀ v ∈ K, Θc (φ y0) (D v) = 0 := fun v hv => hv
  -- `E(w,v) − E(v,w) = 2⟨J dφ_z w, dφ_z v⟩`, so `a₀ ⟨J dφ_z w, dφ_z v⟩ = 0` on `K`
  have hsymf := hf0.isSymmSndFDerivAt (by simp [minSmoothness])
  have hsymφ := hφ0.isSymmSndFDerivAt (by simp [minSmoothness])
  have key : ∀ v ∈ K, ∀ w ∈ K, a0 * rip (I • (D w).1) (D v).1 = 0 := by
    intro v hv w hw
    have h1 := second_deriv_eq hU hy0 hφ0 hf0 hhor hv0 (hK v hv) w
    have h2 := second_deriv_eq hU hy0 hφ0 hf0 hhor hv0 (hK w hw) v
    rw [hsymf w v, hsymφ w v] at h1
    have h3 : rip (I • (D v).1) (D w).1 = -rip (I • (D w).1) (D v).1 := by
      rw [rip_I_left, rip_comm]
    rw [h3] at h2
    have : a0 * (2 * rip (I • (D w).1) (D v).1) = 0 := by
      have := h1.symm.trans h2
      simp only [a0, D] at this ⊢
      linarith
    linarith
  -- the `z`-part of `dφ` is injective on `K`; its image has dimension `≥ 2n − 1`
  let L : K →ₗ[ℝ] V := (LinearMap.fst ℝ V ℝ).comp ((D : E →ₗ[ℝ] V × ℝ).comp K.subtype)
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv1 : (D v).1 = 0 := hv
    have hΘ := hK v v.2
    simp only [Θc, hv1, rip_zero_right, add_zero] at hΘ
    have : D v = 0 := Prod.ext hv1 hΘ
    exact Subtype.ext (hinj (by rw [this]; simp))
  have hKdim : Module.finrank ℝ E ≤ Module.finrank ℝ K + 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (thetaL φ y0)
    have : Module.finrank ℝ (LinearMap.range (thetaL φ y0)) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range (thetaL φ y0))
      simpa using this
    have e : Module.finrank ℝ K = Module.finrank ℝ (LinearMap.ker (thetaL φ y0)) := rfl
    omega
  have hSdim : Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ K :=
    LinearMap.finrank_range_of_inj hLinj
  obtain ⟨a, haS, ha0, hIaS⟩ := exists_J_pair hV (LinearMap.range L) (by omega)
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp haS
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hIaS
  have hw' : (D w).1 = a := hw
  have hv' : (D v).1 = I • a := hv
  have h := key v v.2 w w.2
  rw [hw', hv', rip_I_I, rip_self] at h
  have ha0' : a0 = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) (norm_ne_zero_iff.mpr ha0)
  -- conclude `df_{y₀} = 0`
  have hdf0 : fderiv ℝ f y0 v0 = 0 := by
    have : fderiv ℝ f y0 v0 / Θc (φ y0) (D v0) = 0 := ha0'
    rcases div_eq_zero_iff.mp this with h | h
    · exact h
    · exact absurd h hv0
  ext v
  have hker : Θc (φ y0) (D (v - (Θc (φ y0) (D v) / Θc (φ y0) (D v0)) • v0)) = 0 := by
    rw [map_sub, map_smul, Θc_sub_smul]; field_simp; ring
  have := hhor y0 hy0 ⟨v0, hv0⟩ _ hker
  rw [map_sub, map_smul, smul_eq_mul, hdf0, mul_zero, sub_zero] at this
  simpa using this

/-- CKL-RIG Lemma 2.4 (`C²` version): `n ≥ 2`, `Σ` given on a connected open `U` by a `C²`
immersion `φ`, `f` of class `C²` on `U` with `Xf = 0` for all `X ∈ 𝒟 ∩ TΣ*`. Then `f` is constant. -/
theorem horizontal_constancy [FiniteDimensional ℂ V] (hV : 2 ≤ Module.finrank ℂ V)
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    {φ : E → V × ℝ} {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hφ : ContDiffOn ℝ 2 φ U) (himm : ∀ y ∈ U, Function.Injective (fderiv ℝ φ y))
    (hf : ContDiffOn ℝ 2 f U)
    (hhor : ∀ y ∈ U, (∃ v, Θc (φ y) (fderiv ℝ φ y v) ≠ 0) →
      ∀ v, Θc (φ y) (fderiv ℝ φ y v) = 0 → fderiv ℝ f y v = 0) :
    ∀ x ∈ U, ∀ y ∈ U, f x = f y := by
  have hd0 : ∀ y ∈ U, fderiv ℝ f y = 0 := by
    intro y hy
    by_contra hne
    have hφy : ContDiffAt ℝ 2 φ y := hφ.contDiffAt (hU.mem_nhds hy)
    have hfy : ContDiffAt ℝ 2 f y := hf.contDiffAt (hU.mem_nhds hy)
    have hcont : ContinuousAt (fderiv ℝ f) y := hfy.continuousAt_fderiv (by norm_num)
    have hne' : ∀ᶠ y' in 𝓝 y, fderiv ℝ f y' ≠ 0 := hcont.eventually_ne hne
    -- the noncharacteristic points are dense (density of the noncharacteristic part)
    have hfreq : ∃ᶠ y' in 𝓝 y, ∃ v, Θc (φ y') (fderiv ℝ φ y' v) ≠ 0 := by
      rw [Filter.Frequently]
      intro hall
      apply char_interior (by omega) hE hφy (himm y hy)
      filter_upwards [hall] with y' hy' v
      by_contra h
      exact hy' ⟨v, h⟩
    have hUev : ∀ᶠ y' in 𝓝 y, y' ∈ U := hU.mem_nhds hy
    obtain ⟨y', hnc, hy'U, hy'ne⟩ := (hfreq.and_eventually (hUev.and hne')).exists
    exact hy'ne (df_zero_noncharacteristic hV hE hU hy'U
      (hφ.contDiffAt (hU.mem_nhds hy'U)) (hf.contDiffAt (hU.mem_nhds hy'U)) (himm y' hy'U) hhor hnc)
  intro x hx y hy
  exact hU.is_const_of_fderiv_eq_zero hUc (hf.differentiableOn (by norm_num)) hd0 hx hy

end PansuC2
