/-
CKL-RIG Lemma 2.4 (context, the characterization of Pansu spheres by zero centre energy), `C¹` version on one chart.

Setting as in `HorizontalConstancy.lean`: `Σ` is given on a connected open `U ⊆ E`, `dim_ℝ E = 2n`,
by a `C²` immersion `φ : E → ℍⁿ ≅ V × ℝ`; `f = ψ ∘ φ` is now only `C¹`.

Proof. Near a noncharacteristic point `y₀`, `df = a θ` with `θ = φ^*Θ` (`C¹`) and `a` continuous.
Instead of the distributional identity `d(df ∧ θ) = 0` of the informal proof we use its integrated form on
small squares (`weak_closed_core`): for `v, w ∈ ker θ_{y₀}` go around the square
`y₀ + [0,h]v + [0,h]w`; the increments of `f` along the four edges sum to `0`, and by the mean value
inequality each increment is `a(y₀)·(explicit quadratic in h) + o(h²)` (first-order Taylor expansion of
`θ` at `y₀`, continuity of `a` at `y₀`). The quadratic terms add up to `a(y₀) h² dθ_{y₀}(v,w)`,
hence `a(y₀) dθ_{y₀}(v,w) = 0`. This is Stokes' theorem for `d(aθ)` on a square, which only needs
`f ∈ C¹`. The rest (the `J`-pair for `n ≥ 2`, density of noncharacteristic points) is as in the
`C²` version.
-/
module

public import PansuC2.HorizontalConstancy

@[expose] public section

open Complex Filter Topology Asymptotics

noncomputable section

namespace PansuC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One edge of the square: mean value inequality for `s ↦ F(y₁ + s u)` against a quadratic. -/
lemma edge_estimate {F : E → ℝ} {F' : E → E →L[ℝ] ℝ} {y1 u : E} {h η c0 c1 : ℝ} (hh : 0 ≤ h)
    (hF : ∀ s ∈ Set.Icc 0 h, HasFDerivAt F (F' (y1 + s • u)) (y1 + s • u))
    (hb : ∀ s ∈ Set.Icc 0 h, |F' (y1 + s • u) u - (c0 + c1 * s)| ≤ η) :
    |F (y1 + h • u) - F y1 - (c0 * h + c1 * h ^ 2 / 2)| ≤ η * h := by
  let k : ℝ → ℝ := fun s => F (y1 + s • u) - (c0 * s + c1 * s ^ 2 / 2)
  have hk : ∀ s ∈ Set.Icc 0 h,
      HasDerivWithinAt k (F' (y1 + s • u) u - (c0 + c1 * s)) (Set.Icc 0 h) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => y1 + s • u) u s := by
      simpa using ((hasDerivAt_id s).smul_const u).const_add y1
    have h2 := (hF s hs).comp_hasDerivAt s h1
    have h3 : HasDerivAt (fun s : ℝ => c0 * s + c1 * s ^ 2 / 2) (c0 + c1 * s) s := by
      have h : HasDerivAt (fun s : ℝ => c0 * s + c1 * s ^ 2 / 2)
          (c0 * 1 + c1 * (↑2 * s ^ (2 - 1)) / 2) s :=
        ((hasDerivAt_id' s).const_mul c0).add (((hasDerivAt_pow 2 s).const_mul c1).div_const 2)
      exact h.congr_deriv (by norm_num; ring)
    exact (h2.sub h3).hasDerivWithinAt
  have := norm_image_sub_le_of_norm_deriv_le_segment' hk
    (fun s hs => by rw [Real.norm_eq_abs]; exact hb s (Set.Ico_subset_Icc_self hs)) h ⟨hh, le_rfl⟩
  simp only [k, Real.norm_eq_abs] at this
  convert this using 2
  · simp; ring
  · ring

/-- `a·P − a(y₀)·P'(· − y₀) = o(y − y₀)` when `a` is continuous at `y₀` and `P` is differentiable
at `y₀` with `P(y₀) = 0`. -/
lemma littleO_aux {a P : E → ℝ} {P' : E →L[ℝ] ℝ} {y0 : E} (ha : ContinuousAt a y0)
    (hP : HasFDerivAt P P' y0) (hP0 : P y0 = 0) :
    (fun y => a y * P y - a y0 * P' (y - y0)) =o[𝓝 y0] (fun y => y - y0) := by
  have h1 : (fun y => P y - P y0 - P' (y - y0)) =o[𝓝 y0] (fun y => y - y0) := hP.isLittleO
  have h2 : (fun y => a y - a y0) =o[𝓝 y0] (fun _ => (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    have := ha.tendsto.sub_const (a y0)
    rw [sub_self] at this
    exact this
  have h3 : (fun y => P y) =O[𝓝 y0] (fun y => y - y0) := by
    simpa [hP0] using hP.isBigO_sub
  have h4 := h2.smul_isBigO h3
  simp only [one_smul, smul_eq_mul] at h4
  have h5 := h1.const_mul_left (a y0)
  refine (h4.add h5).congr_left (fun y => ?_)
  rw [hP0]; ring

/-- Integrated form of `d(a θ) = 0 ⇒ a dθ = 0` on `ker θ`: if `dF = a θ` in the directions `v, w`
near `y₀` (`P = θ(·)v`, `Q = θ(·)w`), `a` is continuous at `y₀`, `P, Q` are differentiable at `y₀`
and vanish there, then `a(y₀)·(∂_v Q − ∂_w P)(y₀) = 0`. -/
lemma weak_closed_core {F a P Q : E → ℝ} {F' : E → E →L[ℝ] ℝ} {P' Q' : E →L[ℝ] ℝ} {y0 v w : E}
    (hF : ∀ᶠ y in 𝓝 y0, HasFDerivAt F (F' y) y ∧ F' y v = a y * P y ∧ F' y w = a y * Q y)
    (ha : ContinuousAt a y0) (hP : HasFDerivAt P P' y0) (hQ : HasFDerivAt Q Q' y0)
    (hP0 : P y0 = 0) (hQ0 : Q y0 = 0) : a y0 * (Q' v - P' w) = 0 := by
  set a0 := a y0
  set X := a0 * (Q' v - P' w)
  set M := ‖v‖ + ‖w‖ + 1 with hM
  have hMpos : 0 < M := by positivity
  have hP1 := littleO_aux ha hP hP0
  have hQ1 := littleO_aux ha hQ hQ0
  have main : ∀ η > 0, |X| ≤ 4 * η * M := by
    intro η hη
    have hev := hF.and ((hP1.def hη).and (hQ1.def hη))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set h := δ / (2 * M) with hh
    have hh0 : 0 < h := by positivity
    have hhM : h * M < δ := by
      rw [hh, div_mul_eq_mul_div, mul_comm 2 M, ← div_div, mul_div_assoc, div_self hMpos.ne']
      linarith
    have key : ∀ s ∈ Set.Icc 0 h, ∀ t ∈ Set.Icc 0 h,
        HasFDerivAt F (F' (y0 + s • v + t • w)) (y0 + s • v + t • w) ∧
        |F' (y0 + s • v + t • w) v - a0 * (s * P' v + t * P' w)| ≤ η * h * M ∧
        |F' (y0 + s • v + t • w) w - a0 * (s * Q' v + t * Q' w)| ≤ η * h * M := by
      intro s hs t ht
      have hn : ‖y0 + s • v + t • w - y0‖ ≤ h * M := by
        have e : y0 + s • v + t • w - y0 = s • v + t • w := by abel
        rw [e]
        calc ‖s • v + t • w‖ ≤ ‖s • v‖ + ‖t • w‖ := norm_add_le _ _
          _ = s * ‖v‖ + t * ‖w‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1]
          _ ≤ h * ‖v‖ + h * ‖w‖ := by
            gcongr
            · exact hs.2
            · exact ht.2
          _ ≤ h * M := by rw [hM]; nlinarith [hh0]
      have hd : dist (y0 + s • v + t • w) y0 < δ := by
        rw [dist_eq_norm]; linarith
      obtain ⟨⟨hFd, hFv, hFw⟩, hPb, hQb⟩ := hball hd
      have e : y0 + s • v + t • w - y0 = s • v + t • w := by abel
      rw [e, Real.norm_eq_abs] at hPb hQb
      rw [e] at hn
      simp only [map_add, map_smul, smul_eq_mul] at hPb hQb
      refine ⟨hFd, ?_, ?_⟩
      · rw [hFv]; exact hPb.trans (by rw [mul_assoc]; gcongr)
      · rw [hFw]; exact hQb.trans (by rw [mul_assoc]; gcongr)
    have hI : (0 : ℝ) ∈ Set.Icc 0 h := ⟨le_rfl, hh0.le⟩
    have hH : h ∈ Set.Icc 0 h := ⟨hh0.le, le_rfl⟩
    -- edge 1: `y₀ → y₀ + h v`
    have e1 := edge_estimate (F := F) (F' := F') (y1 := y0) (u := v) (c0 := 0) (c1 := a0 * P' v)
      (η := η * h * M) hh0.le
      (fun s hs => by simpa using (key s hs 0 hI).1)
      (fun s hs => by
        have := (key s hs 0 hI).2.1
        simp only [zero_smul, add_zero, zero_mul] at this
        convert this using 2; ring)
    -- edge 2: `y₀ + h v → y₀ + h v + h w`
    have e2 := edge_estimate (F := F) (F' := F') (y1 := y0 + h • v) (u := w)
      (c0 := a0 * (h * Q' v)) (c1 := a0 * Q' w) (η := η * h * M) hh0.le
      (fun t ht => (key h hH t ht).1)
      (fun t ht => by
        have := (key h hH t ht).2.2
        convert this using 2; ring)
    -- edge 3: `y₀ + h w → y₀ + h w + h v`
    have e3 := edge_estimate (F := F) (F' := F') (y1 := y0 + h • w) (u := v)
      (c0 := a0 * (h * P' w)) (c1 := a0 * P' v) (η := η * h * M) hh0.le
      (fun s hs => by rw [add_right_comm]; exact (key s hs h hH).1)
      (fun s hs => by
        have := (key s hs h hH).2.1
        rw [add_right_comm]
        convert this using 2; ring)
    -- edge 4: `y₀ → y₀ + h w`
    have e4 := edge_estimate (F := F) (F' := F') (y1 := y0) (u := w) (c0 := 0) (c1 := a0 * Q' w)
      (η := η * h * M) hh0.le
      (fun t ht => by simpa using (key 0 hI t ht).1)
      (fun t ht => by
        have := (key 0 hI t ht).2.2
        simp only [zero_smul, add_zero, zero_mul, zero_add] at this
        convert this using 2; ring)
    rw [add_right_comm] at e3
    have hX : |X| * h ^ 2 ≤ 4 * η * M * h ^ 2 := by
      have hid : -(X * h ^ 2) =
          (F (y0 + h • v) - F y0 - (0 * h + a0 * P' v * h ^ 2 / 2)) +
          (F (y0 + h • v + h • w) - F (y0 + h • v) - (a0 * (h * Q' v) * h + a0 * Q' w * h ^ 2 / 2)) -
          (F (y0 + h • v + h • w) - F (y0 + h • w) - (a0 * (h * P' w) * h + a0 * P' v * h ^ 2 / 2)) -
          (F (y0 + h • w) - F y0 - (0 * h + a0 * Q' w * h ^ 2 / 2)) := by
        simp only [X]; ring
      rw [← abs_of_pos (pow_pos hh0 2), ← abs_mul, ← abs_neg, hid, abs_of_pos (pow_pos hh0 2)]
      rw [abs_le] at e1 e2 e3 e4 ⊢
      constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
    exact le_of_mul_le_mul_right hX (pow_pos hh0 2)
  by_contra hX0
  have hXpos : 0 < |X| := abs_pos.mpr hX0
  have := main (|X| / (8 * M)) (by positivity)
  rw [show 4 * (|X| / (8 * M)) * M = |X| / 2 by field_simp; ring] at this
  linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `y ↦ θ_y(u) = Θ(dφ_y u)` is differentiable at `y₀` when `φ` is `C²` at `y₀`. -/
lemma differentiableAt_theta {φ : E → V × ℝ} {y0 : E} (hφ0 : ContDiffAt ℝ 2 φ y0) (u : E) :
    DifferentiableAt ℝ (fun y => Θc (φ y) (fderiv ℝ φ y u)) y0 := by
  have hd : DifferentiableAt ℝ φ y0 := hφ0.differentiableAt (by norm_num)
  have hdd : DifferentiableAt ℝ (fderiv ℝ φ) y0 :=
    (hφ0.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA : DifferentiableAt ℝ (fun y => fderiv ℝ φ y u) y0 := hdd.clm_apply (differentiableAt_const u)
  have hz : DifferentiableAt ℝ (fun y => I • (φ y).1) y0 := (hd.fst).const_smul I
  have hi : DifferentiableAt ℝ (fun y => inner ℂ (I • (φ y).1) (fderiv ℝ φ y u).1) y0 :=
    hz.inner ℂ hA.fst
  have hr : DifferentiableAt ℝ (fun y => rip (I • (φ y).1) (fderiv ℝ φ y u).1) y0 :=
    reCLM.differentiableAt.comp y0 hi
  exact hA.snd.add hr

/-- The derivative of `y ↦ θ_y(u)` at `y₀` in direction `w` (the formula of `hasDerivAt_theta_line`). -/
lemma fderiv_theta_apply {φ : E → V × ℝ} {y0 : E} (hφ0 : ContDiffAt ℝ 2 φ y0) (u w : E) :
    fderiv ℝ (fun y => Θc (φ y) (fderiv ℝ φ y u)) y0 w =
      (fderiv ℝ (fderiv ℝ φ) y0 w u).2 + (rip (I • (φ y0).1) (fderiv ℝ (fderiv ℝ φ) y0 w u).1 +
        rip (I • (fderiv ℝ φ y0 w).1) (fderiv ℝ φ y0 u).1) := by
  have hl : HasDerivAt (fun s : ℝ => y0 + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y0
  have h1 : HasFDerivAt (fun y => Θc (φ y) (fderiv ℝ φ y u))
      (fderiv ℝ (fun y => Θc (φ y) (fderiv ℝ φ y u)) y0) (y0 + (0 : ℝ) • w) := by
    simpa using (differentiableAt_theta hφ0 u).hasFDerivAt
  have h2 := h1.comp_hasDerivAt (0 : ℝ) hl
  exact h2.unique (hasDerivAt_theta_line hφ0 u w)

/-- At a noncharacteristic point the hypothesis of CKL-RIG Lemma 2.4 gives `df = a θ`. -/
lemma df_eq_a_theta {φ : E → V × ℝ} {f : E → ℝ} {y v0 : E}
    (hhor : (∃ v, Θc (φ y) (fderiv ℝ φ y v) ≠ 0) →
      ∀ v, Θc (φ y) (fderiv ℝ φ y v) = 0 → fderiv ℝ f y v = 0)
    (hs : Θc (φ y) (fderiv ℝ φ y v0) ≠ 0) (u : E) :
    fderiv ℝ f y u =
      fderiv ℝ f y v0 / Θc (φ y) (fderiv ℝ φ y v0) * Θc (φ y) (fderiv ℝ φ y u) := by
  have hker : Θc (φ y) (fderiv ℝ φ y
      (u - (Θc (φ y) (fderiv ℝ φ y u) / Θc (φ y) (fderiv ℝ φ y v0)) • v0)) = 0 := by
    rw [map_sub, map_smul, Θc_sub_smul]; field_simp; ring
  have := hhor ⟨v0, hs⟩ _ hker
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
  rw [this]; field_simp

/-- At a noncharacteristic point, `df = 0` (for `n ≥ 2`), `f` only `C¹`. -/
lemma df_zero_noncharacteristic_C1 [FiniteDimensional ℂ V] (hV : 2 ≤ Module.finrank ℂ V)
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    {φ : E → V × ℝ} {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    {y0 : E} (hy0 : y0 ∈ U) (hφ0 : ContDiffAt ℝ 2 φ y0)
    (hfd : ∀ y ∈ U, DifferentiableAt ℝ f y) (hfc : ContinuousAt (fderiv ℝ f) y0)
    (hinj : Function.Injective (fderiv ℝ φ y0))
    (hhor : ∀ y ∈ U, (∃ v, Θc (φ y) (fderiv ℝ φ y v) ≠ 0) →
      ∀ v, Θc (φ y) (fderiv ℝ φ y v) = 0 → fderiv ℝ f y v = 0)
    (hnc : ∃ v, Θc (φ y0) (fderiv ℝ φ y0 v) ≠ 0) : fderiv ℝ f y0 = 0 := by
  obtain ⟨v0, hv0⟩ := hnc
  set D := fderiv ℝ φ y0
  set θ : E → E → ℝ := fun u y => Θc (φ y) (fderiv ℝ φ y u) with hθ
  set A : E → ℝ := fun y => fderiv ℝ f y v0 / θ v0 y with hA
  set a0 := fderiv ℝ f y0 v0 / Θc (φ y0) (D v0)
  set K := LinearMap.ker (thetaL φ y0)
  have hK : ∀ v ∈ K, Θc (φ y0) (D v) = 0 := fun v hv => hv
  -- `df = A θ` near `y₀`, `A` continuous at `y₀`
  have hθc : ContinuousAt (θ v0) y0 := (differentiableAt_theta hφ0 v0).continuousAt
  have hAc : ContinuousAt A y0 :=
    (hfc.clm_apply continuousAt_const).div hθc hv0
  have hev : ∀ᶠ y in 𝓝 y0, ∀ u, HasFDerivAt f (fderiv ℝ f y) y ∧
      fderiv ℝ f y u = A y * θ u y := by
    filter_upwards [hU.mem_nhds hy0, hθc.eventually_ne hv0] with y hyU hy u
    exact ⟨(hfd y hyU).hasFDerivAt, df_eq_a_theta (hhor y hyU) hy u⟩
  -- the integrated identity gives `a₀ ⟨J dφ_z w, dφ_z v⟩ = 0` on `K`
  have hsymφ := hφ0.isSymmSndFDerivAt (by simp [minSmoothness])
  have key : ∀ v ∈ K, ∀ w ∈ K, a0 * rip (I • (D w).1) (D v).1 = 0 := by
    intro v hv w hw
    have hcore := weak_closed_core (F := f) (F' := fderiv ℝ f) (a := A) (P := θ v) (Q := θ w)
      (v := v) (w := w)
      (by filter_upwards [hev] with y hy; exact ⟨(hy v).1, (hy v).2, (hy w).2⟩)
      hAc (differentiableAt_theta hφ0 v).hasFDerivAt (differentiableAt_theta hφ0 w).hasFDerivAt
      (hK v hv) (hK w hw)
    rw [fderiv_theta_apply hφ0, fderiv_theta_apply hφ0, hsymφ v w] at hcore
    have h3 : rip (I • (D v).1) (D w).1 = -rip (I • (D w).1) (D v).1 := by
      rw [rip_I_left, rip_comm]
    have hA0 : A y0 = a0 := rfl
    rw [hA0] at hcore
    linear_combination (-1 / 2 : ℝ) * hcore + (a0 / 2) * h3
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
  ext u
  rw [df_eq_a_theta (hhor y0 hy0) hv0 u]
  have : fderiv ℝ f y0 v0 / Θc (φ y0) (fderiv ℝ φ y0 v0) = 0 := ha0'
  rw [this]; simp

/-- CKL-RIG Lemma 2.4 (`C¹` version, one chart): `n ≥ 2`, `Σ` given on a connected open `U`
by a `C²` immersion `φ`, `f = ψ ∘ φ` of class `C¹` on `U` with `Xf = 0` for all `X ∈ 𝒟 ∩ TΣ*`
(i.e. `df_y v = 0` whenever `y` is noncharacteristic and `Θ(dφ_y v) = 0`). Then `f` is constant
on `U`. -/
theorem horizontal_constancy_C1 [FiniteDimensional ℂ V] (hV : 2 ≤ Module.finrank ℂ V)
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    {φ : E → V × ℝ} {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hφ : ContDiffOn ℝ 2 φ U) (himm : ∀ y ∈ U, Function.Injective (fderiv ℝ φ y))
    (hf : ContDiffOn ℝ 1 f U)
    (hhor : ∀ y ∈ U, (∃ v, Θc (φ y) (fderiv ℝ φ y v) ≠ 0) →
      ∀ v, Θc (φ y) (fderiv ℝ φ y v) = 0 → fderiv ℝ f y v = 0) :
    ∀ x ∈ U, ∀ y ∈ U, f x = f y := by
  have hfd : ∀ y ∈ U, DifferentiableAt ℝ f y := fun y hy =>
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)
  have hfc : ∀ y ∈ U, ContinuousAt (fderiv ℝ f) y := fun y hy =>
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hy)
  have hd0 : ∀ y ∈ U, fderiv ℝ f y = 0 := by
    intro y hy
    by_contra hne
    have hφy : ContDiffAt ℝ 2 φ y := hφ.contDiffAt (hU.mem_nhds hy)
    have hne' : ∀ᶠ y' in 𝓝 y, fderiv ℝ f y' ≠ 0 := (hfc y hy).eventually_ne hne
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
    exact hy'ne (df_zero_noncharacteristic_C1 hV hE hU hy'U
      (hφ.contDiffAt (hU.mem_nhds hy'U)) hfd (hfc y' hy'U) (himm y' hy'U) hhor hnc)
  intro x hx y hy
  exact hU.is_const_of_fderiv_eq_zero hUc (hf.differentiableOn one_ne_zero) hd0 hx hy

/-! ### Passage to a connected hypersurface (chain of charts) -/

/-- A `C²` chart of a set `S ⊆ ℍⁿ ≅ V × ℝ`, modelled on `E` (`dim E = 2n` in the theorems): a `C²`
immersion `φ` of an open `U ⊆ E` into `S` that is open onto `S` (images of neighbourhoods are
neighbourhoods in `S`). A connected embedded `C²` hypersurface is a preconnected `S` covered by the
images of such charts. -/
structure C2Chart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set (V × ℝ)) where
  /-- domain of the chart -/
  U : Set E
  /-- the parametrization -/
  φ : E → V × ℝ
  isOpen : IsOpen U
  contDiff : ContDiffOn ℝ 2 φ U
  immersion : ∀ y ∈ U, Function.Injective (fderiv ℝ φ y)
  mapsTo : Set.MapsTo φ U S
  nhds_image : ∀ y ∈ U, ∀ W ∈ 𝓝 y, φ '' W ∈ 𝓝[S] (φ y)

/-- CKL-RIG Lemma 2.4 (`C¹` version, connected hypersurface). `n ≥ 2`; `S` is a preconnected
set covered by an atlas `c` of `C²` charts (a connected embedded `C²` hypersurface); `ψ` is `C¹` on
`S` (i.e. `ψ ∘ φ` is `C¹` in every chart of the atlas) and `Xψ = 0` for every `X ∈ 𝒟 ∩ TΣ*` (in every
chart: `d(ψ∘φ)_y v = 0` whenever `φ(y)` is noncharacteristic and `Θ(dφ_y v) = 0`). Then `ψ` is
constant on `S`. -/
theorem horizontal_constancy_hypersurface [FiniteDimensional ℂ V] (hV : 2 ≤ Module.finrank ℂ V)
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    {S : Set (V × ℝ)} (hS : IsPreconnected S) {ι : Type*} (c : ι → C2Chart E S)
    (hcov : ∀ p ∈ S, ∃ i, p ∈ (c i).φ '' (c i).U)
    {ψ : V × ℝ → ℝ} (hψ : ∀ i, ContDiffOn ℝ 1 (ψ ∘ (c i).φ) (c i).U)
    (hhor : ∀ i, ∀ y ∈ (c i).U, (∃ v, Θc ((c i).φ y) (fderiv ℝ (c i).φ y v) ≠ 0) →
      ∀ v, Θc ((c i).φ y) (fderiv ℝ (c i).φ y v) = 0 → fderiv ℝ (ψ ∘ (c i).φ) y v = 0) :
    ∀ p ∈ S, ∀ q ∈ S, ψ p = ψ q := by
  -- `ψ` is locally constant on `S`: constant on the image of a ball in a chart
  have hloc : ∀ p ∈ S, ∀ᶠ q in 𝓝[S] p, ψ q = ψ p := by
    intro p hp
    obtain ⟨i, y0, hy0, rfl⟩ := hcov p hp
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (c i).isOpen y0 hy0
    have hB : IsOpen (Metric.ball y0 r) := Metric.isOpen_ball
    have hconst := horizontal_constancy_C1 hV hE hB (convex_ball y0 r).isPreconnected
      ((c i).contDiff.mono hball) (fun y hy => (c i).immersion y (hball hy))
      ((hψ i).mono hball) (fun y hy => hhor i y (hball hy))
    filter_upwards [(c i).nhds_image y0 hy0 _ (Metric.ball_mem_nhds y0 hr)] with q hq
    obtain ⟨y, hy, rfl⟩ := hq
    exact hconst y hy y0 (Metric.mem_ball_self hr)
  -- locally constant on a preconnected set ⇒ constant
  haveI : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hlc : IsLocallyConstant (fun q : S => ψ q) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro q
    exact (eventually_nhds_subtype_iff S q (fun x => ψ x = ψ q)).mpr (hloc q q.2)
  intro p hp q hq
  exact hlc.apply_eq_of_preconnectedSpace ⟨p, hp⟩ ⟨q, hq⟩

/-! ### Non-vacuity of the hypotheses: the flat hypersurface `{t = 0}` -/

/-- The chart `z ↦ (z, 0)` of the hyperplane `{t = 0}` (modelled on `E = V`). -/
def flatChart : C2Chart V ((Set.univ : Set V) ×ˢ ({0} : Set ℝ)) where
  U := Set.univ
  φ := ContinuousLinearMap.inl ℝ V ℝ
  isOpen := isOpen_univ
  contDiff := (ContinuousLinearMap.inl ℝ V ℝ).contDiff.contDiffOn
  immersion y _ := by
    rw [ContinuousLinearMap.fderiv]
    intro a b h; exact (Prod.mk.inj h).1
  mapsTo y _ := by simp
  nhds_image y _ W hW := by
    rw [mem_nhdsWithin]
    refine ⟨interior W ×ˢ Set.univ, isOpen_interior.prod isOpen_univ,
      ⟨mem_interior_iff_mem_nhds.mpr hW, Set.mem_univ _⟩, ?_⟩
    rintro ⟨z, t⟩ ⟨⟨hz, -⟩, -, ht⟩
    simp only [Set.mem_singleton_iff] at ht
    subst ht
    exact ⟨z, interior_subset hz, rfl⟩

/-- The hypotheses of `horizontal_constancy_hypersurface` are satisfiable (`n = 2`, flat surface). -/
example : ∀ p ∈ (Set.univ : Set (EuclideanSpace ℂ (Fin 2))) ×ˢ ({0} : Set ℝ),
    ∀ q ∈ (Set.univ : Set (EuclideanSpace ℂ (Fin 2))) ×ˢ ({0} : Set ℝ),
    (fun _ : EuclideanSpace ℂ (Fin 2) × ℝ => (0 : ℝ)) p = (fun _ => (0 : ℝ)) q :=
  horizontal_constancy_hypersurface (by simp) (by rw [finrank_real_of_complex])
    (isPreconnected_univ.prod isPreconnected_singleton) (fun _ : Unit => flatChart)
    (fun p hp => ⟨(), p.1, Set.mem_univ _, by
      obtain ⟨-, hp2⟩ := hp; simp only [Set.mem_singleton_iff] at hp2
      simp [flatChart, ← hp2]⟩)
    (fun _ => contDiffOn_const) (fun _ y _ _ v _ => by simp [Function.comp_def])

end PansuC2
