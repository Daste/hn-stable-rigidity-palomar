/-
The reconstructed centre (the reconstructed centre 𝒞(x) = x · 𝒢⁻¹(N(x))⁻¹, the properties of the reconstructed centre) and the
normalized speed of the test field (CKL-RIG Lemma 3.4).

The normal `N(x)` of the hypersurface at `x` enters as a unit vector `N = (N_H, N_T)` in frame
coordinates; nothing else about the hypersurface is used.
-/
module

public import PansuC2.Dilation

@[expose] public section

open Complex

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- the reconstructed centre 𝒞(x) = x · 𝒢⁻¹(N(x))⁻¹: `𝒞(x) = x · 𝒢⁻¹(N(x))⁻¹`. -/
def Cen (x : Heis V) (N : V × ℝ) : Heis V := x * (IG N)⁻¹

/-- the properties of the reconstructed centre, the coordinate formula for the reconstructed centre. -/
theorem centre_formula (x : Heis V) (N : V × ℝ) :
    (Cen x N).z = x.z - ((‖N.1‖ : ℝ) : ℂ) • N.1 - ((N.2 : ℝ) : ℂ) • (I • N.1) ∧
    (Cen x N).t = x.t + rip (I • (Cen x N).z) x.z - (Real.arcsin N.2 + N.2 * ‖N.1‖) / 2 := by
  constructor
  · simp [Cen, IG]; abel
  · -- `−Im Σ z_j \bar w_j = ⟨Jz, w⟩ = ⟨Jz, z − z₀⟩ = ⟨Jz₀, z⟩`
    have hz : (Cen x N).z = x.z - (IG N).z := by simp [Cen, sub_eq_add_neg]
    have key : ω x.z (-(IG N).z) = rip (I • (Cen x N).z) x.z := by
      rw [ω_neg_right, ω_eq_neg_rip_I, neg_neg, hz, show (IG N).z = x.z - (x.z - (IG N).z) by abel,
        rip_sub_right, rip_I_self, ← hz, zero_sub, rip_I_left, rip_comm, neg_neg]
      simp
    have ht : (Cen x N).t = x.t - (IG N).t + ω x.z (-(IG N).z) := by
      simp only [Cen, mul_t, inv_t, inv_z]; ring
    rw [ht, key]; simp only [IG]; ring

/-- the properties of the reconstructed centre, tilt form: `z₀ = z − cos u e^{uJ} ν_H`. -/
theorem centre_formula_tilt (x : Heis V) {N : V × ℝ} (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) (h0 : N.1 ≠ 0) :
    (Cen x N).z = x.z - ((Real.cos (tiltOf N) : ℂ) * eJ (tiltOf N)) • ((1 / (‖N.1‖ : ℂ)) • N.1) := by
  have : (Cen x N).z = x.z - (IG N).z := by simp [Cen, sub_eq_add_neg]
  rw [this, IG_tilt hN h0]

/-- the properties of the reconstructed centre, incidence: `x = 𝒞(x) · 𝒢⁻¹(N(x))`. -/
theorem incidence (x : Heis V) (N : V × ℝ) : Cen x N * IG N = x := by
  simp [Cen]

/-- the properties of the reconstructed centre, incidence with normals: if `N = N(ι(u,ζ))` (every unit `N` with `N_H ≠ 0`
is of this form, `inverse_gauss`), then `x = 𝒞 · ι(u,ζ) ∈ 𝒮_𝒞`, and left translation by `𝒞`
carries every tangent vector `v` of `𝒮` at `ι(u,ζ)` to a vector at `x` with the same frame
coordinates; in particular `N` is `g₁`-orthogonal at `x` to the translated tangent vectors
`∂_uι` and `dι(w)` (`w ⊥ ζ`), i.e. `N` is the normal of `𝒮_𝒞` at `x`. -/
theorem incidence_normal (x : Heis V) {u : ℝ} (hu : |u| < Real.pi / 2) {ζ : V} (hζ : ‖ζ‖ = 1) :
    let C := Cen x (Nm u ζ)
    x = C * ι u ζ ∧
    (∀ v, frame x (dL C v) = frame (ι u ζ) v) ∧
    g1pair x (Nm u ζ) (dL C (dιu u ζ)) = 0 ∧
    (∀ w, rip ζ w = 0 → g1pair x (Nm u ζ) (dL C (dιw u w)) = 0) := by
  intro C
  have hx : x = C * ι u ζ := by rw [← IG_Nm hu hζ]; exact (incidence x _).symm
  refine ⟨hx, ?_, ?_, ?_⟩
  · intro v; conv_lhs => rw [hx]
    exact frame_dL C _ v
  · conv_lhs => rw [hx]
    rw [g1pair_dL]; exact Nm_perp_dιu hζ u
  · intro w hw; conv_lhs => rw [hx]
    rw [g1pair_dL]; exact Nm_perp_dιw u hw

/-- `|arcsin s + s√(1−s²)| ≤ π/2` on `[-1,1]`. -/
lemma abs_arcsin_add_le {s : ℝ} (h1 : -1 ≤ s) (h2 : s ≤ 1) :
    |Real.arcsin s + s * Real.sqrt (1 - s ^ 2)| ≤ Real.pi / 2 := by
  -- with `s = cos θ`, `θ = arccos s ∈ [0,π]`: `s√(1−s²) = sin θ cos θ = sin(2θ)/2`
  have key : ∀ s : ℝ, -1 ≤ s → s ≤ 1 → Real.arcsin s + s * Real.sqrt (1 - s ^ 2) ≤ Real.pi / 2 := by
    intro s h1 h2
    set θ := Real.arccos s
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg s
    have hs : Real.cos θ = s := Real.cos_arccos h1 h2
    have hr : Real.sin θ = Real.sqrt (1 - s ^ 2) := Real.sin_arccos s
    rw [Real.arcsin_eq_pi_div_two_sub_arccos]
    have := Real.sin_le (by linarith : 0 ≤ 2 * θ)
    rw [Real.sin_two_mul, hs, hr] at this
    linarith
  rw [abs_le]
  refine ⟨?_, key s h1 h2⟩
  have := key (-s) (by linarith) (by linarith)
  rw [Real.arcsin_neg, neg_sq] at this
  linarith

/-- the properties of the reconstructed centre: `|z₀ − z| ≤ 1` and `|t₀ − t| ≤ |z₀||z| + π/4`. -/
theorem centre_bounds (x : Heis V) {N : V × ℝ} (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) :
    ‖(Cen x N).z - x.z‖ ≤ 1 ∧ |(Cen x N).t - x.t| ≤ ‖(Cen x N).z‖ * ‖x.z‖ + Real.pi / 4 := by
  obtain ⟨hz, ht⟩ := centre_formula x N
  constructor
  · rw [hz, smul_smul, show x.z - ((‖N.1‖ : ℝ) : ℂ) • N.1 - (((N.2 : ℝ) : ℂ) * I) • N.1 - x.z =
      -((((‖N.1‖ : ℝ) : ℂ) + ((N.2 : ℝ) : ℂ) * I) • N.1) by rw [add_smul]; abel]
    rw [norm_neg, norm_smul]
    have hc : ‖(((‖N.1‖ : ℝ) : ℂ) + ((N.2 : ℝ) : ℂ) * I)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [← sq, hN]
    rw [hc, one_mul]
    nlinarith [norm_nonneg N.1, sq_nonneg N.2]
  · rw [ht]
    have h1 : |rip (I • (Cen x N).z) x.z| ≤ ‖(Cen x N).z‖ * ‖x.z‖ := by
      have := abs_rip_le (I • (Cen x N).z) x.z
      rwa [norm_smul, norm_I, one_mul] at this
    have hs1 : -1 ≤ N.2 := by nlinarith [sq_nonneg (‖N.1‖), sq_nonneg (N.2 + 1)]
    have hs2 : N.2 ≤ 1 := by nlinarith [sq_nonneg (‖N.1‖), sq_nonneg (N.2 - 1)]
    have hn : ‖N.1‖ = Real.sqrt (1 - N.2 ^ 2) := by
      rw [show 1 - N.2 ^ 2 = ‖N.1‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
    have h2 := abs_arcsin_add_le hs1 hs2
    rw [← hn] at h2
    have e : x.t + rip (I • (Cen x N).z) x.z - (Real.arcsin N.2 + N.2 * ‖N.1‖) / 2 - x.t =
        rip (I • (Cen x N).z) x.z - (Real.arcsin N.2 + N.2 * ‖N.1‖) / 2 := by ring
    rw [e]
    calc |rip (I • (Cen x N).z) x.z - (Real.arcsin N.2 + N.2 * ‖N.1‖) / 2|
        ≤ |rip (I • (Cen x N).z) x.z| + |(Real.arcsin N.2 + N.2 * ‖N.1‖) / 2| := abs_sub _ _
      _ ≤ ‖(Cen x N).z‖ * ‖x.z‖ + Real.pi / 4 := by
        rw [abs_div, abs_two]; linarith

/-- the properties of the reconstructed centre: on `𝒮_a` with its outward normal, `𝒞 ≡ a`. -/
theorem centre_model (a : Heis V) {u : ℝ} (hu : |u| < Real.pi / 2) {ζ : V} (hζ : ‖ζ‖ = 1) :
    Cen (a * ι u ζ) (Nm u ζ) = a := by
  rw [Cen, IG_Nm hu hζ]; group

/-- the properties of the reconstructed centre: `𝒞_{bΣ}(bx) = b · 𝒞_Σ(x)` (left translation does not change the frame
coordinates of `N`). -/
theorem centre_equivariant (b x : Heis V) (N : V × ℝ) : Cen (b * x) N = b * Cen x N := by
  simp [Cen, mul_assoc]

/-! ### CKL-RIG Lemma 3.4: normalized speed of the dilation about the centre -/

/-- The frame coordinates of `Dil_{𝒞(x)}` at `x` are those of `Dil` at `𝒢⁻¹(N)`. -/
lemma frame_DilAt_Cen (x : Heis V) (N : V × ℝ) :
    frame x (DilAt (Cen x N) x) = ((IG N).z, 2 * (IG N).t) := by
  rw [frame_DilAt]
  have : (Cen x N)⁻¹ * x = IG N := by simp [Cen]
  rw [this]

/-- CKL-RIG Lemma 3.4: at every noncharacteristic point (`N_H ≠ 0`), the normalized speed
`⟨Dil_{𝒞(x)}, N⟩/cos u` of the dilation about the reconstructed centre is `F(α)`,
`α = N_T/|N_H|`. -/
theorem test_field_speed (x : Heis V) {N : V × ℝ} (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) (h0 : N.1 ≠ 0) :
    g1pair x N (DilAt (Cen x N) x) / ‖N.1‖ = Fp (N.2 / ‖N.1‖) := by
  have hf := congrArg Prod.snd (frame_DilAt_Cen x N)
  simp only [frame] at hf
  have e : g1pair x N (DilAt (Cen x N) x) = rip N.1 (IG N).z + N.2 * (2 * (IG N).t) := by
    have h1 := congrArg Prod.fst (frame_DilAt_Cen x N)
    simp only [frame] at h1
    unfold g1pair; rw [hf, h1]
  -- write `N` as the normal of the model at `ι(u,ζ)`
  set u := tiltOf N
  set ζ := zetaOf N
  have hu := abs_tiltOf hN h0
  have hζ := norm_zetaOf h0
  have hNm := Nm_tiltOf hN h0
  rw [e]
  have := normalized_speed_model hu hζ
  rw [hNm] at this
  rw [← this]
  have e2 : g1pair (ι u ζ) N (Dil (ι u ζ)) = rip N.1 (ι u ζ).z + N.2 * (2 * (ι u ζ).t) := by
    have h3 := congrArg Prod.snd (frame_Dil (ι u ζ))
    simp only [frame] at h3
    unfold g1pair; rw [h3]; rfl
  rw [e2, ← IG_Nm hu hζ, hNm]

end PansuC2
