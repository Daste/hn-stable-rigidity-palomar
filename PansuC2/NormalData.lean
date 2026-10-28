/-
Normal data of a hypersurface at a noncharacteristic point, pointwise (the normal data (tilt, horizontal normal):
N = cos u ν_H + sin u T, Z = Jν_H, α = tan u, φ_W = ⟨W,N⟩/cos u).

The `g₁`-unit normal `N` is a pair `(N_H, N_T)` in frame coordinates with `|N_H|² + N_T² = 1` and
`N_H ≠ 0` (noncharacteristic). Tangent vectors of `Σ` at the point are the frame-coordinate vectors
`g₁`-orthogonal to `N` (`fpair N · = 0`). We define `ν_H = N_H/|N_H|` and the tilt `u = arcsin N_T`
(`tiltOf`), and check the defining property of the tilt and the formulas of the normal data (tilt, horizontal normal).
-/
module

public import PansuC2.ModelArea

@[expose] public section

open Complex

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `g₁` inner product of two vectors given in frame coordinates. -/
def fpair (a b : V × ℝ) : ℝ := rip a.1 b.1 + a.2 * b.2

lemma g1pair_eq_fpair (p : Heis V) (N v : V × ℝ) : Heis.g1pair p N v = fpair N (Heis.frame p v) := rfl

/-- The horizontal normal `ν_H = N_H/|N_H|`. -/
def nuOf (N : V × ℝ) : V := ((‖N.1‖⁻¹ : ℝ) : ℂ) • N.1

variable {N : V × ℝ}

lemma norm_nuOf (h0 : N.1 ≠ 0) : ‖nuOf N‖ = 1 := by
  have : ‖N.1‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  rw [nuOf, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ this]

lemma sin_tiltOf (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) : Real.sin (tiltOf N) = N.2 :=
  Real.sin_arcsin (by nlinarith [norm_nonneg N.1]) (by nlinarith [norm_nonneg N.1])

/-- N = cos u ν_H + sin u T: `N = cos u ν_H + sin u T`, i.e. `cos u = |N_H|`, `sin u = N_T`. -/
theorem normal_angle (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) (h0 : N.1 ≠ 0) :
    Real.cos (tiltOf N) = ‖N.1‖ ∧ Real.sin (tiltOf N) = N.2 ∧
    N = (((Real.cos (tiltOf N) : ℝ) : ℂ) • nuOf N, Real.sin (tiltOf N)) ∧
    |tiltOf N| < Real.pi / 2 := by
  have hn : ‖N.1‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  refine ⟨cos_tiltOf hN, sin_tiltOf hN, ?_, abs_tiltOf hN h0⟩
  rw [cos_tiltOf hN, sin_tiltOf hN, nuOf, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn]
  simp

/-- The tilt is characterized by `T − tan u ν_H ∈ T_xΣ` (the normal data (tilt, horizontal normal)): `u = arcsin N_T` has this
property, and it is the only `v ∈ (−π/2, π/2)` with it. -/
theorem tilt_characterization (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) (h0 : N.1 ≠ 0) :
    fpair N (-(((Real.tan (tiltOf N) : ℝ) : ℂ) • nuOf N), 1) = 0 ∧
    ∀ v, |v| < Real.pi / 2 → fpair N (-(((Real.tan v : ℝ) : ℂ) • nuOf N), 1) = 0 → v = tiltOf N := by
  have hn : 0 < ‖N.1‖ := norm_pos_iff.mpr h0
  have key : ∀ v, fpair N (-(((Real.tan v : ℝ) : ℂ) • nuOf N), 1) = N.2 - Real.tan v * ‖N.1‖ := by
    intro v
    simp only [fpair, nuOf, rip_neg_right, smul_smul, ← Complex.ofReal_mul, rip_real_smul_right,
      rip_self]
    field_simp
    ring
  have hc := cos_tiltOf hN
  have hs := sin_tiltOf hN
  refine ⟨?_, fun v hv h => ?_⟩
  · rw [key, Real.tan_eq_sin_div_cos, hc, hs]; field_simp; ring
  · rw [key] at h
    have ht : Real.tan v = Real.tan (tiltOf N) := by
      rw [Real.tan_eq_sin_div_cos (tiltOf N), hc, hs]; field_simp; linarith
    have hv' := abs_lt.mp hv
    have hu' := abs_lt.mp (abs_tiltOf hN h0)
    exact Real.strictMonoOn_tan.injOn ⟨hv'.1, hv'.2⟩ ⟨hu'.1, hu'.2⟩ ht

/-- Z = Jν_H, α = tan u: `α = tan u = N_T/|N_H|`. -/
lemma alpha_eq (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) :
    Real.tan (tiltOf N) = N.2 / ‖N.1‖ := by
  rw [Real.tan_eq_sin_div_cos, cos_tiltOf hN, sin_tiltOf hN]

/-- Z = Jν_H, α = tan u: `T̂ = −sin u ν_H + cos u T` (frame coordinates). -/
def That (N : V × ℝ) : V × ℝ :=
  (-(((Real.sin (tiltOf N) : ℝ) : ℂ) • nuOf N), Real.cos (tiltOf N))

/-- Z = Jν_H, α = tan u and the text after it: `T̂` is a unit vector, tangent (`⊥ N`), orthogonal to
`𝒟 ∩ TΣ = {(X,0) : X ⊥ ν_H}`, equal to `cos u (T − αν_H)`, and `T^⊤ = T − N_T N = cos u T̂`. -/
theorem That_props (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) (h0 : N.1 ≠ 0) :
    fpair (That N) (That N) = 1 ∧ fpair N (That N) = 0 ∧
    (∀ X : V, rip X (nuOf N) = 0 → fpair (That N) (X, 0) = 0) ∧
    That N = ((((Real.cos (tiltOf N) * Real.tan (tiltOf N) : ℝ) : ℂ)) • (-nuOf N),
      Real.cos (tiltOf N) * 1) ∧
    ((0 : V) - ((N.2 : ℝ) : ℂ) • N.1, 1 - N.2 * N.2) =
      ((((Real.cos (tiltOf N) : ℝ) : ℂ)) • (That N).1, Real.cos (tiltOf N) * (That N).2) := by
  have hn := norm_nuOf h0
  have hcpos : 0 < Real.cos (tiltOf N) := cos_pos_of_abs_lt (abs_tiltOf hN h0)
  have hNe := (normal_angle hN h0).2.2.1
  have hcs := Real.sin_sq_add_cos_sq (tiltOf N)
  set ν := nuOf N
  set c := Real.cos (tiltOf N)
  set sn := Real.sin (tiltOf N)
  have hN1 : N.1 = (c : ℂ) • ν := congrArg Prod.fst hNe
  have hN2 : N.2 = sn := congrArg Prod.snd hNe
  have hν1 : rip ν ν = 1 := by rw [rip_self, hn]; norm_num
  have ht : Real.tan (tiltOf N) = sn / c := Real.tan_eq_sin_div_cos _
  have hT : That N = (-((sn : ℂ) • ν), c) := rfl
  rw [hT]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [fpair, rip_neg_left, rip_neg_right, neg_neg, rip_real_smul_left,
      rip_real_smul_right, hν1]
    nlinarith
  · simp only [fpair, hN1, hN2, rip_neg_right, rip_real_smul_left, rip_real_smul_right, hν1]
    ring
  · intro X hX
    simp only [fpair, rip_neg_left, rip_real_smul_left, hX, rip_comm ν X]
    ring
  · simp only [smul_neg, ht]
    congr 2
    · congr 2; field_simp
    · ring
  · simp only [hN1, hN2, smul_neg, smul_smul, ← Complex.ofReal_mul, zero_sub, Prod.mk.injEq]
    constructor
    · congr 2; ring
    · nlinarith

/-- φ_W = ⟨W,N⟩/cos u: for a vector `W` with frame coordinates `(W_H, Θ(W))`, the normalized speed
`⟨W,N⟩/cos u` equals `⟨W_H, ν_H⟩ + α Θ(W)`, which involves only `ν_H` and `α` (intrinsic). -/
theorem speed_formula (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) (h0 : N.1 ≠ 0) (W : V × ℝ) :
    fpair N W / Real.cos (tiltOf N) = rip W.1 (nuOf N) + Real.tan (tiltOf N) * W.2 := by
  have hcpos : 0 < Real.cos (tiltOf N) := cos_pos_of_abs_lt (abs_tiltOf hN h0)
  have hNe := (normal_angle hN h0).2.2.1
  set ν := nuOf N
  set c := Real.cos (tiltOf N)
  set sn := Real.sin (tiltOf N)
  have hN1 : N.1 = (c : ℂ) • ν := congrArg Prod.fst hNe
  have hN2 : N.2 = sn := congrArg Prod.snd hNe
  have ht : Real.tan (tiltOf N) = sn / c := Real.tan_eq_sin_div_cos _
  simp only [fpair, hN1, hN2, rip_real_smul_left, ht, rip_comm ν W.1]
  field_simp

/-- On the model, the general tilt is the meridian parameter: for `N = N(ι(u,ζ))`,
`tiltOf N = u`, `ν_H = e^{−2iu}ζ` (consistency of `Nm` with N = cos u ν_H + sin u T). -/
lemma tiltOf_Nm {u : ℝ} (hu : |u| < Real.pi / 2) {ζ : V} (hζ : ‖ζ‖ = 1) :
    tiltOf (Nm u ζ) = u ∧ nuOf (Nm u ζ) = nuH u ζ := by
  have hu' := abs_lt.mp hu
  constructor
  · simp only [tiltOf, Nm]; exact Real.arcsin_sin hu'.1.le hu'.2.le
  · rw [nuOf, norm_Nm_H hu hζ]
    simp only [Nm, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (cos_pos_of_abs_lt hu).ne']
    simp

/-! ### The poles -/

open Filter Topology in
/-- Near the poles `𝒮` is the graph `t = ±g(|z|)`; `|g(r) − π/4| ≤ 2r³` for `0 ≤ r ≤ 1/2`
(the perimeter and volume of the Pansu ball: `g = π/4 − r³/3 + O(r⁵)`). -/
lemma gprof_sub_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) : |gprof r - Real.pi / 4| ≤ 2 * r ^ 3 := by
  rcases h0.lt_or_eq with hr | hr
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope gprof (fun x => -(x ^ 2) / Real.sqrt (1 - x ^ 2))
      hr continuous_gprof.continuousOn
      (fun x hx => hasDerivAt_gprof (by linarith [hx.1]) (by linarith [hx.2]))
    rw [gprof_zero, sub_zero] at hcd
    have hpos : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    have hsq : 1 / 2 ≤ Real.sqrt (1 - c ^ 2) := by
      rw [show (1 : ℝ) / 2 = Real.sqrt (1 / 4) by
        rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith [hc.1, hc.2])
    have hgd : |-(c ^ 2) / Real.sqrt (1 - c ^ 2)| ≤ 2 * r ^ 2 := by
      rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg c), abs_of_pos (by linarith)]
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hc.1, hc.2, sq_nonneg c]
    have : gprof r - Real.pi / 4 = -(c ^ 2) / Real.sqrt (1 - c ^ 2) * r := by
      rw [hcd]; field_simp
    rw [this, abs_mul, abs_of_pos hr]
    nlinarith
  · subst hr; simp [gprof_zero]

open Filter Topology in
/-- The graph function `z ↦ g(|z|)` has derivative `0` at `z = 0`. -/
lemma hasFDerivAt_gprof_norm_zero :
    HasFDerivAt (fun z : V => gprof ‖z‖) (0 : V →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, norm_zero, gprof_zero, zero_apply, sub_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : V) (show 0 < min (1 / 2) (ε / 2) by positivity)] with z hz
  rw [mem_ball_zero_iff, lt_min_iff] at hz
  rw [Real.norm_eq_abs]
  have h := gprof_sub_le (norm_nonneg z) hz.1.le
  have : 2 * ‖z‖ ^ 3 ≤ ε * ‖z‖ := by
    have hz0 := norm_nonneg z
    nlinarith [mul_nonneg hz0 hz0, hz.1, hz.2]
  linarith

/-- CKL-RIG Proposition 2.1, the inverse Gauss map of the Pansu sphere at the poles: near `(0, ±π/4)`, `𝒮` is the graph of
`z ↦ ±g(|z|)`, whose differential at `z = 0` is `ż ↦ (ż, 0)`. Every tangent vector there is
horizontal (`Θ = 0`), i.e. `T𝒮 = 𝒟` (the poles are characteristic), and it is `g₁`-orthogonal to
`±T` (the normals at the poles are `±T`). -/
theorem poles_characteristic (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (∀ z : V, ‖z‖ ≤ 1 → (z, σ * gprof ‖z‖) ∈ (surfP : Set (V × ℝ))) ∧
    (fun z : V => (z, σ * gprof ‖z‖)) 0 = ((0 : V), σ * (Real.pi / 4)) ∧
    HasFDerivAt (fun z : V => (z, σ * gprof ‖z‖)) (ContinuousLinearMap.inl ℝ V ℝ) 0 ∧
    ∀ ż : V, Heis.Θ (⟨0, σ * (Real.pi / 4)⟩ : Heis V) (ContinuousLinearMap.inl ℝ V ℝ ż) = 0 ∧
      Heis.g1pair (⟨0, σ * (Real.pi / 4)⟩ : Heis V) ((0 : V), σ) (ContinuousLinearMap.inl ℝ V ℝ ż) = 0 := by
  have habs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  refine ⟨fun z hz => ⟨hz, ?_⟩, by simp [gprof_zero], ?_, fun ż => ⟨?_, ?_⟩⟩
  · simp only; rw [abs_mul, habs, one_mul, abs_of_nonneg]
    rcases hz.lt_or_eq with h | h
    · exact (gprof_pos (norm_nonneg z) h).le
    · rw [h, gprof_one]
  · have h := (hasFDerivAt_id (𝕜 := ℝ) (0 : V)).prodMk (hasFDerivAt_gprof_norm_zero.const_mul σ)
    have e : ContinuousLinearMap.inl ℝ V ℝ = (ContinuousLinearMap.id ℝ V).prod (σ • 0) := by
      ext v <;> simp
    rw [e]; exact h
  · simp [Heis.Θ]
  · simp [Heis.g1pair, Heis.Θ]

/-- the properties of the reconstructed centre at the poles: on `𝒮_a`, the centre of the poles `a·(0,±π/4)` (normals `±T`) is `a`. -/
theorem centre_poles (a : Heis V) :
    Cen (a * ⟨0, Real.pi / 4⟩) ((0 : V), (1 : ℝ)) = a ∧
    Cen (a * ⟨0, -(Real.pi / 4)⟩) ((0 : V), (-1 : ℝ)) = a := by
  obtain ⟨h1, h2⟩ := IG_poles (V := V)
  constructor
  · rw [Cen, h1]; group
  · rw [Cen, h2]; group

/-! ### Tying the pointwise data of / to the normal -/

/-- `DefectData` at a noncharacteristic point with unit normal `N`: `ν = ν_H(N)`, `u = u(N)`. -/
def DefectData.ofNormal (N : V × ℝ) (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) (h0 : N.1 ≠ 0) (ES : V → V)
    (Eu : V) (hEu : rip Eu (nuOf N) = 0)
    (hES : ∀ X, rip X (nuOf N) = 0 → rip (ES X) (nuOf N) = 0)
    (symm : ∀ X Y, rip X (nuOf N) = 0 → rip Y (nuOf N) = 0 → rip (ES X) Y = rip X (ES Y)) :
    DefectData (nuOf N) :=
  ⟨tiltOf N, abs_tiltOf hN h0, ES, Eu, hEu, hES, symm⟩

/-- `LocalData` at a noncharacteristic point with unit normal `N`: `ν = ν_H(N)`, `u = u(N)`. -/
def LocalData.ofNormal (N : V × ℝ) (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) (h0 : N.1 ≠ 0) (S : V →ₗ[ℝ] V)
    (hS : ∀ X, rip X (nuOf N) = 0 → rip (S X) (nuOf N) = 0)
    (symm : ∀ X Y, rip X (nuOf N) = 0 → rip Y (nuOf N) = 0 → rip (S X) Y = rip X (S Y))
    (gu : V) (hgu : rip gu (nuOf N) = 0) : LocalData (nuOf N) :=
  ⟨tiltOf N, abs_tiltOf hN h0, S, hS, symm, gu, hgu⟩

/-- the properties of the reconstructed centre, the coordinate formula for the reconstructed centre with the normal data of N = cos u ν_H + sin u T:
`z₀ = z − cos u e^{uJ} ν_H`, `u = tiltOf N`, `ν_H = nuOf N`. -/
theorem centre_formula_normal (x : Heis V) (hN : ‖N.1‖ ^ 2 + N.2 ^ 2 = 1) (h0 : N.1 ≠ 0) :
    (Cen x N).z = x.z - ((Real.cos (tiltOf N) : ℂ) * eJ (tiltOf N)) • nuOf N := by
  rw [centre_formula_tilt x hN h0, nuOf]
  congr 3
  push_cast; rw [one_div]

end PansuC2
