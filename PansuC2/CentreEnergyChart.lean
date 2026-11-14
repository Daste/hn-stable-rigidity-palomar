/-
CKL-RIG (2.8), CKL-RIG (2.9) and the density identity of CKL-RIG Theorem 4.1 Step 2 along a chart
.

At a noncharacteristic chart point, with `ν = ν_H`, `Z = Jν`, `u` the tilt, `c = cos u`:

* `zDer_lift_eq` (CKL-RIG (2.8), chart form): `X z₀ = dz0(u, ν, E_𝔖X, ⟨E_u, X⟩)`, with
  `𝔖X := Dν[lift X] + αJ'X` (the horizontal shape operator of a level set: `⟨𝔖X, Y⟩ = ⟨𝔖X, Y⟩_{shapeForm}` on `𝒟 ∩ TΣ`, `rip_shapeVec`);
* `norm_dz0_sq`: `|dz0|² = c²|E_𝔖X|² + ⟨E_u,X⟩² + 2c²⟨E_u,X⟩⟨E_𝔖X, Z⟩` (the summand of CKL-RIG (2.9));
* `centreEnergyC_eq`: `𝔢 = c²(|𝔖|² − 2H₀ + 2n + 2) + 2(|∇u|² + 2Zu + 1) + 2c²(⟨𝔖Z, ∇u⟩ − 2Zu − 2)`,
  i.e. CKL-RIG (2.9) summed over the frame, with `|E_𝔖|² = |𝔖|² − 2H₀ − 2⟨𝔖Z,Z⟩ + 2n + 2`,
  `|E_u|² = |∇u|² + 2Zu + 1` and `⟨E_u, E_𝔖Z⟩ = ⟨∇u, 𝔖Z⟩ − 2Zu + ⟨𝔖Z,Z⟩ − 2`.

Checked numerically first (random cubic charts in `ℍ²`, `ℍ³`; script not included).
-/
module

public import PansuC2.CentreDifferential
public import PansuC2.ChartPartition
public import PansuC2.CodazziShape
public import PansuC2.ModelSanity
public import PansuC2.PairingNormal
public import PansuC2.ChartCalculus

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

omit [FiniteDimensional ℂ V] in
/-- The summand of CKL-RIG (2.9): `|dz0(u, ν, E, e)|² = c²|E|² + e² + 2c² e⟨E, Z⟩` for `E ⊥ ν`. -/
lemma norm_dz0_sq {u : ℝ} {ν ES : V} (e : ℝ) (hν : ‖ν‖ = 1) (hES : rip ES ν = 0) :
    ‖dz0 u ν ES e‖ ^ 2 = Real.cos u ^ 2 * ‖ES‖ ^ 2 + e ^ 2 +
      2 * Real.cos u ^ 2 * (e * rip ES (I • ν)) := by
  set c := Real.cos u
  set Z := I • ν
  simp only [dz0]
  rw [show -(((c : ℂ) * eJ u) • ES) - ((e : ℝ) : ℂ) • (eJ (2 * u) • Z) =
    -((((c : ℂ) * eJ u) • ES) + ((e : ℝ) : ℂ) • (eJ (2 * u) • Z)) by abel, norm_neg, norm_sq_add]
  have n1 : ‖((c : ℂ) * eJ u) • ES‖ = |c| * ‖ES‖ := by
    rw [mul_comm, ← smul_smul, norm_eJ_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have n2 : ‖((e : ℝ) : ℂ) • (eJ (2 * u) • Z)‖ ^ 2 = e ^ 2 := by
    have hZ1 : ‖Z‖ = 1 := by simp only [Z]; rw [norm_smul, norm_I, one_mul, hν]
    rw [norm_smul, norm_eJ_smul, hZ1, Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs]
  have cr : rip (((c : ℂ) * eJ u) • ES) (((e : ℝ) : ℂ) • (eJ (2 * u) • Z)) =
      c ^ 2 * (e * rip ES Z) := by
    rw [rip_real_smul_right, mul_comm (c : ℂ), ← smul_smul, rip_eJ_smul_smul, rip_real_smul_left]
    rw [show 2 * u - u = u by ring]
    have : rip ES (eJ u • Z) = c * rip ES Z := by
      simp only [Z, rip, inner_smul_right]
      have hw : (inner ℂ ES ν).re = 0 := hES
      simp [Complex.mul_re, Complex.mul_im, hw, c]
    rw [this]
    ring
  rw [n1, n2, cr, mul_pow, sq_abs]
  ring

section Chart

variable [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- `𝔖X := Dν[lift X] + αJ'X` (the horizontal shape operator of a level set), as a vector of `V`. -/
def shapeVec (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (y : E) (X : V) : V :=
  fderiv ℝ (nuC ch N) y (lift ch y X) + ((Real.tan (tiltC ch N y) : ℝ) : ℂ) • Jp (nuC ch N y) X

lemma rip_nuC_of_mem {y : E} (hreg : (N (ch.φ y)).1 ≠ 0) {X : V}
    (hX : X ∈ horSpace (N (ch.φ y))) : rip X (nuC ch N y) = 0 := by
  have hX' := mem_horSpace.mp hX
  rw [nuC_smul_eq hreg, rip_rsmul_left] at hX'
  rcases mul_eq_zero.mp hX' with h | h
  · exact absurd h (norm_ne_zero_iff.mpr hreg)
  · rw [rip_comm]; exact h

/-- `⟨𝔖X, Y⟩ = ⟨𝔖X, Y⟩_{shapeForm}` on `𝒟 ∩ TΣ`. -/
lemma rip_shapeVec (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) {X Y : V}
    (hX : X ∈ horSpace (N (ch.φ y))) (hY : Y ∈ horSpace (N (ch.φ y))) :
    rip (shapeVec ch N y X) Y = shapeForm ch N y X Y := by
  rw [shapeVec, rip_add_left, rip_fderiv_nuC_lift hE hN hy hreg hX hY, rip_real_smul_left, Jp,
    rip_sub_left, rip_real_smul_left, rip_comm (nuC ch N y) Y, rip_nuC_of_mem hreg hY,
    show Real.tan (tiltC ch N y) = alphaN ch N y from alphaC_eq_alphaN hN hy]
  ring

lemma rip_shapeVec_nu (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0)
    (X : V) : rip (shapeVec ch N y X) (nuC ch N y) = 0 := by
  rw [shapeVec, rip_add_left, rip_nu_fderiv_nuC hN hy hreg, rip_real_smul_left, Jp, rip_sub_left,
    rip_real_smul_left, rip_nuC_self hreg]
  ring

/-- **CKL-RIG (2.8) along a chart**: `X z₀ = dz0(u, ν, E_𝔖X, ⟨E_u, X⟩)` at noncharacteristic points. -/
theorem zDer_lift_eq (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) {X : V}
    (hX : X ∈ horSpace (N (ch.φ y))) :
    zDer ch N y (lift ch y X) =
      dz0 (tiltC ch N y) (nuC ch N y)
        (shapeVec ch N y X - (X + ((rip X (I • nuC ch N y) : ℝ) : ℂ) • (I • nuC ch N y)))
        (uDer ch N y (lift ch y X) + rip X (I • nuC ch N y)) := by
  set v := lift ch y X
  have hφd : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hud : DifferentiableAt ℝ (tiltC ch N) y :=
    (contDiffAt_tiltC hN hy hreg).differentiableAt one_ne_zero
  have hνd : DifferentiableAt ℝ (nuC ch N) y :=
    (contDiffAt_nuC hN hy hreg).differentiableAt (by norm_num)
  have h0 : y + (0 : ℝ) • v = y := by simp
  have hz : HasDerivAt (fun s : ℝ => (ch.φ (y + s • v)).1) X 0 := by
    have := hasDerivAt_fst' (hasDerivAt_line hφd v)
    rwa [fderiv_lift hE hN hy hX] at this
  have hu : HasDerivAt (fun s : ℝ => tiltC ch N (y + s • v)) (uDer ch N y v) 0 :=
    hasDerivAt_line hud v
  have hν : HasDerivAt (fun s : ℝ => nuC ch N (y + s • v)) (fderiv ℝ (nuC ch N) y v) 0 :=
    hasDerivAt_line hνd v
  have hu0 : |tiltC ch N (y + (0 : ℝ) • v)| < Real.pi / 2 := by
    rw [h0]; exact abs_tiltOf (hN.unit _ (ch.mapsTo hy)) hreg
  have hcd := centre_differential_z (u := fun s : ℝ => tiltC ch N (y + s • v))
    (z := fun s : ℝ => (ch.φ (y + s • v)).1) (ν := fun s : ℝ => nuC ch N (y + s • v))
    (X := X) (SX := shapeVec ch N y X) hu0 hz hu hν (by simp only [h0, shapeVec]; abel)
  simp only [h0] at hcd
  -- the centre agrees with `z − cos u e^{uJ} ν` near `y`
  have hzc := hasDerivAt_line (differentiableAt_cenC_z hN.unit hN.contDiff hy) v
  have hev : (fun s : ℝ => (cenC ch N (y + s • v)).z) =ᶠ[𝓝 0]
      (fun s : ℝ => (ch.φ (y + s • v)).1 -
        ((Real.cos (tiltC ch N (y + s • v)) : ℂ) * eJ (tiltC ch N (y + s • v))) •
          nuC ch N (y + s • v)) := by
    have hc : ContinuousAt (fun s : ℝ => y + s • v) 0 := by fun_prop
    have hr : ∀ᶠ s in 𝓝 (0 : ℝ), y + s • v ∈ {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} := by
      apply hc.preimage_mem_nhds; rw [h0]; exact (isOpen_reg hN).mem_nhds ⟨hy, hreg⟩
    filter_upwards [hr] with s hs
    rw [cenC, centre_formula_normal _ (hN.unit _ (ch.mapsTo hs.1)) hs.2]
    rfl
  exact hzc.unique (hcd.congr_of_eventuallyEq hev)

end Chart

section Energy

variable [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- Frame expansion of a linear quantity of the lift: `L(lift W) = Σ_a ⟨E_a, W⟩ L(lift E_a)`. -/
lemma clm_lift_frame (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {W : V} (hW : W ∈ horSpace (N (ch.φ y))) :
    L (lift ch y W) = ∑ a, rip (hframe (N (ch.φ y)) a : V) W • L (lift ch y (hframe (N (ch.φ y)) a)) := by
  set M := N (ch.φ y)
  have hsub : (⟨W, hW⟩ : horSpace M) = ∑ c, rip (hframe M c : V) W • hframe M c := by
    ext; rw [Submodule.coe_sum]; simp only [Submodule.coe_smul]; exact (sum_hframe_smul hW).symm
  have hlin : lift ch y W = ∑ c, rip (hframe M c : V) W • lift ch y (hframe M c) := by
    rw [← liftLin_apply hE hN hy ⟨W, hW⟩, hsub, map_sum]
    simp only [map_smul, liftLin_apply]
  rw [hlin, map_sum]
  simp only [map_smul]

lemma sum_hframe_Z_sq {y : E} (hreg : (N (ch.φ y)).1 ≠ 0) :
    ∑ a, rip (hframe (N (ch.φ y)) a : V) (I • nuC ch N y) ^ 2 = 1 := by
  have h := sum_hframe_rip_mul hreg (I • nuC ch N y) (I • nuC ch N y)
  rw [rip_I_I, show nuOf (N (ch.φ y)) = nuC ch N y from rfl, rip_nuC_self hreg,
    rip_I_self, mul_zero, sub_zero] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `⟨𝔖X, W⟩ = Σ_b ⟨E_b, W⟩⟨𝔖X, E_b⟩` on `𝒟 ∩ TΣ`. -/
lemma shapeForm_frame_right (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) {X W : V}
    (hX : X ∈ horSpace (N (ch.φ y))) (hW : W ∈ horSpace (N (ch.φ y))) :
    shapeForm ch N y X W =
      ∑ b, rip (hframe (N (ch.φ y)) b : V) W * shapeForm ch N y X (hframe (N (ch.φ y)) b) := by
  rw [← rip_shapeVec hE hN hy hreg hX hW]
  have h := sum_hframe_rip_mul hreg (shapeVec ch N y X) W
  rw [show nuOf (N (ch.φ y)) = nuC ch N y from rfl, rip_shapeVec_nu hN hy hreg, zero_mul,
    sub_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [rip_comm (hframe (N (ch.φ y)) b : V) (shapeVec ch N y X),
    rip_shapeVec hE hN hy hreg hX (hframe (N (ch.φ y)) b).2]
  ring

/-- **CKL-RIG (2.9) along a chart, and the Step-2 form of the centre energy**:
`𝔢 = c²(|𝔖|² − 2H₀ + 2n + 2) + 2(|∇u|² + 2Zu + 1) + 2c²(⟨𝔖Z, ∇u⟩ − 2Zu − 2)`. -/
theorem centreEnergyC_eq (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    centreEnergyC ch N y =
      Real.cos (tiltC ch N y) ^ 2 *
          (shapeSqC ch N y - 2 * H0C ch N y + 2 * (Module.finrank ℂ V : ℝ) + 2) +
        2 * (gradUSqC ch N y + 2 * ZuC ch N y + 1) +
        2 * Real.cos (tiltC ch N y) ^ 2 *
          (frameSum (N (ch.φ y)) (fun X => shapeForm ch N y (I • nuC ch N y) X *
            uDer ch N y (lift ch y X)) - 2 * ZuC ch N y - 2) := by
  set M := N (ch.φ y)
  set Eb := hframe M
  set ν := nuC ch N y
  set Z := I • ν
  set c2 := Real.cos (tiltC ch N y) ^ 2
  set Sf : Fin (Module.finrank ℝ (horSpace M)) → Fin (Module.finrank ℝ (horSpace M)) → ℝ :=
    fun a b => shapeForm ch N y (Eb a) (Eb b)
  set z : Fin (Module.finrank ℝ (horSpace M)) → ℝ := fun a => rip (Eb a : V) Z
  set uD : Fin (Module.finrank ℝ (horSpace M)) → ℝ := fun a => uDer ch N y (lift ch y (Eb a))
  have hν1 : ‖ν‖ = 1 := norm_nuOf hreg
  have hZm : Z ∈ horSpace M := mem_horSpace.mpr (I_nuC_mem hreg)
  have hZν : rip Z ν = 0 := rip_I_self ν
  -- the shape defect `E_𝔖X`
  set ES : V → V := fun X => shapeVec ch N y X - (X + ((rip X Z : ℝ) : ℂ) • Z)
  have hESν : ∀ X, X ∈ horSpace M → rip (ES X) ν = 0 := by
    intro X hX
    simp only [ES, rip_sub_left, rip_add_left, rip_real_smul_left]
    rw [rip_shapeVec_nu hN hy hreg X, rip_nuC_of_mem hreg hX, hZν]
    ring
  have hESb : ∀ a b, rip (ES (Eb a)) (Eb b) = Sf a b - rip (Eb a : V) (Eb b) - z a * z b := by
    intro a b
    simp only [ES, rip_sub_left, rip_add_left, rip_real_smul_left,
      rip_shapeVec hE hN hy hreg (Eb a).2 (Eb b).2, Sf, z]
    rw [rip_comm Z (Eb b : V)]
    ring
  have hESZ : ∀ a, rip (ES (Eb a)) Z = shapeForm ch N y (Eb a) Z - 2 * z a := by
    intro a
    have hZZ : rip Z Z = 1 := by rw [rip_I_I, rip_nuC_self hreg]
    simp only [ES, rip_sub_left, rip_add_left, rip_real_smul_left,
      rip_shapeVec hE hN hy hreg (Eb a).2 hZm, hZZ, z]
    ring
  have hESsq : ∀ a, ‖ES (Eb a)‖ ^ 2 = ∑ b, rip (ES (Eb a)) (Eb b) ^ 2 := by
    intro a
    have h := sum_hframe_rip_mul hreg (ES (Eb a)) (ES (Eb a))
    rw [show nuOf M = ν from rfl, hESν _ (Eb a).2, mul_zero, sub_zero, rip_self] at h
    rw [← h]
    exact Finset.sum_congr rfl fun b _ => by rw [rip_comm (Eb b : V)]; ring
  -- each frame term of `𝔢`
  have hterm : ∀ a, ‖zDer ch N y (lift ch y (Eb a))‖ ^ 2 + (uD a + rip Z (Eb a)) ^ 2 =
      c2 * ∑ b, (Sf a b - rip (Eb a : V) (Eb b) - z a * z b) ^ 2 + 2 * (uD a + z a) ^ 2 +
        2 * c2 * ((uD a + z a) * (shapeForm ch N y (Eb a) Z - 2 * z a)) := by
    intro a
    rw [zDer_lift_eq hE hN hy hreg (Eb a).2, norm_dz0_sq _ hν1 (hESν _ (Eb a).2)]
    change c2 * ‖ES (Eb a)‖ ^ 2 + _ + 2 * c2 * (_ * rip (ES (Eb a)) Z) + _ = _
    rw [hESsq, hESZ]
    simp only [hESb, z]
    rw [rip_comm Z (Eb a : V)]
    ring
  -- the frame sums
  have horth : ∀ a b, rip (Eb a : V) (Eb b) = if a = b then 1 else 0 := by
    intro a b
    rw [rip_eq_real_inner, ← Submodule.coe_inner]
    exact orthonormal_iff_ite.mp Eb.orthonormal a b
  have hz2 : ∑ a, z a ^ 2 = 1 := sum_hframe_Z_sq hreg
  have hcard : ∑ _a : Fin (Module.finrank ℝ (horSpace M)), (1 : ℝ) =
      2 * (Module.finrank ℂ V : ℝ) - 1 := by
    rw [← sum_norm_hframe_sq hreg]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show ‖(Eb a : V)‖ = ‖Eb a‖ from rfl, Eb.orthonormal.1 a, one_pow]
  have hH0 : ∑ a, Sf a a = H0C ch N y := frameSum_shapeForm_self y
  have hSZZ : ∑ a, ∑ b, Sf a b * (z a * z b) = shapeForm ch N y Z Z :=
    sum_shapeForm_Z b hE hN hy hreg
  have hS2 : ∑ a, ∑ b, Sf a b ^ 2 = shapeSqC ch N y := rfl
  have hZu : ∑ a, uD a * z a = ZuC ch N y := by
    have h := clm_lift_frame hE hN hy (uDer ch N y) hZm
    rw [ZuC, h]
    exact Finset.sum_congr rfl fun a _ => by simp only [smul_eq_mul, uD, z]; ring
  have hgu : ∑ a, uD a ^ 2 = gradUSqC ch N y := rfl
  have hSZ1 : ∑ a, z a * shapeForm ch N y (Eb a) Z = shapeForm ch N y Z Z := by
    rw [← hSZZ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [shapeForm_frame_right hE hN hy hreg (Eb a).2 hZm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp only [Sf, z]; ring
  have hSZu : ∑ a, uD a * shapeForm ch N y (Eb a) Z =
      frameSum M (fun X => shapeForm ch N y Z X * uDer ch N y (lift ch y X)) := by
    unfold frameSum
    exact Finset.sum_congr rfl fun a _ => by rw [shapeForm_comm]; simp only [uD]; ring
  -- the double sum `|E_𝔖|²`
  have hESsum : ∑ a, ∑ b, (Sf a b - rip (Eb a : V) (Eb b) - z a * z b) ^ 2 =
      shapeSqC ch N y - 2 * H0C ch N y - 2 * shapeForm ch N y Z Z +
        2 * (Module.finrank ℂ V : ℝ) + 2 := by
    have e : ∀ a b, (Sf a b - rip (Eb a : V) (Eb b) - z a * z b) ^ 2 =
        Sf a b ^ 2 - 2 * (Sf a b * (z a * z b)) + (z a * z b) ^ 2 +
          (if a = b then 1 - 2 * Sf a b + 2 * z a ^ 2 else 0) := by
      intro a b
      rw [horth a b]
      split_ifs with hab
      · subst hab; ring
      · ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hS2, hSZZ]
    have e2 : ∑ a, ∑ b, (z a * z b) ^ 2 = 1 := by
      simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hz2, one_mul]
    have e3 : ∑ a, ∑ b, (if a = b then 1 - 2 * Sf a b + 2 * z a ^ 2 else (0 : ℝ)) =
        (2 * (Module.finrank ℂ V : ℝ) - 1) - 2 * H0C ch N y + 2 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hcard, hH0, hz2]
      ring
    rw [e2, e3]
    ring
  rw [centreEnergyC]
  unfold frameSum
  rw [Finset.sum_congr rfl fun a _ => hterm a]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hESsum]
  have hEu : ∑ a, (uD a + z a) ^ 2 = gradUSqC ch N y + 2 * ZuC ch N y + 1 := by
    simp only [add_sq, Finset.sum_add_distrib, ← hgu, hz2, ← hZu, Finset.mul_sum]
    ring_nf
  have hcross : ∑ a, (uD a + z a) * (shapeForm ch N y (Eb a) Z - 2 * z a) =
      frameSum M (fun X => shapeForm ch N y Z X * uDer ch N y (lift ch y X)) -
        2 * ZuC ch N y + shapeForm ch N y Z Z - 2 := by
    have e : ∀ a, (uD a + z a) * (shapeForm ch N y (Eb a) Z - 2 * z a) =
        uD a * shapeForm ch N y (Eb a) Z - 2 * (uD a * z a) + z a * shapeForm ch N y (Eb a) Z -
          2 * z a ^ 2 := fun a => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hSZu, hZu,
      hSZ1, hz2]
    ring
  rw [hEu, hcross]
  simp only [frameSum]
  ring

end Energy

end PansuC2
