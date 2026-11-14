/-
**CKL-RIG Proposition 4.4** (CKL-RIG Lemma 3.4): `2n I_F = (2n+1) P₀(Σ) − β`, and the finiteness of `P₀`, `I_F`, `β`.

The source integrates `div_Σ Y` for the `C¹` tangent field `Y = u JN_H` against `σ₁`, using
`div_Σ Y = cos u (Zu + u div^H_Σ Z)` and `div^H_Σ Z = 2nα` (the divergence of Z = Jν_H). Here, in chart form:

* `xiVec`: the chart field `Ξ = Σ_a colVec(hor(φ, e_a), hor(φ, J e_a))` (`e_a` a real orthonormal basis of `V`)
  satisfies `Dφ(Ξ) = 2c hor(J N_H)` and `div Ξ = 2·2n·c N_T` (`c` the signed chart determinant).
  This is `div_Σ(J N_H) = 2n N_T` (equivalently the divergence of Z = Jν_H), obtained from Cramer's rule and
  `[X_j, Y_j] = −2T` only, without differentiating `N`.
* `fluxVec = (ε/2) u Ξ` is the chart field of `|c| Y`, and it is `C¹` on the whole chart, also at
  characteristic points (`contDiffOn_smul_of_vanish`: `Ξ = 0` there, `Du` is bounded near them).
* `div(fluxVec) = |c||N_H| (Zu + 2n(F − 1))` at noncharacteristic points.

Stokes on the closed hypersurface in chart form (`sum_integral_fderiv_partition_eq_zero`) and the
nullity of the characteristic set give CKL-RIG Proposition 4.4, for every `n ≥ 1`.
-/
module

public import PansuC2.CharNull
public import PansuC2.ChartPartition
public import PansuC2.ChartTransition
public import PansuC2.FirstVariation
public import PansuC2.VolumeVariation

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-! ### The chart field of `2 J N_H` -/

section Xi

variable (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- The chart field `Ξ = Σ_a Σ_k det[hor(φ, e_a), ∂φ, hor(φ, J e_a) (slot k)] b_k`. -/
def xiVec (ch : C2Chart E S) (y : E) : E :=
  ∑ a, colVec b (fun z => hor (ch.φ z) (eV a)) (fun z => hor (ch.φ z) (I • (eV a : V))) ch.φ y

/-- `hor p` as a linear map. -/
def horL (p : V × ℝ) : V →ₗ[ℝ] V × ℝ where
  toFun := hor p
  map_add' := hor_add p
  map_smul' c X := hor_smul p c X

lemma sum_rip_smul_I (x : V) :
    ∑ a, (rip x (eV a) • (I • (eV a : V)) - rip x (I • (eV a : V)) • (eV a : V)) =
      (2 : ℝ) • (I • x) := by
  have h1 : ∑ a, rip x (eV a) • (eV a : V) = x := by
    conv_rhs => rw [← (eV (V := V)).sum_repr' x]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [rip_eq_real_inner, real_inner_comm]
  have h2 : ∑ a, rip (I • x) (eV a) • (eV a : V) = I • x := by
    conv_rhs => rw [← (eV (V := V)).sum_repr' (I • x)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [rip_eq_real_inner, real_inner_comm]
  have h3 : ∀ a, rip x (I • (eV a : V)) = -rip (I • x) (eV a) := by
    intro a; rw [rip_I_left]; ring
  simp only [h3, neg_smul, sub_neg_eq_add, Finset.sum_add_distrib]
  rw [h2]
  have h4 : ∑ a, rip x (eV a) • (I • (eV a : V)) = I • x := by
    rw [← h1]
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h1, smul_comm]
  rw [h4, two_smul]

variable [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- `Dφ(Ξ) = 2c hor(φ, J N_H)`. -/
lemma fderiv_xiVec (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) :
    fderiv ℝ ch.φ y (xiVec b ch y) =
      (2 * chartDet ch N b y) • hor (ch.φ y) (I • (N (ch.φ y)).1) := by
  have hc : colsD b ch.φ y = fun j => fderiv ℝ ch.φ y (b j) := rfl
  simp only [xiVec, map_sum, fderiv_colVec, hc, detCol_chart hN b hy, g1Lin_apply, g1pair_hor]
  have : ∀ a, (rip (N (ch.φ y)).1 (eV a) * chartDet ch N b y) • hor (ch.φ y) (I • (eV a : V)) -
      (rip (N (ch.φ y)).1 (I • (eV a : V)) * chartDet ch N b y) • hor (ch.φ y) (eV a) =
      chartDet ch N b y • horL (ch.φ y) (rip (N (ch.φ y)).1 (eV a) • (I • (eV a : V)) -
        rip (N (ch.φ y)).1 (I • (eV a : V)) • (eV a : V)) := by
    intro a
    simp only [map_sub, map_smul, horL, LinearMap.coe_mk, AddHom.coe_mk, smul_sub, smul_smul,
      mul_comm (chartDet ch N b y)]
  simp only [this, ← Finset.smul_sum, ← map_sum, sum_rip_smul_I, map_smul, smul_smul]
  rw [mul_comm]; rfl

omit [FiniteDimensional ℝ E] in
lemma contDiffOn_hor_const (X : V) : ContDiffOn ℝ 1 (fun z => hor (ch.φ z) X) ch.U := by
  have hφ : ContDiffOn ℝ 1 ch.φ ch.U := ch.contDiff.of_le (by norm_num)
  have h : (fun z => hor (ch.φ z) X) = fun z => (X, -inner ℝ (I • (ch.φ z).1) X) := by
    funext z; simp [hor, rip_eq_real_inner]
  rw [h]
  exact contDiffOn_const.prodMk ((hφ.fst.const_smul I).inner ℝ contDiffOn_const).neg

omit [FiniteDimensional ℝ E] in
lemma differentiableAt_hor_const {y : E} (hy : y ∈ ch.U) (X : V) :
    DifferentiableAt ℝ (fun z => hor (ch.φ z) X) y :=
  differentiableAt_hor_comp
    ((ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num))
    (differentiableAt_const X)

omit [FiniteDimensional ℝ E] in
lemma fderiv_hor_const {y : E} (hy : y ∈ ch.U) (X : V) (v : E) :
    fderiv ℝ (fun z => hor (ch.φ z) X) y v = (-rip (I • (fderiv ℝ ch.φ y v).1) X) • eT := by
  rw [fderiv_hor_comp ((ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt
    (by norm_num)) (differentiableAt_const X) v]
  simp only [fderiv_const_apply, zero_apply]
  ext <;> simp [hor, horD, eT]

/-- Cramer's identity paired with a linear functional vanishing on `e_t`. -/
lemma sum_detCol_update_mul (w : Fin 𝔪 → V × ℝ) (a x : V × ℝ) (ℓ : (V × ℝ) →ₗ[ℝ] ℝ) :
    ∑ k, ℓ (w k) * detCol (Function.update w k x) a = detCol w a * ℓ x - detCol w x * ℓ a := by
  have h := congrArg ℓ (sum_detCol_update_smul w a x)
  simp only [map_sum, map_smul, map_sub, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The linear functional `v ↦ −⟨J v_z, X⟩` (the `t`-derivative of `hor(·, X)`). -/
def horDL (X : V) : (V × ℝ) →ₗ[ℝ] ℝ where
  toFun v := -rip (I • v.1) X
  map_add' v w := by simp [smul_add, rip_add_left]; ring
  map_smul' r v := by
    simp only [Prod.smul_fst, RingHom.id_apply, smul_eq_mul]
    rw [smul_comm, rip_rsmul_left]; ring

/-- **`div Ξ = 2·2n · c N_T`** (this is `div_Σ(JN_H) = 2n N_T`, i.e. the divergence of Z = Jν_H). -/
theorem divB_xiVec (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) :
    divB b (xiVec b ch) y = 2 * (𝔪 : ℝ) * ((N (ch.φ y)).2 * chartDet ch N b y) := by
  have hφ : ContDiffAt ℝ 2 ch.φ y := ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  have hc : colsD b ch.φ y = fun j => fderiv ℝ ch.φ y (b j) := rfl
  -- divergence of each summand
  have hterm : ∀ a, divB b (colVec b (fun z => hor (ch.φ z) (eV a))
      (fun z => hor (ch.φ z) (I • (eV a : V))) ch.φ) y = 2 * detCol (colsD b ch.φ y) eT := by
    intro a
    rw [divB_colVec hφ (differentiableAt_hor_const hy _) (differentiableAt_hor_const hy _)]
    simp only [fderiv_hor_const hy, detCol_update_smul, map_smul, smul_eq_mul]
    have e1 : ∀ k, -rip (I • (fderiv ℝ ch.φ y (b k)).1) (eV a : V) =
        horDL (eV a : V) (colsD b ch.φ y k) := fun k => rfl
    have e2 : ∀ k, -rip (I • (fderiv ℝ ch.φ y (b k)).1) (I • (eV a : V)) =
        horDL (I • (eV a : V)) (colsD b ch.φ y k) := fun k => rfl
    simp only [e1, e2]
    rw [sum_detCol_update_mul, sum_detCol_update_mul]
    have h1 : horDL (eV a : V) (hor (ch.φ y) (I • (eV a : V))) = 1 := by
      simp only [horDL, LinearMap.coe_mk, AddHom.coe_mk, hor, smul_smul, I_mul_I, neg_one_smul,
        rip_neg_left, neg_neg, rip_self, (eV (V := V)).orthonormal.1 a, one_pow]
    have h2 : horDL (I • (eV a : V)) (hor (ch.φ y) (eV a)) = -1 := by
      simp only [horDL, LinearMap.coe_mk, AddHom.coe_mk, hor, rip_I_I, rip_self,
        (eV (V := V)).orthonormal.1 a, one_pow]
    have h3 : ∀ X : V, horDL X eT = 0 := fun X => by simp [horDL, eT]
    rw [h1, h2, h3, h3]
    ring
  have hd : ∀ a, DifferentiableAt ℝ (colVec b (fun z => hor (ch.φ z) (eV a))
      (fun z => hor (ch.φ z) (I • (eV a : V))) ch.φ) y := fun a =>
    ((contDiffOn_colVec (b := b) ch.isOpen ch.contDiff (contDiffOn_hor_const _)
      (contDiffOn_hor_const _)).contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt one_ne_zero
  have hsum : divB b (xiVec b ch) y = ∑ a, divB b (colVec b (fun z => hor (ch.φ z) (eV a))
      (fun z => hor (ch.φ z) (I • (eV a : V))) ch.φ) y := by
    have hfd : fderiv ℝ (xiVec b ch) y = ∑ a, fderiv ℝ (colVec b (fun z => hor (ch.φ z) (eV a))
        (fun z => hor (ch.φ z) (I • (eV a : V))) ch.φ) y := by
      rw [show xiVec b ch = fun z => ∑ a, colVec b (fun z => hor (ch.φ z) (eV a))
        (fun z => hor (ch.φ z) (I • (eV a : V))) ch.φ z from rfl]
      exact fderiv_fun_sum (u := Finset.univ) (A := fun a => colVec b (fun z => hor (ch.φ z) (eV a))
        (fun z => hor (ch.φ z) (I • (eV a : V))) ch.φ) (x := y) fun a _ => hd a
    unfold divB
    rw [hfd]
    simp only [sum_apply, map_sum]
    exact Finset.sum_comm
  rw [hsum, Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hc, detCol_chart hN b hy, g1Lin_apply]
  have : g1pair (ofProd (ch.φ y)) (N (ch.φ y)) eT = (N (ch.φ y)).2 := by
    simp [g1pair, eT, Heis.Θ]
  rw [this]; ring

end Xi

/-! ### A product rule across a vanishing set -/

section Product

omit [FiniteDimensional ℂ V]

/-- `f • g` is `C¹` on an open `U` if `g ∈ C¹(U)`, `f` is continuous on `U` and `C¹` off a set `Z`
on which `g` vanishes, and `Df` is bounded near every point of `Z` (off `Z`). At `y ∈ Z` the
derivative is `f(y) Dg(y)`. -/
theorem contDiffOn_smul_of_vanish {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U Z : Set E} (hU : IsOpen U) {f : E → ℝ} {g : E → F}
    (hg : ContDiffOn ℝ 1 g U) (hf : ContinuousOn f U)
    (hfZ : ∀ y ∈ U, y ∉ Z → ContDiffAt ℝ 1 f y)
    (hgZ : ∀ y ∈ U, y ∈ Z → g y = 0)
    (hbd : ∀ y ∈ U, y ∈ Z → ∃ C, ∀ᶠ z in 𝓝 y, z ∉ Z → ‖fderiv ℝ f z‖ ≤ C) :
    ContDiffOn ℝ 1 (fun z => f z • g z) U := by
  have hgd : ∀ y ∈ U, HasFDerivAt g (fderiv ℝ g y) y := fun y hy =>
    ((hg.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
  -- derivative at the points of `Z`
  have hZd : ∀ y ∈ U, y ∈ Z → HasFDerivAt (fun z => f z • g z) (f y • fderiv ℝ g y) y := by
    intro y hy hyZ
    rw [hasFDerivAt_iff_isLittleO]
    have h1 : (fun z => (f z - f y) • g z) =o[𝓝 y] fun z => z - y := by
      have ho : (fun z => f z - f y) =o[𝓝 y] fun _ => (1 : ℝ) := by
        rw [Asymptotics.isLittleO_one_iff]
        have := (hf.continuousAt (hU.mem_nhds hy)).sub_const (f y)
        rw [sub_self] at this
        exact this
      have hO : g =O[𝓝 y] fun z => z - y := by
        have := (hgd y hy).isBigO_sub
        simpa [hgZ y hy hyZ] using this
      simpa using ho.smul_isBigO hO
    have h2 : (fun z => f y • (g z - g y - fderiv ℝ g y (z - y))) =o[𝓝 y] fun z => z - y :=
      (hgd y hy).isLittleO.const_smul_left (f y)
    refine (h1.add h2).congr_left fun z => ?_
    simp only [smul_apply, hgZ y hy hyZ, smul_zero, sub_zero]
    module
  have hd : DifferentiableOn ℝ (fun z => f z • g z) U := by
    intro y hy
    by_cases hyZ : y ∈ Z
    · exact (hZd y hy hyZ).differentiableAt.differentiableWithinAt
    · exact (((hfZ y hy hyZ).differentiableAt one_ne_zero).smul
        (hgd y hy).differentiableAt).differentiableWithinAt
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).mpr ⟨hd, by simp, ?_⟩
  rw [contDiffOn_zero]
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hyZ : y ∈ Z
  · -- `fderiv (f • g) z = f z • Dg z + R z`, `‖R z‖ ≤ C ‖g z‖`
    obtain ⟨C, hC⟩ := hbd y hy hyZ
    have hDg : ContinuousAt (fderiv ℝ g) y :=
      (hg.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hy)
    have hfc : ContinuousAt f y := hf.continuousAt (hU.mem_nhds hy)
    have hgc : ContinuousAt g y := (hgd y hy).continuousAt
    have hmain : Tendsto (fun z => f z • fderiv ℝ g z) (𝓝 y) (𝓝 (f y • fderiv ℝ g y)) :=
      hfc.smul hDg
    have hR : Tendsto (fun z => fderiv ℝ (fun z => f z • g z) z - f z • fderiv ℝ g z) (𝓝 y)
        (𝓝 0) := by
      have hg0 : Tendsto (fun z => (max C 0) * ‖g z‖) (𝓝 y) (𝓝 0) := by
        have := (hgc.norm.const_mul (max C 0))
        simpa [hgZ y hy hyZ] using this.tendsto
      refine squeeze_zero_norm' ?_ hg0
      filter_upwards [hC, hU.mem_nhds hy] with z hz hzU
      by_cases hzZ : z ∈ Z
      · rw [(hZd z hzU hzZ).fderiv, sub_self, norm_zero]; positivity
      · have hfz := ((hfZ z hzU hzZ).differentiableAt one_ne_zero).hasFDerivAt
        have hfd : fderiv ℝ (fun z => f z • g z) z =
            f z • fderiv ℝ g z + (fderiv ℝ f z).smulRight (g z) := (hfz.smul (hgd z hzU)).fderiv
        rw [hfd, add_sub_cancel_left,
          ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_right ((hz hzZ).trans (le_max_left _ _)) (norm_nonneg _)
    have := hmain.add hR
    simp only [add_sub_cancel, add_zero] at this
    rw [ContinuousAt, (hZd y hy hyZ).fderiv]
    exact this
  · exact ((hfZ y hy hyZ).smul (hg.contDiffAt (hU.mem_nhds hy))).continuousAt_fderiv
      (by norm_num) |>.congr (by rfl)

end Product

/-! ### The flux field `|c| u JN_H` in a chart -/

section Flux

variable (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) [FiniteDimensional ℝ E]
  {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

omit [FiniteDimensional ℝ E] in
lemma contDiffOn_xiVec : ContDiffOn ℝ 1 (xiVec b ch) ch.U := by
  have : xiVec b ch = fun z => ∑ a, colVec b (fun z => hor (ch.φ z) (eV a))
      (fun z => hor (ch.φ z) (I • (eV a : V))) ch.φ z := rfl
  rw [this]
  exact ContDiffOn.sum fun a _ => contDiffOn_colVec (b := b) ch.isOpen ch.contDiff
    (contDiffOn_hor_const _) (contDiffOn_hor_const _)

lemma xiVec_eq_zero (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hc : (N (ch.φ y)).1 = 0) :
    xiVec b ch y = 0 := by
  apply ch.immersion y hy
  rw [fderiv_xiVec b hN hy, hc, map_zero]
  ext <;> simp [hor]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
/-- The derivative of the tilt `u = arcsin N_T` at a noncharacteristic point. -/
lemma hasFDerivAt_tiltC (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) :
    HasFDerivAt (tiltC ch N) (‖(N (ch.φ y)).1‖⁻¹ •
      (ContinuousLinearMap.snd ℝ V ℝ).comp (fderiv ℝ (fun z => N (ch.φ z)) y)) y := by
  have hu := hN.unit _ (ch.mapsTo hy)
  have hs := abs_lt.mp (abs_snd_lt_one hu hreg)
  have hM : HasFDerivAt (fun z => N (ch.φ z)) (fderiv ℝ (fun z => N (ch.φ z)) y) y :=
    ((hN.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
  have ha := (Real.hasDerivAt_arcsin (x := (N (ch.φ y)).2) (by linarith) (by linarith))
  have h := ha.comp_hasFDerivAt y hM.snd
  have hsq : √(1 - (N (ch.φ y)).2 ^ 2) = ‖(N (ch.φ y)).1‖ := by
    rw [show 1 - (N (ch.φ y)).2 ^ 2 = ‖(N (ch.φ y)).1‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  rw [hsq, one_div] at h
  exact h

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
/-- `N_T DN_T = −⟨N_H, DN_H⟩` (differentiating `|N| = 1` along the chart). -/
lemma snd_mul_fderiv_snd (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (v : E) :
    (N (ch.φ y)).2 * (fderiv ℝ (fun z => N (ch.φ z)) y v).2 =
      -rip (N (ch.φ y)).1 (fderiv ℝ (fun z => N (ch.φ z)) y v).1 := by
  have hM : HasFDerivAt (fun z => N (ch.φ z)) (fderiv ℝ (fun z => N (ch.φ z)) y) y :=
    ((hN.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
  have h1 := (hM.fst.inner ℝ hM.fst).add (hM.snd.mul hM.snd)
  have hev : (fun z => inner ℝ (N (ch.φ z)).1 (N (ch.φ z)).1 + (N (ch.φ z)).2 * (N (ch.φ z)).2)
      =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [ch.isOpen.mem_nhds hy] with z hz
    rw [real_inner_self_eq_norm_sq, ← sq, hN.unit _ (ch.mapsTo hz)]
  have h0 := h1.unique ((hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq hev)
  have := congrArg (fun L => L v) h0
  simp only [zero_apply, add_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.prod_apply] at this
  rw [real_inner_comm (N (ch.φ y)).1] at this
  rw [rip_eq_real_inner]
  linarith

/-- `Du` is bounded near a characteristic point (`|Du| ≤ 2|DN|` where `|N_T| ≥ 1/2`). -/
lemma exists_fderiv_tiltC_bound (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hc : (N (ch.φ y)).1 = 0) :
    ∃ C, ∀ᶠ z in 𝓝 y, (N (ch.φ z)).1 ≠ 0 → ‖fderiv ℝ (tiltC ch N) z‖ ≤ C := by
  have hD : ContinuousOn (fderiv ℝ (fun z => N (ch.φ z))) ch.U :=
    hN.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen le_rfl
  have hMc : ContinuousAt (fun z => N (ch.φ z)) y :=
    hN.contDiff.continuousOn.continuousAt (ch.isOpen.mem_nhds hy)
  have hT : |(N (ch.φ y)).2| = 1 := by
    have := hN.unit _ (ch.mapsTo hy)
    rw [hc, norm_zero] at this
    have h2 : (N (ch.φ y)).2 ^ 2 = 1 := by linarith
    have h3 : |(N (ch.φ y)).2| ^ 2 = 1 := by rw [sq_abs]; exact h2
    nlinarith [abs_nonneg (N (ch.φ y)).2]
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (ch.isOpen.mem_nhds hy)
  have hKU : Metric.closedBall y (r / 2) ⊆ ch.U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU
  obtain ⟨C0, hC00, hC0⟩ := exists_nonneg_bound (F := E →L[ℝ] V × ℝ)
    (isCompact_closedBall y (r / 2)) (hD.mono hKU)
  refine ⟨2 * C0, ?_⟩
  have h1 : ∀ᶠ z in 𝓝 y, z ∈ Metric.closedBall y (r / 2) :=
    Metric.closedBall_mem_nhds y (half_pos hr)
  have h2 : ∀ᶠ z in 𝓝 y, (1 : ℝ) / 2 < |(N (ch.φ z)).2| := by
    have ht : Tendsto (fun z => |(N (ch.φ z)).2|) (𝓝 y) (𝓝 |(N (ch.φ y)).2|) :=
      hMc.snd.abs
    rw [hT] at ht
    exact ht.eventually_const_lt (by norm_num)
  filter_upwards [h1, h2] with z hzK hz2 hreg
  have hzU := hKU hzK
  have hz1 := hC0 z hzK
  rw [(hasFDerivAt_tiltC hN hzU hreg).fderiv]
  have hpos : 0 < ‖(N (ch.φ z)).1‖ := norm_pos_iff.mpr hreg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs]
  set D := fderiv ℝ (fun z => N (ch.φ z)) z
  have hrel := snd_mul_fderiv_snd hN hzU v
  have hb1 : |rip (N (ch.φ z)).1 (D v).1| ≤ ‖(N (ch.φ z)).1‖ * (C0 * ‖v‖) := by
    rw [rip_eq_real_inner]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_fst_le (D v)).trans ((D.le_opNorm v).trans ?_)
    exact mul_le_mul_of_nonneg_right hz1 (norm_nonneg _)
  have hb2 : |(D v).2| * |(N (ch.φ z)).2| ≤ ‖(N (ch.φ z)).1‖ * (C0 * ‖v‖) := by
    rw [← abs_mul, mul_comm, hrel, abs_neg]; exact hb1
  have hb3 : |(D v).2| ≤ 2 * (‖(N (ch.φ z)).1‖ * (C0 * ‖v‖)) := by
    have : |(D v).2| * (1 / 2) ≤ |(D v).2| * |(N (ch.φ z)).2| :=
      mul_le_mul_of_nonneg_left hz2.le (abs_nonneg _)
    linarith
  rw [abs_norm, inv_mul_le_iff₀ hpos]
  calc |(D v).2| ≤ 2 * (‖(N (ch.φ z)).1‖ * (C0 * ‖v‖)) := hb3
    _ = ‖(N (ch.φ z)).1‖ * (2 * C0 * ‖v‖) := by ring

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma continuousOn_tiltC (hN : ChartNormal ch N) : ContinuousOn (tiltC ch N) ch.U :=
  Real.continuous_arcsin.comp_continuousOn hN.contDiff.continuousOn.snd

/-- `u Ξ` is `C¹` on the whole chart (also at characteristic points, where `Ξ = 0`). -/
lemma contDiffOn_uXi (hN : ChartNormal ch N) :
    ContDiffOn ℝ 1 (fun y => tiltC ch N y • xiVec b ch y) ch.U :=
  contDiffOn_smul_of_vanish (Z := {y | (N (ch.φ y)).1 = 0}) ch.isOpen (contDiffOn_xiVec b)
    (continuousOn_tiltC hN) (fun y hy hreg => contDiffAt_tiltC hN hy hreg)
    (fun y hy hc => xiVec_eq_zero b hN hy hc)
    (fun y hy hc => exists_fderiv_tiltC_bound hN hy hc)

/-- The chart field of `|c| Y`, `Y = u JN_H`: `fluxVec = (ε/2) u Ξ`. -/
def fluxVec (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (y : E) : E :=
  (orientC ch N b y / 2) • (tiltC ch N y • xiVec b ch y)

lemma contDiffOn_fluxVec (hN : ChartNormal ch N) : ContDiffOn ℝ 1 (fluxVec b ch N) ch.U := by
  intro y hy
  refine ((((contDiffOn_uXi b hN).contDiffAt (ch.isOpen.mem_nhds hy)).const_smul
    (orientC ch N b y / 2)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [orientC_eventually_eq b hN hy] with z hz
  simp [fluxVec, hz]

/-- `Dφ(fluxVec) = |c| · u hor(J N_H)`. -/
lemma fderiv_fluxVec (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) :
    fderiv ℝ ch.φ y (fluxVec b ch N y) = |chartDet ch N b y| •
      (tiltOf (N (ch.φ y)) • hor (ch.φ y) (I • (N (ch.φ y)).1)) := by
  rw [fluxVec, map_smul, map_smul, fderiv_xiVec b hN hy, smul_smul, smul_smul, smul_smul,
    ← sign_mul_self (chartDet ch N b y), orientC, tiltC]
  congr 1
  ring

/-- `Ξ = 2c|N_H| · lift(Z)` at a noncharacteristic point (`Z = Jν_H`). -/
lemma xiVec_eq_lift (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) :
    xiVec b ch y = (2 * chartDet ch N b y * ‖(N (ch.φ y)).1‖) •
      lift ch y (I • nuC ch N y) := by
  have hc := chartDet_ne_zero hN b hy
  have hn : ‖(N (ch.φ y)).1‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hl : lift ch y (I • nuC ch N y) = (2 * chartDet ch N b y * ‖(N (ch.φ y)).1‖)⁻¹ •
      xiVec b ch y := by
    apply lift_eq_of_fderiv hy
    rw [map_smul, fderiv_xiVec b hN hy, smul_smul, nuC, nuOf_eq_smul, smul_comm I, hor_smul]
    congr 1
    field_simp
  rw [hl, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- **The flux identity in a chart**: at a noncharacteristic point,
`div(fluxVec) = |c||N_H| (Zu + 2n(F − 1))` (`|c||N_H|` is the `σ_H` density). -/
theorem divB_fluxVec (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) :
    divB b (fluxVec b ch N) y = sigmaHDensity ch N b y *
      (ZuC ch N y + 2 * (Module.finrank ℂ V : ℝ) * (FC ch N y - 1)) := by
  have hd1 : DifferentiableAt ℝ (tiltC ch N) y :=
    (contDiffAt_tiltC hN hy hreg).differentiableAt one_ne_zero
  have hd2 : DifferentiableAt ℝ (xiVec b ch) y :=
    ((contDiffOn_xiVec b).contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt one_ne_zero
  have hdiv : divB b (fluxVec b ch N) y =
      orientC ch N b y / 2 * divB b (fun z => tiltC ch N z • xiVec b ch z) y := by
    have hev : fluxVec b ch N =ᶠ[𝓝 y] fun z => (orientC ch N b y / 2) •
        (tiltC ch N z • xiVec b ch z) := by
      filter_upwards [orientC_eventually_eq b hN hy] with z hz
      simp [fluxVec, hz]
    have hcd : DifferentiableAt ℝ (fun z => tiltC ch N z • xiVec b ch z) y := hd1.smul hd2
    simp only [divB, hev.fderiv_eq]
    rw [fderiv_fun_const_smul hcd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_apply, map_smul, smul_eq_mul]
  rw [hdiv, divB_smul b hd1 hd2, divB_xiVec b hN hy, xiVec_eq_lift b hN hy hreg, map_smul]
  have hZu : fderiv ℝ (tiltC ch N) y (lift ch y (I • nuC ch N y)) = ZuC ch N y := rfl
  rw [hZu]
  -- the densities
  have hu := hN.unit _ (ch.mapsTo hy)
  have hpos : 0 < ‖(N (ch.φ y)).1‖ := norm_pos_iff.mpr hreg
  have hsig : sigmaHDensity ch N b y = ‖(N (ch.φ y)).1‖ * |chartDet ch N b y| := by
    rw [sigmaHDensity, ← chartDet_sq hN b hy, Real.sqrt_sq_eq_abs]
  have htan : Real.tan (tiltC ch N y) = (N (ch.φ y)).2 / ‖(N (ch.φ y)).1‖ := by
    rw [tiltC, tiltOf, Real.tan_arcsin,
      show 1 - (N (ch.φ y)).2 ^ 2 = ‖(N (ch.φ y)).1‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  have hm : (Module.finrank ℝ V : ℝ) = 2 * (Module.finrank ℂ V : ℝ) := by
    rw [finrank_real_of_complex]; push_cast; ring
  rw [hsig, FC, htan, hm, ← sign_mul_self (chartDet ch N b y), orientC]
  field_simp
  ring

end Flux

/-! ### Chart independence of `Xu` -/

section Trans

variable [FiniteDimensional ℝ E] {ch ch' : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- `Xu` (for horizontal tangent `X`) does not depend on the chart. -/
lemma uDer_lift_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN' : ChartNormal ch' N) (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch')
    (hreg : (N (ch.φ y)).1 ≠ 0) {X : V} (hX : X ∈ horSpace (N (ch.φ y))) :
    uDer ch N y (lift ch y X) = uDer ch' N (trans ch ch' y) (lift ch' (trans ch ch' y) X) := by
  set x := trans ch ch' y
  have hx : x ∈ ch'.U := trans_mem hy
  have hφx : ch'.φ x = ch.φ y := φ_trans hy
  have hreg' : (N (ch'.φ x)).1 ≠ 0 := by rwa [hφx]
  have hτ := differentiableAt_trans hE hinj' hy
  have hu' : DifferentiableAt ℝ (tiltC ch' N) x :=
    (contDiffAt_tiltC hN' hx hreg').differentiableAt one_ne_zero
  have hev : tiltC ch N =ᶠ[𝓝 y] tiltC ch' N ∘ trans ch ch' := by
    filter_upwards [eventually_φ_trans hy] with z hz
    simp [tiltC, hz]
  have hD : fderiv ℝ (tiltC ch N) y = (fderiv ℝ (tiltC ch' N) x).comp (fderiv ℝ (trans ch ch') y) := by
    rw [hev.fderiv_eq, fderiv_comp y hu' hτ]
  have hX' : X ∈ horSpace (N (ch'.φ x)) := by rwa [hφx]
  have hlu : fderiv ℝ (trans ch ch') y (lift ch y X) = lift ch' x X := by
    have hsurj : Function.Surjective (fderiv ℝ (trans ch ch') y) := by
      have hi := injective_fderiv_trans hE hinj' hy
      exact (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E))).mp hi
    obtain ⟨u, hu⟩ := hsurj (lift ch' x X)
    have : lift ch y X = u := by
      apply lift_eq_of_fderiv hy.1
      rw [fderiv_eq_comp_trans hE hinj' hy, ContinuousLinearMap.comp_apply, hu,
        fderiv_lift hE hN' hx hX', hφx]
    rw [this, hu]
  simp only [uDer]
  rw [hD, ContinuousLinearMap.comp_apply, hlu]

/-- `Zu` does not depend on the chart. -/
lemma ZuC_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN' : ChartNormal ch' N) (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch')
    (hreg : (N (ch.φ y)).1 ≠ 0) : ZuC ch N y = ZuC ch' N (trans ch ch' y) := by
  have hφx : ch'.φ (trans ch ch' y) = ch.φ y := φ_trans hy
  have hν : nuC ch' N (trans ch ch' y) = nuC ch N y := by simp [nuC, hφx]
  simp only [ZuC]
  rw [hν]
  exact uDer_lift_trans hE hN' hinj' hy hreg (nuC_mem (ch := ch) y)

lemma FC_trans {y : E} (hy : y ∈ overlap ch ch') : FC ch N y = FC ch' N (trans ch ch' y) := by
  simp [FC, tiltC, φ_trans hy]

end Trans

/-! ### Integrals: finiteness and the flux identity -/

omit [FiniteDimensional ℂ V] in
lemma continuousOn_divB_of_contDiffOn [FiniteDimensional ℝ E]
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E) {U : Set E} (hU : IsOpen U) {A : E → E}
    (hA : ContDiffOn ℝ 1 A U) : ContinuousOn (divB b A) U := by
  have hD : ContinuousOn (fderiv ℝ A) U := hA.continuousOn_fderiv_of_isOpen hU le_rfl
  unfold divB
  exact continuousOn_finsetSum _ fun k _ =>
    (b.coord k).toContinuousLinearMap.continuous.comp_continuousOn
      (hD.clm_apply continuousOn_const)

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

/-- `∫_Σ f dσ_H = Σ_i ∫ χ_i (ρ_i f_i)` with the density `ρ_i` and the measure taken in `σ.cbasis`. -/
lemma integral_eq_cbasis' (h : Module.finrank ℝ E = 𝔪) (f : ι → E → ℝ) :
    σ.integral N f = ∑ i ∈ σ.s, ∫ y in (c i).U,
      σ.χ i ((c i).φ y) * (sigmaHDensity (c i) N (σ.cbasis h) y * f i y) ∂(σ.cbasis h).addHaar := by
  have hμ : σ.basis.addHaar = (σ.cbasis h).addHaar := by
    rw [cbasis, Module.Basis.addHaar_reindex]
  have hs : ∀ i y, sigmaHDensity (c i) N (σ.cbasis h) y = sigmaHDensity (c i) N σ.basis y :=
    fun i y => sigmaHDensity_reindex (c i) N σ.basis (finCongr h) y
  simp only [HPerimeterData.integral, weight, hμ, hs, mul_assoc]

/-- A weighted density is integrable if, off the (null) characteristic set, `σ_H`-density times it
agrees with a function continuous on the chart. -/
lemma integrableOn_weight_mul (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) {i : ι} (hi : i ∈ σ.s) {f g : E → ℝ}
    (hg : ContinuousOn g (c i).U)
    (hfg : ∀ y ∈ (c i).U, (N ((c i).φ y)).1 ≠ 0 →
      sigmaHDensity (c i) N (σ.cbasis h) y * f y = g y) :
    IntegrableOn (fun y => σ.weight N i y * f y) (c i).U σ.basis.addHaar := by
  set b := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  have hμ : σ.basis.addHaar = b.addHaar := (Module.Basis.addHaar_reindex _ _).symm
  rw [hμ]
  have h1 := σ.isChartPartition.integrableOn (μ := b.addHaar) hi (F := g)
    (fun K hK hKU => (hg.mono hKU).integrableOn_compact hK) (fun _ => 1) continuous_const
  refine h1.congr_fun_ae ?_
  have hnull := addHaar_charSet_eq_zero hV hE (hN.chart i) b.addHaar
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hnull),
    ae_restrict_mem (c i).isOpen.measurableSet] with y hy hyU
  have hreg : (N ((c i).φ y)).1 ≠ 0 := fun h0 => hy ⟨hyU, h0⟩
  rw [one_mul, ← hfg y hyU hreg, weight, ← sigmaHDensity_reindex (c i) N σ.basis (finCongr h),
    mul_assoc]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
lemma sigmaHDensity_eq_abs (hN : IsUnitNormal S c N) (b : Module.Basis (Fin 𝔪) ℝ E) {i : ι}
    {y : E} (hy : y ∈ (c i).U) :
    sigmaHDensity (c i) N b y = ‖(N ((c i).φ y)).1‖ * |chartDet (c i) N b y| := by
  rw [sigmaHDensity, ← chartDet_sq (hN.chart i) b hy, Real.sqrt_sq_eq_abs]

omit [MeasurableSpace E] [BorelSpace E] in
lemma tan_tiltC (hN : IsUnitNormal S c N) {i : ι} {y : E} (hy : y ∈ (c i).U) :
    Real.tan (tiltC (c i) N y) = (N ((c i).φ y)).2 / ‖(N ((c i).φ y)).1‖ := by
  have hu := hN.unit _ ((c i).mapsTo hy)
  rw [tiltC, tiltOf, Real.tan_arcsin,
    show 1 - (N ((c i).φ y)).2 ^ 2 = ‖(N ((c i).φ y)).1‖ ^ 2 by linarith,
    Real.sqrt_sq (norm_nonneg _)]

/-- The chart density `|c| u N_T` (`= σ_H-density · (F − 1)` off the characteristic set). -/
def uNTDens (b : Module.Basis (Fin 𝔪) ℝ E) (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (y : E) : ℝ :=
  |chartDet ch N b y| * (tiltC ch N y * (N (ch.φ y)).2)

omit [MeasurableSpace E] [BorelSpace E] in
lemma continuousOn_uNTDens (hN : IsUnitNormal S c N) (b : Module.Basis (Fin 𝔪) ℝ E) (i : ι) :
    ContinuousOn (uNTDens b (c i) N) (c i).U :=
  ((continuousOn_chartDet (hN.chart i) b).abs).mul
    ((continuousOn_tiltC (hN.chart i)).mul (hN.contDiff i).continuousOn.snd)

omit [MeasurableSpace E] [BorelSpace E] in
lemma sigmaH_F_sub_one (hN : IsUnitNormal S c N) (b : Module.Basis (Fin 𝔪) ℝ E) {i : ι} {y : E}
    (hy : y ∈ (c i).U) (hreg : (N ((c i).φ y)).1 ≠ 0) :
    sigmaHDensity (c i) N b y * (FC (c i) N y - 1) = uNTDens b (c i) N y := by
  have hpos : 0 < ‖(N ((c i).φ y)).1‖ := norm_pos_iff.mpr hreg
  rw [sigmaHDensity_eq_abs hN b hy, FC, tan_tiltC hN hy, uNTDens]
  field_simp
  ring

/-- **CKL-RIG Lemma 3.4, finiteness**: `P₀(Σ) < ∞`. -/
theorem integrable_one (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) : σ.Integrable N fun _ _ => 1 := fun i hi =>
  σ.integrableOn_weight_mul hV h hN hi (continuousOn_sigmaHDensity (hN.chart i) _)
    fun y _ _ => mul_one _

/-- **CKL-RIG Lemma 3.4, finiteness**: `I_F = ∫_Σ F dσ_H < ∞` (`F cos u` is bounded). -/
theorem integrable_F (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) : σ.Integrable N fun i y => FC (c i) N y := fun i hi =>
  σ.integrableOn_weight_mul hV h hN hi ((continuousOn_sigmaHDensity (hN.chart i) (σ.cbasis h)).add
    (continuousOn_uNTDens hN (σ.cbasis h) i)) fun y hy hreg => by
      simp only [Pi.add_apply]
      rw [← sigmaH_F_sub_one hN _ hy hreg]; ring

/-- **CKL-RIG Lemma 3.4, finiteness**: `β = ∫_Σ (Zu + 1) dσ_H < ∞` (the source: `cos u (Zu + 1)` is
bounded and continuous, being `div_Σ Y − 2n cos u (F − 1) + cos u`). -/
theorem integrable_beta (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) : σ.Integrable N fun i y => ZuC (c i) N y + 1 := fun i hi => by
  set b := σ.cbasis h
  refine σ.integrableOn_weight_mul hV h hN hi
    ((((continuousOn_divB_of_contDiffOn b (c i).isOpen (contDiffOn_fluxVec b (hN.chart i))).sub
      ((continuousOn_uNTDens hN b i).const_smul (2 * (Module.finrank ℂ V : ℝ)))).add
      (continuousOn_sigmaHDensity (hN.chart i) b))) fun y hy hreg => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [divB_fluxVec b (hN.chart i) hy hreg, ← sigmaH_F_sub_one hN b hy hreg]
  ring

/-- **CKL-RIG Proposition 4.4** (CKL-RIG Lemma 3.4): `2n I_F = (2n+1) P₀(Σ) − β`, for every `n ≥ 1`, on a
compact atlas hypersurface with `C¹` unit normal. -/
theorem flux_identity (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) :
    2 * (Module.finrank ℂ V : ℝ) * σ.IF N =
      (2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N - σ.beta N := by
  classical
  set b := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis b
  set μ := b.addHaar
  set n : ℝ := (Module.finrank ℂ V : ℝ)
  obtain ⟨ρ, hρ⟩ := σ.exists_smoothChartPartition
  have hinj : ∀ i ∈ σ.s, InjOn (c i).φ (c i).U := σ.injOn
  -- the density `k = Zu + 2n(F − 1)` integrates to zero
  set k : ι → E → ℝ := fun i y => ZuC (c i) N y + 2 * n * (FC (c i) N y - 1)
  set Fd : ι → E → ℝ := fun i y => sigmaHDensity (c i) N b y * k i y
  set Dv : ι → E → ℝ := fun i y => divB b (fluxVec b (c i) N) y
  have hDvc : ∀ i, ContinuousOn (Dv i) (c i).U := fun i =>
    continuousOn_divB_of_contDiffOn b (c i).isOpen (contDiffOn_fluxVec b (hN.chart i))
  have hFD : ∀ i, ∀ y ∈ (c i).U, (N ((c i).φ y)).1 ≠ 0 → Fd i y = Dv i y := fun i y hy hreg =>
    (divB_fluxVec b (hN.chart i) hy hreg).symm
  have hae : ∀ i, Fd i =ᵐ[μ.restrict (c i).U] Dv i := by
    intro i
    have hnull := addHaar_charSet_eq_zero hV hE (hN.chart i) μ
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hnull),
      ae_restrict_mem (c i).isOpen.measurableSet] with y hy hyU
    exact hFD i y hyU fun h0 => hy ⟨hyU, h0⟩
  have hFloc : ∀ i ∈ σ.s, ∀ K, IsCompact K → K ⊆ (c i).U → IntegrableOn (Fd i) K μ := by
    intro i _ K hK hKU
    refine ((hDvc i).mono hKU).integrableOn_compact hK |>.congr_fun_ae ?_
    exact ((hae i).filter_mono (ae_mono (Measure.restrict_mono hKU le_rfl))).symm
  have hFtrans : ∀ i ∈ σ.s, ∀ j ∈ σ.s, ∀ y ∈ overlap (c i) (c j),
      Fd i y = |LinearMap.det (fderiv ℝ (trans (c i) (c j)) y : E →ₗ[ℝ] E)| *
        Fd j (trans (c i) (c j) y) := by
    intro i _ j hj y hy
    have hφx := φ_trans hy
    simp only [Fd, sigmaHDensity_eq_abs hN b hy.1, sigmaHDensity_eq_abs hN b (trans_mem hy),
      abs_chartDet_trans b N hE (hinj j hj) hy, hφx]
    by_cases hreg : (N ((c i).φ y)).1 = 0
    · simp [hreg]
    · simp only [k, ZuC_trans hE (hN.chart j) (hinj j hj) hy hreg, FC_trans hy]
      ring
  -- Stokes
  have hdiv : ∑ j ∈ σ.s, ∫ y in (c j).U, ρ j ((c j).φ y) * Dv j y ∂μ = 0 := by
    have h1 : ∀ j ∈ σ.s, ∫ y in (c j).U, ρ j ((c j).φ y) * Dv j y ∂μ =
        -∫ y in (c j).U, fderiv ℝ (fun y => ρ j ((c j).φ y)) y (fluxVec b (c j) N y) ∂μ := by
      intro j hj
      obtain ⟨K, hK, hKU, hK0⟩ := hρ.compact j hj
      exact integral_mul_divB b μ (c j).isOpen hK hKU
        ((hρ.smooth j).comp_contDiffOn ((c j).contDiff.of_le (by norm_num))) hK0
        (contDiffOn_fluxVec b (hN.chart j))
    rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, neg_eq_zero]
    exact sum_integral_fderiv_partition_eq_zero hE μ b N hρ hinj
      (fun i _ => (contDiffOn_fluxVec b (hN.chart i)).continuousOn)
      (fun p => tiltOf (N p) • hor p (I • (N p).1))
      fun i _ y hy => fderiv_fluxVec b (hN.chart i) hy
  have hk0 : σ.integral N k = 0 := by
    rw [σ.integral_eq_cbasis' h]
    calc ∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * Fd i y ∂μ
        = ∑ j ∈ σ.s, ∫ y in (c j).U, ρ j ((c j).φ y) * Fd j y ∂μ :=
          integral_partition_eq hE μ σ.isChartPartition hρ.toIsChartPartition hinj hFtrans hFloc
      _ = ∑ j ∈ σ.s, ∫ y in (c j).U, ρ j ((c j).φ y) * Dv j y ∂μ := by
          refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
          filter_upwards [hae j] with y hy
          rw [hy]
      _ = 0 := hdiv
  -- linearity
  have hlin := σ.integral_lincomb (f := fun i y => FC (c i) N y) (g := fun _ _ => 1)
    (h := fun i y => ZuC (c i) N y + 1) (k := k) (2 * n) (-(2 * n + 1)) 1
    (σ.integrable_F hV h hN) (σ.integrable_one hV h hN) (σ.integrable_beta hV h hN)
    fun i _ y _ _ => by simp only [k]; ring
  rw [hk0] at hlin
  simp only [IF, P0, beta]
  linarith

end HPerimeterData

end PansuC2
