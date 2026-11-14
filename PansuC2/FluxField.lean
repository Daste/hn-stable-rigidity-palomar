/-
The horizontal frame fields along a chart and the flux field `xiVec` with its divergence (setting of
the flux identity, CKL-RIG Lemma 3.4).
-/
module

public import PansuC2.ChartHorizontal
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
