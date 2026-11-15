/-
The horizontal mean curvature `H₀` in a chart through the cofactor densities (input to
CKL-JS Proposition 2.7).

Pointwise linear algebra at a point `p = φ(y)` of a chart: `D = Dφ_y` (injective, range `ker g₁(N, ·)`),
`n₀` with `g₁(N, n₀) = 1`, `π x = x − g₁(N, x) n₀` the projection onto the tangent space along `n₀`,
and for a linear map `L : E → V × ℝ` the endomorphism `T_L = D⁻¹ ∘ π ∘ L` (`projT`).

* `sum_detCol_update_n0`: `Σ_k det[L b_k, ∂φ, n₀ (slot k)] = −det[n₀, ∂φ] tr T_L`.
* `detCol_tan`: for `L v = hor(p, L_g v) + (0, −⟨J(Dv)_z, g⟩)` (the derivative of `z ↦ hor(φ(z), g(z))`),
  `−det[(0, −⟨J(Dv)_z, g⟩), ∂φ] + Σ_k det[L b_k, ∂φ, Dv (slot k)] = det[hor(p, L_g v), ∂φ]`.
* `trace_projT_eq`: for `L` the derivative of `z ↦ hor(φ(z), ν_H(z))`, `tr T_L = Σ_a ⟨∇_{E_a}ν_H, E_a⟩`
  (the frame sum defining `H₀`).

The definitions and first lemmas are in `ChartHorizontal.lean`.
-/
module

public import PansuC2.ChartDivergence
public import PansuC2.ChartForms
public import PansuC2.ChartPartition
public import PansuC2.Frames
public import PansuC2.SublevelChart
public import PansuC2.VolumeVariation
public import PansuC2.ChartHorizontal

@[expose] public section
open Complex Filter Topology Set MeasureTheory
open scoped ContDiff
open Matrix (vecCons)
noncomputable section
namespace PansuC2
open Heis
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
attribute [local instance] InnerProductSpace.complexToReal
local notation "𝔪" => Module.finrank ℝ V
variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
section Chart
variable {S : Set (V × ℝ)} {ch : C2Chart E S} {N : V × ℝ → V × ℝ}


variable (ch) in
/-- `z ↦ hor(φ(z), ν_H(z))`. -/
def nuHor (N : V × ℝ → V × ℝ) (z : E) : V × ℝ := hor (ch.φ z) (nuC ch N z)

omit [FiniteDimensional ℝ E] in
lemma gdens0_eq_cofG {y : E} (hy : y ∈ ch.U) : gdens0 ch b y = cofG b ch.φ y := by
  have := cofG_affFam' (W := (0 : V × ℝ → V × ℝ)) b hy
    (by simpa using differentiableAt_const (0 : V × ℝ)) 0
  simpa using this.symm

lemma gdens0_chart (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) :
    gdens0 ch b y = -(chartDet ch N b y) • (N (ch.φ y)).1 := by
  rw [gdens0_eq_cofG b hy, cofG_chart hN b hy]

lemma ghat_eq (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    ghat b ch y = -(orientC ch N b y) • nuC ch N y := by
  have hcd := chartDet_ne_zero hN b hy
  have hn : ‖(N (ch.φ y)).1‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  rw [ghat, gdens0_chart b hN hy, nuC, nuOf_eq_smul, norm_smul, norm_neg, Real.norm_eq_abs,
    smul_smul, smul_smul, orientC]
  congr 1
  have ha : |chartDet ch N b y| ≠ 0 := abs_ne_zero.mpr hcd
  have hs : (SignType.sign (chartDet ch N b y) : ℝ) = chartDet ch N b y / |chartDet ch N b y| :=
    eq_div_of_mul_eq ha (sign_mul_abs _)
  rw [hs]
  field_simp

lemma eventually_reg (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    ∀ᶠ z in 𝓝 y, z ∈ ch.U ∧ (N (ch.φ z)).1 ≠ 0 := by
  have hc : ContinuousAt (fun z => (N (ch.φ z)).1) y :=
    (hN.contDiff.continuousOn.continuousAt (ch.isOpen.mem_nhds hy)).fst
  filter_upwards [ch.isOpen.mem_nhds hy, hc.eventually_ne hreg] with z hz hz'
  exact ⟨hz, hz'⟩

lemma ghat_eventually (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) :
    ghat b ch =ᶠ[𝓝 y] fun z => -(orientC ch N b y) • nuC ch N z := by
  filter_upwards [eventually_reg hN hy hreg, orientC_eventually_eq b hN hy] with z hz hzo
  rw [ghat_eq b hN hz.1 hz.2, hzo]

lemma aFun_eventually (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) :
    aFun b ch =ᶠ[𝓝 y] fun z => -(orientC ch N b y) • nuHor ch N z := by
  filter_upwards [ghat_eventually b hN hy hreg] with z hz
  rw [aFun, hz, nuHor, hor_smul]

lemma nuC_norm_eventually (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : ∀ᶠ z in 𝓝 y, ‖nuC ch N z‖ = 1 := by
  filter_upwards [eventually_reg hN hy hreg] with z hz
  exact norm_nuOf hz.2

lemma differentiableAt_nuHor (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : DifferentiableAt ℝ (nuHor ch N) y :=
  differentiableAt_hor_comp
    ((ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num))
    ((contDiffAt_nuC hN hy hreg).differentiableAt (by norm_num))

lemma differentiableAt_aFun (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : DifferentiableAt ℝ (aFun b ch) y := by
  have h := (differentiableAt_nuHor hN hy hreg).const_smul (-(orientC ch N b y))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [aFun_eventually b hN hy hreg] with z hz
  rw [hz]; rfl

lemma fderiv_aFun (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    fderiv ℝ (aFun b ch) y = -(orientC ch N b y) • fderiv ℝ (nuHor ch N) y := by
  rw [(aFun_eventually b hN hy hreg).fderiv_eq,
    fderiv_fun_const_smul (differentiableAt_nuHor hN hy hreg)]

/-- **The normal-variation identity in a chart** (the pointwise core of the first variation): at a
noncharacteristic point, for every coordinate vector `w`,
`−det[horD(w, Ĝ), ∂φ] + Σ_k det[∂_k a, ∂φ, w (slot k)] = |c| H₀ g₁(N, w)`, `a = hor(φ, Ĝ)`. -/
theorem R_eq (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N) {y : E}
    (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) (w : V × ℝ) :
    -detCol (colsD b ch.φ y) (horD w (ghat b ch y)) +
        ∑ k, detCol (Function.update (colsD b ch.φ y) k w) (fderiv ℝ (aFun b ch) y (b k)) =
      |chartDet ch N b y| * H0C ch N y * g1pair (ofProd (ch.φ y)) (N (ch.φ y)) w := by
  set p := ch.φ y
  set M := N p
  set ε := orientC ch N b y
  set cd := chartDet ch N b y
  have hM : ‖M.1‖ ^ 2 + M.2 ^ 2 = 1 := hN.unit p (ch.mapsTo hy)
  set D : E →ₗ[ℝ] V × ℝ := (fderiv ℝ ch.φ y : E →ₗ[ℝ] V × ℝ)
  have hinj : Function.Injective D := ch.immersion y hy
  have hr : LinearMap.range D = LinearMap.ker (g1Lin p M) := range_fderiv_eq_ker hE hN hy
  have hn : g1Lin p M (ofFrameC p M) = 1 := g1Lin_ofFrameC hM
  have hφd : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hνd : DifferentiableAt ℝ (nuC ch N) y :=
    (contDiffAt_nuC hN hy hreg).differentiableAt (by norm_num)
  set Lν : E →ₗ[ℝ] V := (fderiv ℝ (nuC ch N) y : E →ₗ[ℝ] V)
  set Lnu : E →ₗ[ℝ] V × ℝ := (fderiv ℝ (nuHor ch N) y : E →ₗ[ℝ] V × ℝ)
  have hLnu : ∀ v, Lnu v = hor p (Lν v) + horD (D v) (nuOf M) := fun v =>
    fderiv_hor_comp hφd hνd v
  have hunit : ∀ v, rip (nuOf M) (Lν v) = 0 := fun v =>
    rip_fderiv_eq_zero hνd (nuC_norm_eventually hN hy hreg) v
  set La : E →ₗ[ℝ] V × ℝ := (fderiv ℝ (aFun b ch) y : E →ₗ[ℝ] V × ℝ)
  have hLa : La = (-ε) • Lnu := by
    simp only [La, Lnu, fderiv_aFun b hN hy hreg, ε]; rfl
  have hg : ghat b ch y = (-ε) • nuOf M := ghat_eq b hN hy hreg
  have hMν : M.1 = ‖M.1‖ • nuOf M := by
    rw [nuOf_eq_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]
  set Rf : V × ℝ → ℝ := fun w => -detCol (colsD b ch.φ y) (horD w (ghat b ch y)) +
    ∑ k, detCol (Function.update (colsD b ch.φ y) k w) (La (b k))
  have hRlin : ∀ x x' (r : ℝ), Rf (x + r • x') = Rf x + r * Rf x' := by
    intro x x' r
    simp only [Rf, horD_add, horD_smul, map_add, map_smul, detCol_update_add, detCol_update_smul,
      Finset.sum_add_distrib, smul_eq_mul]
    simp only [← Finset.mul_sum]
    ring
  -- tangential part
  have hRtan : ∀ v, Rf (D v) = 0 := by
    intro v
    have hL : ∀ v', La v' = hor p (((-ε) • Lν) v') + horD (D v') (ghat b ch y) := by
      intro v'
      rw [hLa, LinearMap.smul_apply, hLnu, LinearMap.smul_apply, smul_add, hor_smul, hg,
        horD_smul_right]
    have := detCol_tan b D p (ghat b ch y) ((-ε) • Lν) La hL v
    have hdc : ∀ a, detCol (fun j => D (b j)) a = g1Lin p M a * cd := fun a =>
      detCol_chart hN b hy a
    simp only [Rf]
    rw [show colsD b ch.φ y = fun j => D (b j) from rfl, this, hdc, g1Lin_apply,
      g1pair_hor, hMν, rip_rsmul_left, LinearMap.smul_apply, rip_rsmul_right, hunit]
    ring
  -- normal part
  have hRn0 : Rf (ofFrameC p M) = |cd| * H0C ch N y := by
    have hD0 : horD (ofFrameC p M) (ghat b ch y) = 0 := by
      rw [hg]
      ext
      · simp [horD]
      · simp only [horD, ofFrameC, Prod.snd_zero, neg_eq_zero]
        rw [hMν, smul_comm, rip_rsmul_left, rip_rsmul_right, rip_I_self]; ring
    have htr : LinearMap.trace ℝ E (projT D hinj (g1Lin p M) (ofFrameC p M) hr hn Lnu) =
        H0C ch N y := by
      rw [trace_projT_eq p M hM hreg D hinj hr hn Lν hunit Lnu hLnu]
      rfl
    simp only [Rf]
    rw [hD0, map_zero, neg_zero, zero_add, show colsD b ch.φ y = fun j => D (b j) from rfl,
      sum_detCol_update_n0 b D hinj (g1Lin p M) (ofFrameC p M) hr hn La, hLa, projT_smul,
      map_smul, htr, smul_eq_mul]
    have hcd : detCol (fun j => D (b j)) (ofFrameC p M) = cd := rfl
    rw [hcd, ← sign_mul_self cd]
    simp only [ε, orientC, cd]
    ring
  -- decomposition `w = D v + g₁(N, w) n₀`
  set lam := g1Lin p M w
  have hmem : w - lam • ofFrameC p M ∈ LinearMap.ker (g1Lin p M) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, hn, smul_eq_mul, mul_one, sub_self]
  rw [← hr] at hmem
  obtain ⟨v, hv⟩ := hmem
  have hw : w = D v + lam • ofFrameC p M := by rw [hv]; abel
  have : Rf w = |cd| * H0C ch N y * lam := by
    rw [hw, hRlin, hRtan, hRn0]; ring
  exact this

/-- `coordMat` as an element of the normed space `Fin (2n+1) → Fin (2n+1) → ℝ`. -/
def cm (u : Fin (𝔪 + 1) → V × ℝ) : Fin (𝔪 + 1) → Fin (𝔪 + 1) → ℝ := fun r c => coordMat u r c

/-- `D det(coordMat u)[coordMat u'] = Σ_c det(u with u_c ← u'_c)`. -/
lemma fderiv_detP_cm (u u' : Fin (𝔪 + 1) → V × ℝ) :
    fderiv ℝ detP (cm u) (cm u') = ∑ c, detΩ (Function.update u c (u' c)) := by
  have hlin : HasDerivAt (fun s : ℝ => cm u + s • cm u') (cm u') 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (cm u')).const_add (cm u)
  have h1 : HasDerivAt (fun s : ℝ => detP (cm u + s • cm u'))
      (fderiv ℝ detP (cm u) (cm u')) 0 := by
    have hd := ((contDiff_detP (k := 𝔪 + 1) (n := 1)).differentiable (by norm_num)
      (cm u)).hasFDerivAt
    have hd' : HasFDerivAt detP (fderiv ℝ detP (cm u)) (cm u + (0 : ℝ) • cm u') := by
      simpa using hd
    exact hd'.comp_hasDerivAt (0 : ℝ) hlin
  set U : ℝ → Fin (𝔪 + 1) → V × ℝ := fun s c => u c + s • u' c
  set U' : Fin (𝔪 + 1) → ℝ →L[ℝ] V × ℝ := fun c => (ContinuousLinearMap.id ℝ ℝ).smulRight (u' c)
  have hU : ∀ c, HasFDerivAt (fun s => U s c) (U' c) 0 := fun c =>
    ((hasFDerivAt_id (0 : ℝ)).smul_const (u' c)).const_add (u c)
  have h2 := (hasFDerivAt_detΩ_comp (E := ℝ) hU).hasDerivAt
  rw [hasFDerivAt_detΩ_comp_apply] at h2
  have hfun : (fun s : ℝ => detP (cm u + s • cm u')) = fun s => detΩ (U s) := by
    funext s
    rw [detΩ_apply, detP]
    congr 1
    ext r c
    simp only [Matrix.of_apply, cm, Pi.add_apply, Pi.smul_apply, coordMat_apply', U, map_add,
      map_smul, smul_eq_mul]
  rw [hfun] at h1
  rw [h1.unique h2]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [U, U']

/-- `δp[W] = −det[horD(W, Ĝ), ∂φ] − Σ_k det[a, ∂φ, ∂_k(W∘φ) (slot k)]`. -/
lemma pdot_eq_detCol (W : V × ℝ → V × ℝ) (y : E) :
    pdot ch b W y = -detCol (colsD b ch.φ y) (horD (W (ch.φ y)) (ghat b ch y)) -
      ∑ k, detCol (Function.update (colsD b ch.φ y) k (fderiv ℝ (W ∘ ch.φ) y (b k)))
        (aFun b ch y) := by
  set cols := colsD b ch.φ y
  set dW : Fin 𝔪 → V × ℝ := fun j => fderiv ℝ (W ∘ ch.φ) y (b j)
  set G0 := gdens0 ch b y
  set g := ghat b ch y
  have hF : ∀ a, fderiv ℝ detP (gA ch b a y) (gB ch W b a y) =
      detCol cols (horD (W (ch.φ y)) (eV a)) +
        ∑ k, detCol (Function.update cols k (dW k)) (hor (ch.φ y) (eV a)) := by
    intro a
    have h1 : gA ch b a y = cm (vecCons (hor (ch.φ y) (eV a)) cols) := rfl
    have h2 : gB ch W b a y = cm (vecCons (horD (W (ch.φ y)) (eV a)) dW) := rfl
    rw [h1, h2, fderiv_detP_cm, Fin.sum_univ_succ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, vecCons_update_zero, ← vecCons_update,
      ← detCol_eq_detΩ]
  have hrep : ∀ x : V, x = ∑ a, rip x (eV a) • (eV a : V) := by
    intro x
    conv_lhs => rw [← (eV (V := V)).sum_repr' x]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← rip_eq_real_inner, rip_comm]
  have hhorD : horD (W (ch.φ y)) g = ∑ a, rip g (eV a) • horD (W (ch.φ y)) (eV a) := by
    conv_lhs => rw [hrep g]
    ext
    · simp [horD, Prod.fst_sum]
    · simp only [horD, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, rip_sum_right, rip_rsmul_right,
        Finset.mul_sum, ← Finset.sum_neg_distrib, mul_neg]
  have hhor : hor (ch.φ y) g = ∑ a, rip g (eV a) • hor (ch.φ y) (eV a) := by
    conv_lhs => rw [hrep g]
    ext
    · simp [hor, Prod.fst_sum]
    · simp only [hor, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, rip_sum_right, rip_rsmul_right,
        Finset.mul_sum, ← Finset.sum_neg_distrib, mul_neg]
  have hpdot : pdot ch b W y = -∑ a, rip g (eV a) * fderiv ℝ detP (gA ch b a y) (gB ch W b a y) := by
    rw [pdot, gdot, rip_sum_right, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [rip_rsmul_right]
    simp only [g, ghat, rip_rsmul_left]
    ring
  rw [hpdot]
  simp only [hF, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a k => rip g (eV a) * detCol (Function.update cols k (dW k))
    (hor (ch.φ y) (eV a)))]
  have e1 : ∑ a, rip g (eV a) * detCol cols (horD (W (ch.φ y)) (eV a)) =
      detCol cols (horD (W (ch.φ y)) g) := by
    rw [hhorD, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
  have e2 : ∀ k, ∑ a, rip g (eV a) * detCol (Function.update cols k (dW k)) (hor (ch.φ y) (eV a)) =
      detCol (Function.update cols k (dW k)) (aFun b ch y) := by
    intro k
    rw [aFun, hhor, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
  rw [e1, Finset.sum_congr rfl fun k _ => e2 k]
  ring

/-- **First-variation identity in a chart**: at a noncharacteristic point, for a field with `W∘φ`
differentiable, `δp[W] − div A = |c| H₀ g₁(N, W)`, `A = pVec W`. -/
theorem pdot_sub_divB_pVec (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0)
    {W : V × ℝ → V × ℝ} (hWφ : DifferentiableAt ℝ (W ∘ ch.φ) y) :
    pdot ch b W y - divB b (pVec b ch W) y =
      |chartDet ch N b y| * H0C ch N y * g1pair (ofProd (ch.φ y)) (N (ch.φ y)) (W (ch.φ y)) := by
  have hφ : ContDiffAt ℝ 2 ch.φ y := ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  have hcd : DifferentiableAt ℝ (colVec b (aFun b ch) (W ∘ ch.φ) ch.φ) y := by
    unfold colVec
    simp only [detCol_eq_detΩ, ← detΩc_apply]
    refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.smul_const ?_ _
    refine ((detΩc (V := V)).hasFDerivAt _).differentiableAt.comp y
      (differentiableAt_pi.mpr fun c => ?_)
    cases c using Fin.cases with
    | zero => simpa using differentiableAt_aFun b hN hy hreg
    | succ l =>
      simp only [Matrix.cons_val_succ]
      by_cases hl : l = k
      · subst hl; simp only [Function.update_self]; exact hWφ
      · simp only [Function.update_of_ne hl]
        exact ((contDiffOn_colsD_apply ch.isOpen ch.contDiff l).contDiffAt
          (ch.isOpen.mem_nhds hy)).differentiableAt one_ne_zero
  have hdiv : divB b (pVec b ch W) y = -divB b (colVec b (aFun b ch) (W ∘ ch.φ) ch.φ) y := by
    have : pVec b ch W = fun z => -colVec b (aFun b ch) (W ∘ ch.φ) ch.φ z := rfl
    simp only [divB, this, fderiv_fun_neg, neg_apply, map_neg,
      Finset.sum_neg_distrib]
  rw [hdiv, divB_colVec hφ (differentiableAt_aFun b hN hy hreg) hWφ, pdot_eq_detCol]
  have hR := R_eq b hE hN hy hreg (W (ch.φ y))
  simp only [Function.comp_apply] at hR ⊢
  linarith

lemma horD_ofFrameC_ghat (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) :
    horD (ofFrameC (ch.φ y) (N (ch.φ y))) (ghat b ch y) = 0 := by
  have hMν : (N (ch.φ y)).1 = ‖(N (ch.φ y)).1‖ • nuOf (N (ch.φ y)) := by
    rw [nuOf_eq_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]
  rw [ghat_eq b hN hy hreg]
  ext
  · simp [horD]
  · simp only [horD, ofFrameC, Prod.snd_zero, neg_eq_zero, nuC]
    rw [hMν, smul_comm, rip_rsmul_left, rip_rsmul_right, rip_I_self]; ring

/-- **`H₀` through the cofactor densities**: at a noncharacteristic point,
`H₀ = Σ_k det[∂_k a, ∂φ, n₀ (slot k)] / |c|` (a formula continuous on `Σ_reg`). -/
lemma H0C_eq_formula (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    H0C ch N y = (∑ k, detCol (Function.update (colsD b ch.φ y) k
      (ofFrameC (ch.φ y) (N (ch.φ y)))) (fderiv ℝ (aFun b ch) y (b k))) / |chartDet ch N b y| := by
  have hR := R_eq b hE hN hy hreg (ofFrameC (ch.φ y) (N (ch.φ y)))
  rw [horD_ofFrameC_ghat b hN hy hreg, map_zero, neg_zero, zero_add] at hR
  have hn := g1Lin_ofFrameC (p := ch.φ y) (hN.unit _ (ch.mapsTo hy))
  rw [g1Lin_apply] at hn
  rw [hR, hn, mul_one]
  have : |chartDet ch N b y| ≠ 0 := abs_ne_zero.mpr (chartDet_ne_zero hN b hy)
  field_simp

/-! ### Continuity and size of `H₀` on `Σ_reg` -/

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
/-- `‖D(f/|f|)‖ ≤ 2‖Df‖/|f|`. -/
lemma normalize_fderiv_le {f : E → V} {y : E} (hf : DifferentiableAt ℝ f y) (h0 : f y ≠ 0) :
    DifferentiableAt ℝ (fun z => ‖f z‖⁻¹ • f z) y ∧
      ‖fderiv ℝ (fun z => ‖f z‖⁻¹ • f z) y‖ ≤ 2 * ‖fderiv ℝ f y‖ / ‖f y‖ := by
  have hnd : DifferentiableAt ℝ (norm : V → ℝ) (f y) :=
    (contDiffAt_norm ℝ h0 (n := 1)).differentiableAt one_ne_zero
  set n' := (fderiv ℝ (norm : V → ℝ) (f y)).comp (fderiv ℝ f y)
  have hn : HasFDerivAt (fun z => ‖f z‖) n' y := hnd.hasFDerivAt.comp y hf.hasFDerivAt
  have hnb : ‖n'‖ ≤ ‖fderiv ℝ f y‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := f y) (lipschitzWith_one_norm (E := V))
    simp only [NNReal.coe_one] at this
    exact mul_le_of_le_one_left (norm_nonneg _) this
  have hny : ‖f y‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hpos : 0 < ‖f y‖ := norm_pos_iff.mpr h0
  have hi : HasFDerivAt (fun z => ‖f z‖⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(‖f y‖ ^ 2)⁻¹)).comp n') y :=
    (hasFDerivAt_inv hny).comp y hn
  have hs : HasFDerivAt (fun z => ‖f z‖⁻¹ • f z) _ y := hi.smul hf.hasFDerivAt
  refine ⟨hs.differentiableAt, ?_⟩
  rw [hs.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs,
    abs_inv, abs_norm]
  have hc : ‖(ContinuousLinearMap.toSpanSingleton ℝ (-(‖f y‖ ^ 2)⁻¹)).comp n'‖ ≤
      (‖f y‖ ^ 2)⁻¹ * ‖fderiv ℝ f y‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton, norm_neg, norm_inv, norm_pow, Real.norm_eq_abs,
      abs_norm]
    exact mul_le_mul_of_nonneg_left hnb (by positivity)
  calc ‖f y‖⁻¹ * ‖fderiv ℝ f y‖ +
        ‖(ContinuousLinearMap.toSpanSingleton ℝ (-(‖f y‖ ^ 2)⁻¹)).comp n'‖ * ‖f y‖
      ≤ ‖f y‖⁻¹ * ‖fderiv ℝ f y‖ + (‖f y‖ ^ 2)⁻¹ * ‖fderiv ℝ f y‖ * ‖f y‖ := by
        gcongr
    _ = 2 * ‖fderiv ℝ f y‖ / ‖f y‖ := by field_simp; ring

omit [FiniteDimensional ℝ E] in
lemma contDiffAt_gdens0 {y : E} (hy : y ∈ ch.U) : ContDiffAt ℝ 1 (gdens0 ch b) y := by
  have : gdens0 ch b = fun z => ∑ a, (-detP (gA ch b a z)) • (eV a : V) := rfl
  rw [this]
  refine ContDiffAt.sum fun a _ => ?_
  exact ((contDiff_detP.contDiffAt.comp y (contDiffAt_gA ch b a hy)).neg).smul contDiffAt_const

lemma contDiffAt_nuHor (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : ContDiffAt ℝ 1 (nuHor ch N) y := by
  have hν := contDiffAt_nuC hN hy hreg
  have hφ : ContDiffAt ℝ 1 ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).of_le (by norm_num)
  have h1 : ContDiffAt ℝ 1 (fun z => I • (ch.φ z).1) y := hφ.fst.const_smul I
  have h2 := (h1.inner ℝ hν).neg
  have : nuHor ch N = fun z => (nuC ch N z, -inner ℝ (I • (ch.φ z).1) (nuC ch N z)) := by
    funext z; simp [nuHor, hor, rip_eq_real_inner]
  rw [this]
  exact hν.prodMk h2

lemma continuousAt_fderiv_aFun (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : ContinuousAt (fderiv ℝ (aFun b ch)) y := by
  have h1 : ContDiffAt ℝ 1 (fun z => -(orientC ch N b y) • nuHor ch N z) y :=
    (contDiffAt_nuHor hN hy hreg).const_smul _
  have h2 : ContinuousAt (fderiv ℝ (fun z => -(orientC ch N b y) • nuHor ch N z)) y :=
    (h1.fderiv_right (m := 0) le_rfl).continuousAt
  exact h2.congr (aFun_eventually b hN hy hreg).fderiv.symm

lemma isOpen_reg (hN : ChartNormal ch N) : IsOpen {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} :=
  (hN.contDiff.continuousOn.fst).isOpen_inter_preimage ch.isOpen isOpen_ne

lemma continuousAt_ofFrameC (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) :
    ContinuousAt (fun z => ofFrameC (ch.φ z) (N (ch.φ z))) y := by
  have hNφ : ContinuousAt (fun z => N (ch.φ z)) y :=
    hN.contDiff.continuousOn.continuousAt (ch.isOpen.mem_nhds hy)
  have hφ : ContinuousAt ch.φ y := ch.continuousAt hy
  unfold ofFrameC
  refine hNφ.fst.prodMk (hNφ.snd.sub ?_)
  exact Complex.continuous_re.continuousAt.comp ((hφ.fst.const_smul I).inner hNφ.fst)

/-- `H₀` is continuous on `Σ_reg` (in every chart). -/
theorem continuousOn_H0C (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) : ContinuousOn (H0C ch N) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} := by
  intro y hyr
  obtain ⟨hy, hreg⟩ := hyr
  let b : Module.Basis (Fin 𝔪) ℝ E := Module.finBasisOfFinrankEq ℝ E (finrank_E_eq hE)
  set F : E → ℝ := fun z => (∑ k, detCol (Function.update (colsD b ch.φ z) k
      (ofFrameC (ch.φ z) (N (ch.φ z)))) (fderiv ℝ (aFun b ch) z (b k))) / |chartDet ch N b z|
  have hF : ContinuousAt F y := by
    refine ContinuousAt.div (tendsto_finsetSum _ fun k _ => ?_) ?_ ?_
    · simp only [detCol_eq_detΩ]
      refine continuous_detΩ.continuousAt.comp (continuousAt_pi.mpr fun c => ?_)
      cases c using Fin.cases with
      | zero =>
        simpa using (continuousAt_fderiv_aFun b hN hy hreg).clm_apply continuousAt_const
      | succ l =>
        simp only [Matrix.cons_val_succ]
        by_cases hl : l = k
        · subst hl; simpa using continuousAt_ofFrameC hN hy
        · simp only [Function.update_of_ne hl]
          exact ((contDiffOn_colsD_apply ch.isOpen ch.contDiff l).continuousOn).continuousAt
            (ch.isOpen.mem_nhds hy)
    · exact ((continuousOn_chartDet hN b).continuousAt (ch.isOpen.mem_nhds hy)).abs
    · exact abs_ne_zero.mpr (chartDet_ne_zero hN b hy)
  have hev : F =ᶠ[𝓝 y] H0C ch N := by
    filter_upwards [eventually_reg hN hy hreg] with z hz
    exact (H0C_eq_formula b hE hN hz.1 hz.2).symm
  exact (hF.congr hev).continuousWithinAt

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma norm_hor_le (p : V × ℝ) (X : V) : ‖hor p X‖ ≤ (1 + ‖p‖) * ‖X‖ := by
  have h1 : |rip (I • p.1) X| ≤ ‖p‖ * ‖X‖ := by
    refine (abs_rip_le _ _).trans ?_
    rw [norm_smul, norm_I, one_mul]
    exact mul_le_mul_of_nonneg_right (norm_fst_le p) (norm_nonneg _)
  rw [hor, Prod.norm_def, max_le_iff]
  constructor
  · linear_combination mul_nonneg (norm_nonneg p) (norm_nonneg X)
  · rw [Real.norm_eq_abs, abs_neg]; linarith [norm_nonneg X]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
lemma norm_horD_le (u : V × ℝ) (X : V) : ‖horD u X‖ ≤ ‖u‖ * ‖X‖ := by
  rw [horD, Prod.norm_def, max_le_iff, norm_zero, Real.norm_eq_abs, abs_neg]
  refine ⟨by positivity, (abs_rip_le _ _).trans ?_⟩
  rw [norm_smul, norm_I, one_mul]
  exact mul_le_mul_of_nonneg_right (norm_fst_le u) (norm_nonneg _)

omit [FiniteDimensional ℝ E] in
lemma abs_detCol_le (w : Fin 𝔪 → V × ℝ) (a : V × ℝ) :
    |detCol w a| ≤ ‖detΩc (V := V)‖ * (‖a‖ * ∏ j, ‖w j‖) := by
  rw [detCol_eq_detΩ, ← detΩc_apply, ← Real.norm_eq_abs]
  refine ((detΩc (V := V)).le_opNorm _).trans_eq ?_
  rw [Fin.prod_univ_succ]
  simp

omit [FiniteDimensional ℝ E] in
lemma norm_ghat_le (y : E) : ‖ghat b ch y‖ ≤ 1 := by
  rw [ghat, norm_smul, norm_inv, norm_norm]
  by_cases h : ‖gdens0 ch b y‖ = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

/-- **`|H₀| ≤ C(1 + 1/|G|)` on compact parts of charts** (cf. CKL-RIG Lemma 3.5: `|H₀| ≤ C/g`). -/
theorem exists_H0C_bound (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ K, (N (ch.φ y)).1 ≠ 0 →
      |H0C ch N y| ≤ C * (1 + ‖gdens0 ch b y‖⁻¹) := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨0, le_rfl, fun y hy => by simp [hKe] at hy⟩
  have hGc : ContDiffOn ℝ 1 (gdens0 ch b) ch.U := fun y hy =>
    (contDiffAt_gdens0 b hy).contDiffWithinAt
  obtain ⟨Bφ, hBφ0, hBφ⟩ := exists_nonneg_bound hK (ch.contDiff.continuousOn.mono hKU)
  obtain ⟨BD, hBD0, hBD⟩ := exists_nonneg_bound hK
    ((ch.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen (by norm_num)).mono hKU)
  obtain ⟨BG, hBG0, hBG⟩ := exists_nonneg_bound hK
    ((hGc.continuousOn_fderiv_of_isOpen ch.isOpen le_rfl).mono hKU)
  obtain ⟨Bn, hBn0, hBn⟩ := exists_nonneg_bound hK (f := fun z => ofFrameC (ch.φ z) (N (ch.φ z)))
    (fun z hz => (continuousAt_ofFrameC hN (hKU hz)).continuousWithinAt)
  have hcdc : ContinuousOn (fun z => |chartDet ch N b z|) K :=
    ((continuousOn_chartDet hN b).mono hKU).abs
  obtain ⟨y0, hy0, hmin⟩ := hK.exists_isMinOn hKne hcdc
  set c0 := |chartDet ch N b y0|
  have hc0 : 0 < c0 := abs_pos.mpr (chartDet_ne_zero hN b (hKU hy0))
  set Bb : ℝ := ∑ j, ‖b j‖
  have hBb : ∀ j, ‖b j‖ ≤ Bb := fun j =>
    Finset.single_le_sum (f := fun j => ‖b j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have hBb0 : 0 ≤ Bb := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set B1 : ℝ := Bn + BD * Bb
  have hB10 : 0 ≤ B1 := by positivity
  set Ω := ‖detΩc (V := V)‖
  have hΩ0 : 0 ≤ Ω := ContinuousMultilinearMap.opNorm_nonneg _
  set C : ℝ := 𝔪 * Ω * Bb * B1 ^ 𝔪 * ((1 + Bφ) * (2 * BG) + BD) / c0
  have hC0 : 0 ≤ C := by
    apply div_nonneg _ hc0.le
    have : (0 : ℝ) ≤ 𝔪 := Nat.cast_nonneg _
    have h2 : 0 ≤ (1 + Bφ) * (2 * BG) + BD := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg this hΩ0) hBb0) (pow_nonneg hB10 _)) h2
  refine ⟨C, hC0, fun y hy hreg => ?_⟩
  have hyU := hKU hy
  have hG0 : gdens0 ch b y ≠ 0 := by
    rw [gdens0_chart b hN hyU, neg_smul, neg_ne_zero]
    exact smul_ne_zero (chartDet_ne_zero hN b hyU) hreg
  set g := ‖gdens0 ch b y‖
  have hg : 0 < g := norm_pos_iff.mpr hG0
  -- the derivative of `a = hor(φ, Ĝ)`
  have hGd : DifferentiableAt ℝ (gdens0 ch b) y := (contDiffAt_gdens0 b hyU).differentiableAt
    one_ne_zero
  obtain ⟨hĝd, hĝb⟩ := normalize_fderiv_le hGd hG0
  have hφd : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hyU)).differentiableAt (by norm_num)
  have hLa : ∀ v, ‖fderiv ℝ (aFun b ch) y v‖ ≤ ((1 + Bφ) * (2 * BG / g) + BD) * ‖v‖ := by
    intro v
    have hfd := fderiv_hor_comp (X := ghat b ch) hφd hĝd v
    have : aFun b ch = fun z => hor (ch.φ z) (ghat b ch z) := rfl
    rw [this, hfd]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖hor (ch.φ y) (fderiv ℝ (ghat b ch) y v)‖ ≤ (1 + Bφ) * (2 * BG / g * ‖v‖) := by
      refine (norm_hor_le _ _).trans (mul_le_mul (by linarith [hBφ y hy]) ?_ (norm_nonneg _)
        (by linarith [norm_nonneg (ch.φ y)]))
      refine ((fderiv ℝ (ghat b ch) y).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_
        (norm_nonneg _))
      refine hĝb.trans ?_
      exact div_le_div_of_nonneg_right (by linarith [hBG y hy]) hg.le
    have h2 : ‖horD (fderiv ℝ ch.φ y v) (ghat b ch y)‖ ≤ BD * ‖v‖ := by
      refine (norm_horD_le _ _).trans ?_
      calc ‖fderiv ℝ ch.φ y v‖ * ‖ghat b ch y‖ ≤ (BD * ‖v‖) * 1 :=
            mul_le_mul (((fderiv ℝ ch.φ y).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (hBD y hy) (norm_nonneg _))) (norm_ghat_le b y)
              (norm_nonneg _) (by positivity)
        _ = BD * ‖v‖ := mul_one _
    linarith [h1, h2]
  -- bound of each determinant
  have hdet : ∀ k, |detCol (Function.update (colsD b ch.φ y) k (ofFrameC (ch.φ y) (N (ch.φ y))))
      (fderiv ℝ (aFun b ch) y (b k))| ≤ Ω * ((((1 + Bφ) * (2 * BG / g) + BD) * Bb) * B1 ^ 𝔪) := by
    intro k
    refine (abs_detCol_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hΩ0)
    refine mul_le_mul ((hLa _).trans (mul_le_mul_of_nonneg_left (hBb k) (by positivity))) ?_
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    have : ∏ j, ‖Function.update (colsD b ch.φ y) k (ofFrameC (ch.φ y) (N (ch.φ y))) j‖ ≤
        B1 ^ (Finset.univ : Finset (Fin 𝔪)).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      by_cases hj : j = k
      · subst hj; rw [Function.update_self]
        have := hBn y hy; linarith [mul_nonneg hBD0 hBb0]
      · rw [Function.update_of_ne hj]
        have : ‖colsD b ch.φ y j‖ ≤ BD * Bb :=
          ((fderiv ℝ ch.φ y).le_opNorm _).trans (mul_le_mul (hBD y hy) (hBb j) (norm_nonneg _) hBD0)
        linarith
    simpa using this
  rw [H0C_eq_formula b hE hN hyU hreg, abs_div, abs_abs]
  have hcd : c0 ≤ |chartDet ch N b y| := hmin hy
  have hsum : |∑ k, detCol (Function.update (colsD b ch.φ y) k (ofFrameC (ch.φ y) (N (ch.φ y))))
      (fderiv ℝ (aFun b ch) y (b k))| ≤ 𝔪 * (Ω * ((((1 + Bφ) * (2 * BG / g) + BD) * Bb) * B1 ^ 𝔪)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hdet k).trans ?_
    simp
  rw [div_le_iff₀ (hc0.trans_le hcd)]
  refine hsum.trans ?_
  have hC : C * (1 + g⁻¹) * c0 = 𝔪 * Ω * Bb * B1 ^ 𝔪 * ((1 + Bφ) * (2 * BG) + BD) * (1 + g⁻¹) := by
    simp only [C]; field_simp
  calc (𝔪 : ℝ) * (Ω * ((((1 + Bφ) * (2 * BG / g) + BD) * Bb) * B1 ^ 𝔪))
      = 𝔪 * Ω * Bb * B1 ^ 𝔪 * ((1 + Bφ) * (2 * BG) * g⁻¹ + BD) := by ring
    _ ≤ 𝔪 * Ω * Bb * B1 ^ 𝔪 * ((1 + Bφ) * (2 * BG) + BD) * (1 + g⁻¹) := by
        have hgi : 0 ≤ g⁻¹ := inv_nonneg.mpr hg.le
        have hX : 0 ≤ (𝔪 : ℝ) * Ω * Bb * B1 ^ 𝔪 :=
          mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hΩ0) hBb0) (pow_nonneg hB10 _)
        have hY : 0 ≤ (1 + Bφ) * (2 * BG) := by positivity
        linarith [mul_nonneg hX hY, mul_nonneg hX hBD0, mul_nonneg (mul_nonneg hX hBD0) hgi,
          mul_nonneg (mul_nonneg hX hY) hgi]
    _ = C * (1 + g⁻¹) * c0 := hC.symm
    _ ≤ C * (1 + g⁻¹) * |chartDet ch N b y| := by
        apply mul_le_mul_of_nonneg_left hcd; positivity

end Chart

end PansuC2
