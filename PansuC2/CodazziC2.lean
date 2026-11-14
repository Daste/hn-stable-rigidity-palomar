/-
**CKL-RIG Lemma 4.2 in one chart for `C²` hypersurfaces** (the `C²` route).

Under the former `C³` hypothesis (`ν̃∘φ ∈ C²`) the Codazzi flux `codYFlux` is `C¹` and `integral_codazzi_chart` integrates its
divergence. Only the part `colVec2 b ν̃ Z̃ ν̃ φ` contains a derivative of `ν̃` (the column `∂_l ν̃`), and the
divergence formula `divB_colVec2` holds for an arbitrary `C²` map `g` in that column slot, with a right side
that is first order in `g`. Approximating `g = ν̃ ∈ C¹` by smooth maps in `C¹` (`FieldApprox.lean`), with the
chart fixed, gives the integrated identity for `g = ν̃` (`integral_mul_div_colVec2_C1`); the first-order
algebra of the `C³` divergence identity (`codDiv_eq`) then gives `integral_codazzi_chart_C2`, the single-chart weak Codazzi
identity with `N∘φ ∈ C¹` only.
-/
module

public import PansuC2.CodazziFlux
public import PansuC2.FieldApprox
public import PansuC2.PairingVolume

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

/-! ### Jet form of `colVec2` and of its divergence -/

section Jet

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- `colVec2 b a w g φ y` with the derivative `Dg(y)` replaced by an arbitrary linear map `L`. -/
def colVec2J (a w φ : E → V × ℝ) (y : E) (L : E →L[ℝ] V × ℝ) : E :=
  ∑ k, (∑ l, if l = k then 0 else
    detCol (Function.update (Function.update (colsD b φ y) k (w y)) l (L (b l))) (a y)) • b k

lemma colVec2_eq_J (a w g φ : E → V × ℝ) (y : E) :
    colVec2 b a w g φ y = colVec2J b a w φ y (fderiv ℝ g y) := rfl

/-- The right side of `divB_colVec2` with `Dg(y)` replaced by `L`. -/
def div2J (a w φ : E → V × ℝ) (y : E) (L : E →L[ℝ] V × ℝ) : ℝ :=
  ∑ k, ∑ l, (if l = k then 0 else
    detCol (Function.update (Function.update (colsD b φ y) k (w y)) l (L (b l)))
      (fderiv ℝ a y (b k))) +
  ∑ k, ∑ l, (if l = k then 0 else
    detCol (Function.update (Function.update (colsD b φ y) k (fderiv ℝ w y (b k))) l (L (b l)))
      (a y))

variable {b}

lemma continuousOn_colVec2J {U : Set E} (hU : IsOpen U) {a w φ : E → V × ℝ}
    (hφ : ContDiffOn ℝ 2 φ U) (ha : ContinuousOn a U) (hw : ContinuousOn w U) :
    ContinuousOn (fun q : E × (E →L[ℝ] V × ℝ) => colVec2J b a w φ q.1 q.2) (U ×ˢ univ) := by
  have hcol : ∀ j, ContinuousOn (fun q : E × (E →L[ℝ] V × ℝ) => colsD b φ q.1 j) (U ×ˢ univ) :=
    fun j => ((contDiffOn_colsD_apply (b := b) hU hφ j).continuousOn).comp continuousOn_fst
      fun q hq => hq.1
  refine continuousOn_finsetSum _ fun k _ => ContinuousOn.smul ?_ continuousOn_const
  refine continuousOn_finsetSum _ fun l _ => ?_
  by_cases hlk : l = k
  · simp only [hlk, ite_true]; exact continuousOn_const
  · simp only [ite_eq_right hlk]
    refine continuousOn_detCol (fun j => ?_) (ha.comp continuousOn_fst fun q hq => hq.1)
    by_cases hjl : j = l
    · subst hjl; simp only [Function.update_self]
      exact (continuous_snd.clm_apply continuous_const).continuousOn
    · simp only [Function.update_of_ne hjl]
      by_cases hjk : j = k
      · subst hjk; simp only [Function.update_self]
        exact hw.comp continuousOn_fst fun q hq => hq.1
      · simp only [Function.update_of_ne hjk]; exact hcol j

lemma continuousOn_div2J {U : Set E} (hU : IsOpen U) {a w φ : E → V × ℝ}
    (hφ : ContDiffOn ℝ 2 φ U) (ha : ContDiffOn ℝ 1 a U) (hw : ContDiffOn ℝ 1 w U) :
    ContinuousOn (fun q : E × (E →L[ℝ] V × ℝ) => div2J b a w φ q.1 q.2) (U ×ˢ univ) := by
  have hcol : ∀ j, ContinuousOn (fun q : E × (E →L[ℝ] V × ℝ) => colsD b φ q.1 j) (U ×ˢ univ) :=
    fun j => ((contDiffOn_colsD_apply (b := b) hU hφ j).continuousOn).comp continuousOn_fst
      fun q hq => hq.1
  have hfst : MapsTo (fun q : E × (E →L[ℝ] V × ℝ) => q.1) (U ×ˢ univ) U := fun q hq => hq.1
  have hDa : ContinuousOn (fderiv ℝ a) U := ha.continuousOn_fderiv_of_isOpen hU le_rfl
  have hDw : ContinuousOn (fderiv ℝ w) U := hw.continuousOn_fderiv_of_isOpen hU le_rfl
  have hL : ∀ l, ContinuousOn (fun q : E × (E →L[ℝ] V × ℝ) => q.2 (b l)) (U ×ˢ univ) :=
    fun l => (continuous_snd.clm_apply continuous_const).continuousOn
  have hterm : ∀ (c : E → V × ℝ), ContinuousOn c U →
      ∀ (W : E → Fin 𝔪 → V × ℝ), (∀ k, ContinuousOn (fun y => W y k) U) →
      ∀ k, ContinuousOn (fun q : E × (E →L[ℝ] V × ℝ) => ∑ l, (if l = k then (0 : ℝ) else
        detCol (Function.update (Function.update (colsD b φ q.1) k (W q.1 k)) l (q.2 (b l)))
          (c q.1))) (U ×ˢ univ) := by
    intro c hc W hW k
    refine continuousOn_finsetSum _ fun l _ => ?_
    by_cases hlk : l = k
    · simp only [hlk, ite_true]; exact continuousOn_const
    · simp only [ite_eq_right hlk]
      refine continuousOn_detCol (fun j => ?_) (hc.comp continuousOn_fst hfst)
      by_cases hjl : j = l
      · subst hjl; simp only [Function.update_self]; exact hL j
      · simp only [Function.update_of_ne hjl]
        by_cases hjk : j = k
        · subst hjk; simp only [Function.update_self]; exact (hW j).comp continuousOn_fst hfst
        · simp only [Function.update_of_ne hjk]; exact hcol j
  refine (continuousOn_finsetSum _ fun k _ => ?_).add (continuousOn_finsetSum _ fun k _ => ?_)
  · -- first sum: the evaluated column is `∂_k a`, the updated column is `w`
    refine continuousOn_finsetSum _ fun l _ => ?_
    by_cases hlk : l = k
    · simp only [hlk, ite_true]; exact continuousOn_const
    · simp only [ite_eq_right hlk]
      refine continuousOn_detCol (fun j => ?_) ((hDa.clm_apply continuousOn_const).comp
        continuousOn_fst hfst)
      by_cases hjl : j = l
      · subst hjl; simp only [Function.update_self]; exact hL j
      · simp only [Function.update_of_ne hjl]
        by_cases hjk : j = k
        · subst hjk; simp only [Function.update_self]
          exact hw.continuousOn.comp continuousOn_fst hfst
        · simp only [Function.update_of_ne hjk]; exact hcol j
  · exact hterm a ha.continuousOn (fun y k => fderiv ℝ w y (b k))
      (fun k => hDw.clm_apply continuousOn_const) k

end Jet

/-! ### The integrated divergence of `colVec2` for a `C¹` column field -/

section Integrated

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- **`∫ f div colVec2 = −∫ Df(colVec2)` for a `C¹` column field `g`** (weak form of `divB_colVec2`):
for `φ ∈ C²`, `a, w, g ∈ C¹` on `U` and `f ∈ C¹(U)` vanishing off a compact `K ⊆ U`,
`∫_U f · div2J(a, w, φ; Dg) = −∫_U Df(colVec2(a, w, g, φ))`. -/
theorem integral_mul_div_colVec2_C1 (μ : Measure E) [μ.IsAddHaarMeasure] {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {f : E → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (hf0 : ∀ y ∈ U, y ∉ K → f y = 0) {a w g φ : E → V × ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    (ha : ContDiffOn ℝ 1 a U) (hw : ContDiffOn ℝ 1 w U) (hg : ContDiffOn ℝ 1 g U) :
    ∫ y in U, f y * div2J b a w φ y (fderiv ℝ g y) ∂μ =
      -∫ y in U, fderiv ℝ f y (colVec2 b a w g φ y) ∂μ := by
  have hDf0 : ∀ y ∈ U, y ∉ K → fderiv ℝ f y = 0 := by
    intro y hy hyK
    have hev : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(hU.sdiff hK.isClosed).mem_nhds ⟨hy, hyK⟩] with z hz
      exact hf0 z hz.1 hz.2
    rw [hev.fderiv_eq]; exact fderiv_const_apply 0
  have hfst : MapsTo (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => q.1) (U ×ˢ univ) U :=
    fun q hq => hq.1
  have hpr : ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => (q.1, q.2.2)) (U ×ˢ univ) :=
    (continuous_fst.prodMk continuous_snd.snd).continuousOn
  have hpr' : MapsTo (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) => (q.1, q.2.2)) (U ×ˢ univ)
      (U ×ˢ univ) := fun q hq => ⟨hq.1, mem_univ _⟩
  simp only [colVec2_eq_J]
  rw [← integral_neg]
  have c1 : ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) =>
      f q.1 * div2J b a w φ q.1 q.2.2) (U ×ˢ univ) := by
    have h1 := (continuousOn_div2J (b := b) hU hφ ha hw).comp hpr hpr'
    exact (hf.continuousOn.comp continuousOn_fst hfst).mul h1
  have c2 : ContinuousOn (fun q : E × (V × ℝ) × (E →L[ℝ] V × ℝ) =>
      -(fderiv ℝ f q.1 (colVec2J b a w φ q.1 q.2.2))) (U ×ˢ univ) := by
    have h1 := (continuousOn_colVec2J (b := b) hU hφ ha.continuousOn hw.continuousOn).comp hpr hpr'
    exact (((hf.continuousOn_fderiv_of_isOpen hU le_rfl).comp continuousOn_fst hfst).clm_apply
      h1).neg
  have key := integral_jet_eq_of_smooth (F := V × ℝ) μ hU hK hKU
    (Φ₁ := fun y _ L => f y * div2J b a w φ y L)
    (Φ₂ := fun y _ L => -(fderiv ℝ f y (colVec2J b a w φ y L))) c1 c2
    (fun y hy hyK v L => by simp [hf0 y hy hyK]) (fun y hy hyK v L => by
      show -(fderiv ℝ f y (colVec2J b a w φ y L)) = 0
      rw [hDf0 y hy hyK]; simp)
    ?_ hg
  · exact key
  intro g' hg'
  have hg'2 : ContDiffOn ℝ 2 g' U := (hg'.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  have hA : ContDiffOn ℝ 1 (colVec2 b a w g' φ) U := contDiffOn_colVec2 b hU hφ hg'2 ha hw
  have hibp := integral_mul_divB b μ hU hK hKU hf hf0 hA
  have e1 : ∫ y in U, f y * div2J b a w φ y (fderiv ℝ g' y) ∂μ =
      ∫ y in U, f y * divB b (colVec2 b a w g' φ) y ∂μ := by
    refine setIntegral_congr_fun hU.measurableSet fun y hy => ?_
    have hy' : U ∈ 𝓝 y := hU.mem_nhds hy
    rw [divB_colVec2 (hφ.contDiffAt hy') (hg'2.contDiffAt hy')
      ((ha.contDiffAt hy').differentiableAt one_ne_zero)
      ((hw.contDiffAt hy').differentiableAt one_ne_zero)]
    rfl
  show ∫ y in U, f y * div2J b a w φ y (fderiv ℝ g' y) ∂μ =
    ∫ y in U, -(fderiv ℝ f y (colVec2J b a w φ y (fderiv ℝ g' y))) ∂μ
  rw [e1, hibp, integral_neg]
  rfl

end Integrated

/-! ### The Codazzi divergence, first order in `ν̃` -/

section CodDiv

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- **The divergence expression of `codFlux` at a noncharacteristic point** (first order in `ν̃`; the
algebra of the `C³` divergence identity without its `C²` hypothesis): `div2J(ν̃, Z̃, φ; Dν̃) + div colVec(ν̃, e_t) =
(2n − 2) c N_T H₀`. -/
theorem codDiv_eq (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    div2J b (nuHor ch N) (zHor ch N) ch.φ y (fderiv ℝ (nuHor ch N) y) +
      (∑ k, detCol (Function.update (colsD b ch.φ y) k eT) (fderiv ℝ (nuHor ch N) y (b k)) +
        ∑ k, detCol (Function.update (colsD b ch.φ y) k
          (fderiv ℝ (fun _ => (eT : V × ℝ)) y (b k))) (nuHor ch N y)) =
      (2 * (Module.finrank ℂ V : ℝ) - 2) *
        (chartDet ch N b y * (N (ch.φ y)).2 * H0C ch N y) := by
  set D : E →ₗ[ℝ] V × ℝ := (fderiv ℝ ch.φ y : E →ₗ[ℝ] V × ℝ)
  set T := shapeEnd ch N hE hN hy
  set T₁ := zEnd hE hN hy
  set μ : E →ₗ[ℝ] ℝ := alphaN ch N y • zetaL ch N y
  set M : E →ₗ[ℝ] V × ℝ := (fderiv ℝ (nuHor ch N) y : E →ₗ[ℝ] V × ℝ)
  set M₁ : E →ₗ[ℝ] V × ℝ := (fderiv ℝ (zHor ch N) y : E →ₗ[ℝ] V × ℝ)
  set z := lift ch y (I • nuC ch N y)
  set cr := chartDet ch N b y * ‖(N (ch.φ y)).1‖
  set SZZ := shapeForm ch N y (I • nuC ch N y) (I • nuC ch N y)
  have hM : ∀ v, M v = D (T v) + μ v • nuHor ch N y := nuHor_decomp hE hN hy hreg
  have hM₁ : ∀ v, M₁ v = D (T₁ v) + kappaZ ch N y v • nuHor ch N y := zHor_decomp hE hN hy hreg
  have hdet : detCol (fun j => D (b j)) (nuHor ch N y) = cr := detCol_nuHor b hN hy hreg
  have hdetT : detCol (fun j => D (b j)) eT = chartDet ch N b y * (N (ch.φ y)).2 :=
    detCol_eT b hN hy
  have htr : LinearMap.trace ℝ E T = H0C ch N y := trace_shapeEnd hE hN hy hreg
  have htr₁ : LinearMap.trace ℝ E T₁ = (2 * (Module.finrank ℂ V : ℝ) - 1) * alphaN ch N y :=
    trace_zEnd hE hN hy hreg
  have htr₁₂ : LinearMap.trace ℝ E (T₁ ∘ₗ T) = 2 * alphaN ch N y * (H0C ch N y - SZZ) :=
    trace_zEnd_comp b hE hN hy hreg
  have hμz : μ z = alphaN ch N y := by
    simp only [μ, LinearMap.smul_apply, smul_eq_mul, z, zetaL_lift_Z hE hN hy hreg, mul_one]
  have hμTz : μ (T z) = alphaN ch N y * SZZ := by
    have hDm := fderiv_nuC_mem hN hy hreg z
    have hTz : T z = lift ch y (fderiv ℝ (nuC ch N) y z) + e0C ch N y :=
      shapeEnd_lift_Z hE hN hy hreg
    rw [hTz, map_add]
    simp only [μ, LinearMap.smul_apply, smul_eq_mul, zetaL_e0C hE hN hy hreg, mul_zero, add_zero,
      zetaL_lift hE hN hy hDm, SZZ]
    rw [shapeForm_Z hE hN hy hreg (mem_horSpace.mpr (I_nuC_mem hreg)), rip_comm]
  have hμe : μ (e0C ch N y) = 0 := by
    simp only [μ, LinearMap.smul_apply, smul_eq_mul, zetaL_e0C hE hN hy hreg, mul_zero]
  have hS1 : ∑ k, ∑ l, (if l = k then (0 : ℝ) else
      detCol (Function.update (Function.update (colsD b ch.φ y) k (zHor ch N y)) l
        (colsD b (nuHor ch N) y l)) (fderiv ℝ (nuHor ch N) y (b k))) =
      2 * (alphaN ch N y * H0C ch N y - alphaN ch N y * SZZ) * cr := by
    have h := sum_detCol_update2_first b D T μ (nuHor ch N y) M hM z
    rw [hμz, hμTz, htr, hdet, ← zHor_eq hE hN hy hreg] at h
    exact h
  have hS2 : ∑ k, ∑ l, (if l = k then (0 : ℝ) else
      detCol (Function.update (Function.update (colsD b ch.φ y) k (fderiv ℝ (zHor ch N) y (b k))) l
        (colsD b (nuHor ch N) y l)) (nuHor ch N y)) =
      ((2 * (Module.finrank ℂ V : ℝ) - 1) * alphaN ch N y * H0C ch N y -
        2 * alphaN ch N y * (H0C ch N y - SZZ)) * cr := by
    have h := sum_detCol_update2_decomp b D T₁ T (kappaZ ch N y) μ (nuHor ch N y) M₁ M hM₁ hM
    rw [htr₁, htr, htr₁₂, hdet] at h
    exact h
  have hS3 : ∑ k, detCol (Function.update (colsD b ch.φ y) k eT) (fderiv ℝ (nuHor ch N) y (b k)) =
      -(H0C ch N y * (chartDet ch N b y * (N (ch.φ y)).2)) := by
    have h := sum_detCol_update_decomp b D T μ (nuHor ch N y) M hM (e0C ch N y) (alphaN ch N y)
    have heT : (eT : V × ℝ) = D (e0C ch N y) + alphaN ch N y • nuHor ch N y := eT_eq hE hN hy hreg
    rw [← heT, hμe, zero_mul, sub_zero, htr, hdetT] at h
    rw [← h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [detCol_update_first]
    rfl
  have hS4 : ∑ k, detCol (Function.update (colsD b ch.φ y) k
      (fderiv ℝ (fun _ => (eT : V × ℝ)) y (b k))) (nuHor ch N y) = 0 := by
    simp [detCol_update_zero]
  have hdiv : div2J b (nuHor ch N) (zHor ch N) ch.φ y (fderiv ℝ (nuHor ch N) y) =
      2 * (alphaN ch N y * H0C ch N y - alphaN ch N y * SZZ) * cr +
      ((2 * (Module.finrank ℂ V : ℝ) - 1) * alphaN ch N y * H0C ch N y -
        2 * alphaN ch N y * (H0C ch N y - SZZ)) * cr := by
    rw [← hS1, ← hS2]; rfl
  rw [hdiv, hS3, hS4]
  have hα : (N (ch.φ y)).2 = alphaN ch N y * ‖(N (ch.φ y)).1‖ := by
    rw [alphaN, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hreg)]
  simp only [cr]
  rw [hα]
  ring

/-- `codYFlux` is continuous where `ν̃` is `C¹` (no second derivative of `ν̃` is needed). -/
lemma continuousOn_codYFlux_C1 {U' : Set E} (hU' : IsOpen U') (hU'U : U' ⊆ ch.U)
    (h1 : ContDiffOn ℝ 1 (nuHor ch N) U') : ContinuousOn (codYFlux b ch N) U' := by
  have hφ : ContDiffOn ℝ 2 ch.φ U' := ch.contDiff.mono hU'U
  have hz := contDiffOn_zHor hU'U h1
  have h2 : ContinuousOn (colVec2 b (nuHor ch N) (zHor ch N) (nuHor ch N) ch.φ) U' := by
    have hc := (continuousOn_colVec2J (b := b) hU' hφ h1.continuousOn hz.continuousOn).comp
      (continuousOn_id.prodMk (h1.continuousOn_fderiv_of_isOpen hU' le_rfl))
      (fun y hy => (⟨hy, mem_univ _⟩ : (y, fderiv ℝ (nuHor ch N) y) ∈ U' ×ˢ univ))
    exact hc.congr fun y _ => rfl
  have hcod : ContinuousOn (codFlux b ch N) U' :=
    h2.add (contDiffOn_colVec (b := b) hU' hφ h1 contDiffOn_const).continuousOn
  exact ((contDiffOn_zFlux b hU' hU'U h1).continuousOn.const_smul _).sub hcod

end CodDiv

end PansuC2
