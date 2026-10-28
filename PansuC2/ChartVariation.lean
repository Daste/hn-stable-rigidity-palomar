/-
(V1), first part, for the chart volume functional (CKL-JS §2, CKL-JS Proposition 2.6, volume part):
`s ↦ V_c(Id + sU)` is differentiable for every `C¹` field `U`, with the derivative computed under the
integral sign. The integrand is a polynomial in `s` (the cofactor density of an affine family), and
the partition of unity has compact supports in the chart domains (`HPerimeterData.compactSupport`).
-/
module

public import PansuC2.ChartStability

@[expose] public section

open Complex Filter Topology Set MeasureTheory Matrix
open scoped ContDiff

noncomputable section

namespace PansuC2

/-! ### The determinant as a smooth function of the entries -/

/-- The determinant of a matrix given by its entries. -/
def detP {k : ℕ} (M : Fin k → Fin k → ℝ) : ℝ := (Matrix.of M).det

lemma contDiff_detP {k : ℕ} {n : WithTop ℕ∞} : ContDiff ℝ n (detP (k := k)) := by
  have h : (detP (k := k)) = fun M => ∑ σ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i := by
    funext M
    rw [detP, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]; rfl
  rw [h]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  exact contDiff_prod fun i _ => contDiff_apply_apply ℝ ℝ (σ i) i

/-! ### Differentiation under the integral on a compact part of a chart -/

/-- Differentiation under the integral sign for `s ↦ ∫_U w(y) g(s,y) dy` when `w` vanishes off a
compact `K ⊆ U`, `w` is continuous on `K` and `∂_s g` is jointly continuous on `[s₀−δ, s₀+δ] × K`. -/
theorem hasDerivAt_setIntegral_of_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {U K : Set E} (hU : MeasurableSet U) (hK : IsCompact K) (hKU : K ⊆ U)
    {w : E → ℝ} (hw : ContinuousOn w K) (hw0 : ∀ y ∈ U, y ∉ K → w y = 0)
    {g g' : ℝ → E → ℝ} {s₀ δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ s ∈ Metric.ball s₀ δ, ContinuousOn (g s) K)
    (hderiv : ∀ s ∈ Metric.ball s₀ δ, ∀ y ∈ K, HasDerivAt (fun s => g s y) (g' s y) s)
    (hg' : ContinuousOn (fun q : ℝ × E => g' q.1 q.2) (Metric.closedBall s₀ δ ×ˢ K)) :
    HasDerivAt (fun s => ∫ y in U, w y * g s y ∂μ) (∫ y in U, w y * g' s₀ y ∂μ) s₀ := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hred : ∀ F : E → ℝ, (∀ y ∈ U, y ∉ K → F y = 0) → ∫ y in U, F y ∂μ = ∫ y in K, F y ∂μ := by
    intro F hF
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hKU fun y hy => hF y hy.1 hy.2
  rw [hred _ fun y hy hyK => by rw [hw0 y hy hyK, zero_mul]]
  have hfun : (fun s => ∫ y in U, w y * g s y ∂μ) = fun s => ∫ y in K, w y * g s y ∂μ := by
    funext s; exact hred _ fun y hy hyK => by rw [hw0 y hy hyK, zero_mul]
  rw [hfun]
  -- a uniform bound for the derivative density on `[s₀−δ, s₀+δ] × K`
  have hcomp : IsCompact (Metric.closedBall s₀ δ ×ˢ K) := (isCompact_closedBall s₀ δ).prod hK
  have hcont : ContinuousOn (fun q : ℝ × E => w q.2 * g' q.1 q.2) (Metric.closedBall s₀ δ ×ˢ K) :=
    (hw.comp continuousOn_snd fun q hq => hq.2).mul hg'
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont
  have hball : Metric.ball s₀ δ ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hδ
  have hs₀ : s₀ ∈ Metric.ball s₀ δ := Metric.mem_ball_self hδ
  have hfin : μ K < ⊤ := hK.measure_lt_top
  haveI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hfin.ne
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict K)
    (bound := fun _ => C) (F' := fun s y => w y * g' s y) hball ?_ ?_ ?_ ?_
    (integrable_const C) ?_).2
  · filter_upwards [hball] with s hs
    exact (hw.mul (hg s hs)).aestronglyMeasurable hKm
  · exact (hw.mul (hg s₀ hs₀)).integrableOn_compact hK
  · have : ContinuousOn (fun y => w y * g' s₀ y) K := by
      refine hw.mul ?_
      have := hg'.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
        ⟨Metric.mem_closedBall_self hδ.le, hy⟩
      exact this
    exact this.aestronglyMeasurable hKm
  · filter_upwards [ae_restrict_mem hKm] with y hy
    intro s hs
    exact hC (s, y) ⟨Metric.ball_subset_closedBall hs, hy⟩
  · filter_upwards [ae_restrict_mem hKm] with y hy
    intro s hs
    exact (hderiv s hs y hy).const_mul (w y)

/-! ### Continuity in charts -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

omit [FiniteDimensional ℂ V] in
lemma ContinuousOn.rip_const {T : Type*} [TopologicalSpace T] {f : T → V} {U : Set T}
    (hf : ContinuousOn f U) (a : V) :
    ContinuousOn (fun y => rip a (f y)) U :=
  Complex.continuous_re.comp_continuousOn (continuousOn_const.inner hf)

omit [FiniteDimensional ℂ V] in
lemma ContinuousOn.rip_left {T : Type*} [TopologicalSpace T] {f : T → V} {U : Set T}
    (hf : ContinuousOn f U) {g : T → V}
    (hg : ContinuousOn g U) : ContinuousOn (fun y => rip (f y) (g y)) U :=
  Complex.continuous_re.comp_continuousOn (hf.inner hg)

omit [NormedSpace ℝ E] in
lemma continuousOn_det_coordMat {U : Set E} {u : E → Fin (𝔪 + 1) → V × ℝ}
    (hu : ∀ c, ContinuousOn (fun y => u y c) U) :
    ContinuousOn (fun y => (coordMat (u y)).det) U := by
  refine (continuous_id.matrix_det).comp_continuousOn ?_
  refine continuousOn_pi.mpr fun r => continuousOn_pi.mpr fun c => ?_
  cases r using Fin.cases with
  | zero => exact (hu c).snd
  | succ k => exact ContinuousOn.rip_const (hu c).fst (eV k)

omit [FiniteDimensional ℂ V] [NormedSpace ℝ E] in
/-- The sign of a continuous nonvanishing function is continuous. -/
lemma continuousOn_sign {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ContinuousOn f U)
    (hf0 : ∀ y ∈ U, f y ≠ 0) : ContinuousOn (fun y => ((SignType.sign (f y) : SignType) : ℝ)) U := by
  intro y hy
  have hcy : ContinuousAt f y := hf.continuousAt (hU.mem_nhds hy)
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_or_gt_of_ne (hf0 y hy) with h | h
  · have hev : ∀ᶠ y' in 𝓝 y, f y' < 0 := hcy.eventually (gt_mem_nhds h)
    refine (continuousAt_const (y := (-1 : ℝ))).congr ?_
    filter_upwards [hev] with y' hy'
    simp [sign_neg hy']
  · have hev : ∀ᶠ y' in 𝓝 y, 0 < f y' := hcy.eventually (lt_mem_nhds h)
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [hev] with y' hy'
    simp [sign_pos hy']

variable {S : Set (V × ℝ)}

lemma continuousOn_chartDet {ch : C2Chart E S} {N : V × ℝ → V × ℝ} (hN : ChartNormal ch N)
    (b : Module.Basis (Fin 𝔪) ℝ E) : ContinuousOn (chartDet ch N b) ch.U := by
  have hφ : ContinuousOn ch.φ ch.U := ch.contDiff.continuousOn
  have hD : ContinuousOn (fderiv ℝ ch.φ) ch.U :=
    ch.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen (by norm_num)
  have hNφ : ContinuousOn (fun y => N (ch.φ y)) ch.U := hN.contDiff.continuousOn
  refine continuousOn_det_coordMat fun col => ?_
  cases col using Fin.cases with
  | zero =>
    simp only [Matrix.cons_val_zero, ofFrameC]
    exact hNφ.fst.prodMk (hNφ.snd.sub
      (ContinuousOn.rip_left (continuousOn_const.smul hφ.fst) hNφ.fst))
  | succ j =>
    simp only [Matrix.cons_val_succ]
    exact hD.clm_apply continuousOn_const

lemma continuousOn_orientC [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}
    (hN : ChartNormal ch N) (b : Module.Basis (Fin 𝔪) ℝ E) :
    ContinuousOn (orientC ch N b) ch.U :=
  continuousOn_sign ch.isOpen (continuousOn_chartDet hN b) fun _ hy => chartDet_ne_zero hN b hy

/-! ### The volume density along an affine family -/

section VolumeDensity

variable (ch : C2Chart E S) (U : V × ℝ → V × ℝ) (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- `D(z∘φ)` in the bases `b`, `e`. -/
def vA (y : E) : Fin 𝔪 → Fin 𝔪 → ℝ := fun k j => rip (eV k) (fderiv ℝ ch.φ y (b j)).1

/-- `D(z∘U∘φ)` in the bases `b`, `e`. -/
def vB (y : E) : Fin 𝔪 → Fin 𝔪 → ℝ := fun k j => rip (eV k) (fderiv ℝ (U ∘ ch.φ) y (b j)).1

/-- The volume density of `(Id + sU)∘φ`: `(t(φ) + s t(U∘φ)) det(D(z∘φ) + s D(z∘U∘φ))`. -/
def vdens (s : ℝ) (y : E) : ℝ :=
  ((ch.φ y).2 + s * (U (ch.φ y)).2) * detP (vA ch b y + s • vB ch U b y)

/-- Its `s`-derivative (`D det` is the derivative of the determinant). -/
def vdensDeriv (s : ℝ) (y : E) : ℝ :=
  (U (ch.φ y)).2 * detP (vA ch b y + s • vB ch U b y) +
    ((ch.φ y).2 + s * (U (ch.φ y)).2) *
      fderiv ℝ detP (vA ch b y + s • vB ch U b y) (vB ch U b y)

variable {ch U}

lemma cofV_affFam (hU : Differentiable ℝ U) {y : E} (hy : y ∈ ch.U) (s : ℝ) :
    cofV b (affFam U s ∘ ch.φ) y = vdens ch U b s y := by
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hUφ : DifferentiableAt ℝ (U ∘ ch.φ) y := (hU _).comp y hφ
  have hd : fderiv ℝ (affFam U s ∘ ch.φ) y = fderiv ℝ ch.φ y + s • fderiv ℝ (U ∘ ch.φ) y := by
    have : (affFam U s ∘ ch.φ) = fun y => ch.φ y + s • (U ∘ ch.φ) y := rfl
    rw [this]
    exact (hφ.hasFDerivAt.add (hUφ.hasFDerivAt.const_smul s)).fderiv
  have e1 : ((affFam U s ∘ ch.φ) y).2 = (ch.φ y).2 + s * (U (ch.φ y)).2 := by simp [affFam]
  have e2 : (Matrix.of fun k j => rip (eV k) ((fderiv ℝ ch.φ y + s • fderiv ℝ (U ∘ ch.φ) y)
      (b j)).1) = Matrix.of (vA ch b y + s • vB ch U b y) := by
    ext k j; simp [vA, vB, rip_add_right, rip_rsmul_right]
  rw [cofV, vdens, detP, hd, e1, e2]

lemma hasDerivAt_vdens (s : ℝ) (y : E) :
    HasDerivAt (fun s => vdens ch U b s y) (vdensDeriv ch U b s y) s := by
  have h1 : HasDerivAt (fun s => (ch.φ y).2 + s * (U (ch.φ y)).2) (U (ch.φ y)).2 s := by
    simpa using ((hasDerivAt_id s).mul_const (U (ch.φ y)).2).const_add (ch.φ y).2
  have hlin : HasDerivAt (fun s : ℝ => vA ch b y + s • vB ch U b y) (vB ch U b y) s := by
    simpa using ((hasDerivAt_id s).smul_const (vB ch U b y)).const_add (vA ch b y)
  have h2 : HasDerivAt (fun s => detP (vA ch b y + s • vB ch U b y))
      (fderiv ℝ detP (vA ch b y + s • vB ch U b y) (vB ch U b y)) s :=
    ((contDiff_detP (n := 1)).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s hlin
  exact h1.mul h2

lemma continuousOn_vA : ContinuousOn (vA ch b) ch.U := by
  have hD : ContinuousOn (fderiv ℝ ch.φ) ch.U :=
    ch.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen (by norm_num)
  refine continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun j => ?_
  exact ContinuousOn.rip_const (hD.clm_apply continuousOn_const).fst (eV k)

lemma continuousOn_vB (hU : ContDiff ℝ 1 U) : ContinuousOn (vB ch U b) ch.U := by
  have hUφ : ContDiffOn ℝ 1 (U ∘ ch.φ) ch.U :=
    hU.comp_contDiffOn (ch.contDiff.of_le (by norm_num))
  have hD : ContinuousOn (fderiv ℝ (U ∘ ch.φ)) ch.U :=
    hUφ.continuousOn_fderiv_of_isOpen ch.isOpen le_rfl
  refine continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun j => ?_
  exact ContinuousOn.rip_const (hD.clm_apply continuousOn_const).fst (eV k)

lemma continuousOn_vdens (hU : ContDiff ℝ 1 U) (s : ℝ) : ContinuousOn (vdens ch U b s) ch.U := by
  have hφ : ContinuousOn ch.φ ch.U := ch.contDiff.continuousOn
  have hUφ : ContinuousOn (fun y => U (ch.φ y)) ch.U := hU.continuous.comp_continuousOn hφ
  refine (hφ.snd.add (continuousOn_const.mul hUφ.snd)).mul ?_
  exact (contDiff_detP (n := 0)).continuous.comp_continuousOn
    ((continuousOn_vA b).add ((continuousOn_vB b hU).const_smul s))

lemma continuousOn_vdensDeriv (hU : ContDiff ℝ 1 U) :
    ContinuousOn (fun q : ℝ × E => vdensDeriv ch U b q.1 q.2) (univ ×ˢ ch.U) := by
  have hφ : ContinuousOn ch.φ ch.U := ch.contDiff.continuousOn
  have hUφ : ContinuousOn (fun y => U (ch.φ y)) ch.U := hU.continuous.comp_continuousOn hφ
  have h2 : ContinuousOn (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) := continuousOn_snd
  have hmap : MapsTo (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) ch.U := fun q hq => hq.2
  have hA := (continuousOn_vA (ch := ch) b).comp h2 hmap
  have hB := (continuousOn_vB (ch := ch) b hU).comp h2 hmap
  have hφ2 := hφ.comp h2 hmap
  have hU2 := hUφ.comp h2 hmap
  have hM : ContinuousOn (fun q : ℝ × E => vA ch b q.2 + q.1 • vB ch U b q.2) (univ ×ˢ ch.U) :=
    hA.add (continuousOn_fst.smul hB)
  have hdet := (contDiff_detP (n := 0)).continuous.comp_continuousOn hM
  have hDdet : ContinuousOn (fun q : ℝ × E => fderiv ℝ detP (vA ch b q.2 + q.1 • vB ch U b q.2))
      (univ ×ˢ ch.U) :=
    ((contDiff_detP (n := 1)).continuous_fderiv (by norm_num)).comp_continuousOn hM
  exact (hU2.snd.mul hdet).add ((hφ2.snd.add (continuousOn_fst.mul hU2.snd)).mul
    (hDdet.clm_apply hB))

end VolumeDensity

/-! ### The perimeter density along an affine family -/

section PerimeterDensity

variable (ch : C2Chart E S) (W : V × ℝ → V × ℝ) (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- The matrix `[D_a(φ), ∂φ]` of the cofactor `G_{φ,a}`. -/
def gA (a : Fin 𝔪) (y : E) : Fin (𝔪 + 1) → Fin (𝔪 + 1) → ℝ :=
  fun r c => coordMat (vecCons (hor (ch.φ y) (eV a)) fun j => fderiv ℝ ch.φ y (b j)) r c

/-- Its `s`-coefficient along `Id + sW`: `[(0, −⟨J(W∘φ), e_a⟩), ∂(W∘φ)]`. -/
def gB (a : Fin 𝔪) (y : E) : Fin (𝔪 + 1) → Fin (𝔪 + 1) → ℝ :=
  fun r c => coordMat (vecCons ((0 : V), -rip (I • (W (ch.φ y)).1) (eV a))
    fun j => fderiv ℝ (W ∘ ch.φ) y (b j)) r c

/-- The cofactor vector of `(Id + sW)∘φ`. -/
def gdens (s : ℝ) (y : E) : V := ∑ a, (-detP (gA ch b a y + s • gB ch W b a y)) • eV a

/-- Its `s`-derivative. -/
def gdensDeriv (s : ℝ) (y : E) : V :=
  ∑ a, (-(fderiv ℝ detP (gA ch b a y + s • gB ch W b a y) (gB ch W b a y))) • eV a

/-- The `s`-derivative of `|G_{(Id+sW)∘φ}|` (where `G ≠ 0`): `⟨Ĝ, ∂_s G⟩`. -/
def pdensDeriv (s : ℝ) (y : E) : ℝ := rip (gdens ch W b s y) (gdensDeriv ch W b s y) / ‖gdens ch W b s y‖

variable {ch W}

lemma cofG_affFam (hW : Differentiable ℝ W) {y : E} (hy : y ∈ ch.U) (s : ℝ) :
    cofG b (affFam W s ∘ ch.φ) y = gdens ch W b s y := by
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hWφ : DifferentiableAt ℝ (W ∘ ch.φ) y := (hW _).comp y hφ
  have hd : fderiv ℝ (affFam W s ∘ ch.φ) y = fderiv ℝ ch.φ y + s • fderiv ℝ (W ∘ ch.φ) y := by
    have : (affFam W s ∘ ch.φ) = fun y => ch.φ y + s • (W ∘ ch.φ) y := rfl
    rw [this]
    exact (hφ.hasFDerivAt.add (hWφ.hasFDerivAt.const_smul s)).fderiv
  simp only [cofG, gdens, detP, hd]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 3
  ext r col
  simp only [Matrix.of_apply, gA, gB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  cases r using Fin.cases <;> cases col using Fin.cases <;>
    simp [coordMat, hor, affFam, smul_add, rip_add_left, rip_add_right, rip_rsmul_right,
      rip_rsmul_left, smul_comm (I : ℂ) s] <;> ring

lemma hasDerivAt_gdens (s : ℝ) (y : E) :
    HasDerivAt (fun s => gdens ch W b s y) (gdensDeriv ch W b s y) s := by
  unfold gdens gdensDeriv
  refine HasDerivAt.fun_sum fun a _ => ?_
  have hlin : HasDerivAt (fun s : ℝ => gA ch b a y + s • gB ch W b a y) (gB ch W b a y) s := by
    simpa using ((hasDerivAt_id s).smul_const (gB ch W b a y)).const_add (gA ch b a y)
  have h2 : HasDerivAt (fun s => detP (gA ch b a y + s • gB ch W b a y))
      (fderiv ℝ detP (gA ch b a y + s • gB ch W b a y) (gB ch W b a y)) s :=
    ((contDiff_detP (n := 1)).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s hlin
  exact h2.neg.smul_const (eV a)

omit [NormedSpace ℝ E] in
lemma continuousOn_coordMat_entry {T : Type*} [TopologicalSpace T] {U : Set T}
    {u : T → Fin (𝔪 + 1) → V × ℝ} (hu : ∀ c, ContinuousOn (fun y => u y c) U) :
    ContinuousOn (fun y => fun r c => coordMat (u y) r c) U := by
  refine continuousOn_pi.mpr fun r => continuousOn_pi.mpr fun c => ?_
  cases r using Fin.cases with
  | zero => exact (hu c).snd
  | succ k => exact ContinuousOn.rip_const (hu c).fst (eV k)

lemma continuousOn_gA (a : Fin 𝔪) : ContinuousOn (gA ch b a) ch.U := by
  have hφ : ContinuousOn ch.φ ch.U := ch.contDiff.continuousOn
  have hD : ContinuousOn (fderiv ℝ ch.φ) ch.U :=
    ch.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen (by norm_num)
  refine continuousOn_coordMat_entry fun col => ?_
  cases col using Fin.cases with
  | zero =>
    simp only [Matrix.cons_val_zero, hor]
    exact continuousOn_const.prodMk
      (ContinuousOn.rip_left (continuousOn_const.smul hφ.fst) continuousOn_const).neg
  | succ j =>
    simp only [Matrix.cons_val_succ]
    exact hD.clm_apply continuousOn_const

lemma continuousOn_gB (hW : ContDiff ℝ 1 W) (a : Fin 𝔪) : ContinuousOn (gB ch W b a) ch.U := by
  have hφ : ContinuousOn ch.φ ch.U := ch.contDiff.continuousOn
  have hWφ : ContDiffOn ℝ 1 (W ∘ ch.φ) ch.U :=
    hW.comp_contDiffOn (ch.contDiff.of_le (by norm_num))
  have hD : ContinuousOn (fderiv ℝ (W ∘ ch.φ)) ch.U :=
    hWφ.continuousOn_fderiv_of_isOpen ch.isOpen le_rfl
  refine continuousOn_coordMat_entry fun col => ?_
  cases col using Fin.cases with
  | zero =>
    simp only [Matrix.cons_val_zero]
    exact continuousOn_const.prodMk (ContinuousOn.rip_left (continuousOn_const.smul
      (hW.continuous.comp_continuousOn hφ).fst) continuousOn_const).neg
  | succ j =>
    simp only [Matrix.cons_val_succ]
    exact hD.clm_apply continuousOn_const

lemma continuousOn_gdens_gdensDeriv (hW : ContDiff ℝ 1 W) :
    ContinuousOn (fun q : ℝ × E => gdens ch W b q.1 q.2) (univ ×ˢ ch.U) ∧
      ContinuousOn (fun q : ℝ × E => gdensDeriv ch W b q.1 q.2) (univ ×ˢ ch.U) := by
  have h2 : ContinuousOn (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) := continuousOn_snd
  have hmap : MapsTo (fun q : ℝ × E => q.2) (univ ×ˢ ch.U) ch.U := fun q hq => hq.2
  have hM : ∀ a, ContinuousOn (fun q : ℝ × E => gA ch b a q.2 + q.1 • gB ch W b a q.2)
      (univ ×ˢ ch.U) := fun a =>
    ((continuousOn_gA b a).comp h2 hmap).add
      (continuousOn_fst.smul ((continuousOn_gB b hW a).comp h2 hmap))
  constructor
  · refine continuousOn_finsetSum _ fun a _ => ?_
    exact ((contDiff_detP (n := 0)).continuous.comp_continuousOn (hM a)).neg.smul continuousOn_const
  · refine continuousOn_finsetSum _ fun a _ => ?_
    exact (((((contDiff_detP (n := 1)).continuous_fderiv (by norm_num)).comp_continuousOn
      (hM a)).clm_apply ((continuousOn_gB b hW a).comp h2 hmap)).neg).smul continuousOn_const

/-- Away from the zeros of `G`, `|G_{(Id+sW)∘φ}|` has `s`-derivative `⟨Ĝ, ∂_s G⟩`. -/
lemma hasDerivAt_norm_gdens {s : ℝ} {y : E} (h0 : gdens ch W b s y ≠ 0) :
    HasDerivAt (fun s => ‖gdens ch W b s y‖) (pdensDeriv ch W b s y) s := by
  have hg := hasDerivAt_gdens (ch := ch) (W := W) b s y
  have hsq : HasDerivAt (fun s => ‖gdens ch W b s y‖ ^ 2)
      (2 * rip (gdens ch W b s y) (gdensDeriv ch W b s y)) s := by
    have := hg.norm_sq
    simpa [rip_eq_real_inner] using this
  have hpos : ‖gdens ch W b s y‖ ^ 2 ≠ 0 := by positivity
  have := hsq.sqrt hpos
  have e : (fun s => Real.sqrt (‖gdens ch W b s y‖ ^ 2)) = fun s => ‖gdens ch W b s y‖ := by
    funext s; exact Real.sqrt_sq (norm_nonneg _)
  rw [e] at this
  convert this using 1
  rw [pdensDeriv, Real.sqrt_sq (norm_nonneg _)]
  field_simp

/-- Where `W ∘ φ` vanishes near `y`, the `s`-coefficient matrices vanish. -/
lemma gB_eq_zero_of_eventually {y : E} (hy : ∀ᶠ y' in 𝓝 y, W (ch.φ y') = 0) (a : Fin 𝔪) :
    gB ch W b a y = 0 := by
  have h0 : W (ch.φ y) = 0 := hy.self_of_nhds
  have hd : fderiv ℝ (W ∘ ch.φ) y = 0 := by
    have : (W ∘ ch.φ) =ᶠ[𝓝 y] fun _ => (0 : V × ℝ) := hy
    rw [this.fderiv_eq, fderiv_const_apply]
  funext r col
  simp only [gB, hd, h0, _root_.zero_apply, Prod.fst_zero, smul_zero, rip_zero_left,
    neg_zero, Pi.zero_apply]
  cases r using Fin.cases <;> cases col using Fin.cases <;> simp [coordMat]

lemma gdens_eq_of_gB_zero {y : E} (h : ∀ a, gB ch W b a y = 0) (s : ℝ) :
    gdens ch W b s y = gdens ch W b 0 y := by
  simp [gdens, h]

lemma pdensDeriv_eq_zero_of_gB_zero {y : E} (h : ∀ a, gB ch W b a y = 0) (s : ℝ) :
    pdensDeriv ch W b s y = 0 := by
  simp [pdensDeriv, gdensDeriv, h]

end PerimeterDensity

/-! ### (V1) for the chart volume -/

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] {ι : Type*} {c : ι → C2Chart E S}
  (σ : HPerimeterData S c)

/-- The partition of unity has compact supports in the chart domains (`spt υ_ℓ ⋐ U_ℓ`, CKL-JS §2). -/
def ChartSupportCompact : Prop :=
  ∀ i ∈ σ.s, ∃ K, IsCompact K ∧ K ⊆ (c i).U ∧ ∀ y ∈ (c i).U, y ∉ K → σ.χ i ((c i).φ y) = 0

omit [MeasurableSpace E] [BorelSpace E] in
/-- `ChartSupportCompact` is part of the data of `HPerimeterData` (field `compactSupport`). -/
theorem chartSupportCompact : σ.ChartSupportCompact := σ.compactSupport

/-- **(V1) for the volume** (CKL-JS Proposition 2.6, volume part): for every `C¹` field `U`,
`s ↦ V_c(Id + sU)` is differentiable at every `s₀`, with derivative
`Σ_ℓ ∫ υ_ℓ ε_ℓ ∂_s v_{(Id+sU)∘φ_ℓ}|_{s₀}` (differentiation under the integral sign). -/
theorem hasDerivAt_Vc_affFam [FiniteDimensional ℝ E]
    (b : Module.Basis (Fin 𝔪) ℝ E) {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N)
    {U : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U) (s₀ : ℝ) :
    HasDerivAt (fun s => σ.Vc b N (affFam U s))
      (∑ i ∈ σ.s, ∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) *
        vdensDeriv (c i) U b s₀ y ∂b.addHaar) s₀ := by
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hfun : (fun s => σ.Vc b N (affFam U s)) = fun s => ∑ i ∈ σ.s, ∫ y in (c i).U,
      (σ.χ i ((c i).φ y) * orientC (c i) N b y) * vdens (c i) U b s y ∂b.addHaar := by
    funext s
    refine Finset.sum_congr rfl fun i _ => ?_
    refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
    rw [cofV_affFam b hUd hy]
  rw [hfun]
  refine HasDerivAt.fun_sum fun i hi => ?_
  obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
  have hw : ContinuousOn (fun y => σ.χ i ((c i).φ y) * orientC (c i) N b y) K :=
    (((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mul
      (continuousOn_orientC (hN.chart i) b)).mono hKU
  refine hasDerivAt_setIntegral_of_compact (c i).isOpen.measurableSet hKc hKU hw
    (fun y hy hyK => by rw [hK0 y hy hyK, zero_mul]) one_pos
    (fun s _ => (continuousOn_vdens b hU s).mono hKU)
    (fun s _ y _ => hasDerivAt_vdens b s y) ?_
  exact (continuousOn_vdensDeriv b hU).mono (prod_mono (subset_univ _) hKU)

/-- `δV[U]` is the integral of the derivative density (so `deltaV` is a genuine derivative). -/
theorem deltaV_eq [FiniteDimensional ℝ E]
    (b : Module.Basis (Fin 𝔪) ℝ E) {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N)
    {U : V × ℝ → V × ℝ} (hU : ContDiff ℝ 1 U) :
    σ.deltaV b N U = ∑ i ∈ σ.s, ∫ y in (c i).U, (σ.χ i ((c i).φ y) * orientC (c i) N b y) *
        vdensDeriv (c i) U b 0 y ∂b.addHaar :=
  (σ.hasDerivAt_Vc_affFam b hN hU 0).deriv

omit [MeasurableSpace E] [BorelSpace E] in
/-- One chart of `hasDerivAt_Pc_affFam_reg`. -/
theorem hasDerivAt_chart_Pc [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (b : Module.Basis (Fin 𝔪) ℝ E) {ch : C2Chart E S} {N : V × ℝ → V × ℝ} (hN : ChartNormal ch N)
    {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) {χ : V × ℝ → ℝ} (hχ : Continuous χ)
    {K : Set E} (hKc : IsCompact K) (hKU : K ⊆ ch.U) (hK0 : ∀ y ∈ ch.U, y ∉ K → χ (ch.φ y) = 0)
    {KW : Set E} (hKWc : IsCompact KW) (hKWU : KW ⊆ ch.U)
    (hKW0 : ∀ y ∈ ch.U, y ∉ KW → W (ch.φ y) = 0) (hKWreg : ∀ y ∈ KW, (N (ch.φ y)).1 ≠ 0) :
    HasDerivAt (fun s => ∫ y in ch.U, χ (ch.φ y) * ‖gdens ch W b s y‖ ∂b.addHaar)
      (∫ y in ch.U, χ (ch.φ y) * pdensDeriv ch W b 0 y ∂b.addHaar) 0 := by
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  obtain ⟨hgc, hgc'⟩ := continuousOn_gdens_gdensDeriv (ch := ch) b hW
  -- `G ≠ 0` on `{0} × KW`
  have hG0 : ∀ y ∈ KW, gdens ch W b 0 y ≠ 0 := by
    intro y hy
    have hyU := hKWU hy
    rw [← cofG_affFam b hWd hyU 0, affFam_zero, Function.id_comp]
    intro h0
    have := norm_cofG_chart hN b hyU
    rw [h0, norm_zero] at this
    exact (sigmaHDensity_pos b hyU (hKWreg y hy)).ne this
  -- a uniform `δ` (tube lemma)
  have hO : IsOpen ((univ ×ˢ ch.U) ∩ (fun q : ℝ × E => gdens ch W b q.1 q.2) ⁻¹' {0}ᶜ) :=
    hgc.isOpen_inter_preimage (isOpen_univ.prod ch.isOpen) isOpen_compl_singleton
  obtain ⟨u, v, hu, -, h0u, hKWv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) hKWc hO
    (by
      rintro ⟨s, y⟩ ⟨hs, hy⟩
      rw [mem_singleton_iff] at hs; subst hs
      exact ⟨⟨mem_univ _, hKWU hy⟩, hG0 y hy⟩)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.mp hu 0 (h0u rfl)
  have hδ : 0 < ε / 2 := half_pos hε
  have hball : Metric.closedBall (0 : ℝ) (ε / 2) ⊆ u :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεu
  have hne : ∀ s ∈ Metric.closedBall (0 : ℝ) (ε / 2), ∀ y ∈ KW, gdens ch W b s y ≠ 0 :=
    fun s hs y hy => by
      have h := (huv (show (s, y) ∈ u ×ˢ v from ⟨hball hs, hKWv hy⟩)).2
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff] at h
      exact h
  -- off `KW`, the deformation does not move the chart near `y`
  have hoff : ∀ y ∈ ch.U, y ∉ KW → ∀ a, gB ch W b a y = 0 := by
    intro y hy hyKW a
    refine gB_eq_zero_of_eventually b ?_ a
    filter_upwards [(ch.isOpen.sdiff hKWc.isClosed).mem_nhds ⟨hy, hyKW⟩] with y' hy'
    exact hKW0 y' hy'.1 hy'.2
  have hw : ContinuousOn (fun y => χ (ch.φ y)) K :=
    (hχ.comp_continuousOn ch.contDiff.continuousOn).mono hKU
  refine hasDerivAt_setIntegral_of_compact ch.isOpen.measurableSet hKc hKU hw
    (fun y hy hyK => hK0 y hy hyK) hδ ?_ ?_ ?_
  · intro s _
    have h1 : ContinuousOn (fun y : E => ((s, y) : ℝ × E)) ch.U :=
      (continuous_const.prodMk continuous_id).continuousOn
    have h2 := hgc.comp h1 (fun y hy => (⟨mem_univ _, hy⟩ : (s, y) ∈ univ ×ˢ ch.U))
    have h3 : ContinuousOn (fun y => gdens ch W b s y) ch.U := h2
    exact h3.norm.mono hKU
  · intro s hs y hyK
    by_cases hy : y ∈ KW
    · exact hasDerivAt_norm_gdens b (hne s (Metric.ball_subset_closedBall hs) y hy)
    · have h := hoff y (hKU hyK) hy
      have e : (fun s => ‖gdens ch W b s y‖) = fun _ => ‖gdens ch W b 0 y‖ := by
        funext s; rw [gdens_eq_of_gB_zero b h]
      rw [e, pdensDeriv_eq_zero_of_gB_zero b h]
      exact hasDerivAt_const _ _
  · intro q hq
    obtain ⟨hs, hyK⟩ := hq
    refine ContinuousAt.continuousWithinAt ?_
    have hqU : univ ×ˢ ch.U ∈ 𝓝 q := (isOpen_univ.prod ch.isOpen).mem_nhds ⟨mem_univ _, hKU hyK⟩
    by_cases hy : q.2 ∈ KW
    · have hg := hgc.continuousAt hqU
      have hg' := hgc'.continuousAt hqU
      have hq0 : gdens ch W b q.1 q.2 ≠ 0 := hne q.1 hs q.2 hy
      exact (Complex.continuous_re.continuousAt.comp (hg.inner hg')).div hg.norm
        (norm_ne_zero_iff.mpr hq0)
    · have hev : ∀ᶠ q' in 𝓝 q, pdensDeriv ch W b q'.1 q'.2 = 0 := by
        have hopen : IsOpen ((univ : Set ℝ) ×ˢ (ch.U \ KW)) := isOpen_univ.prod (ch.isOpen.sdiff hKWc.isClosed)
        filter_upwards [hopen.mem_nhds ⟨mem_univ _, hKU hyK, hy⟩] with q' hq'
        exact pdensDeriv_eq_zero_of_gB_zero b (hoff q'.2 hq'.2.1 hq'.2.2) q'.1
      exact (continuousAt_const (y := (0 : ℝ))).congr (by
        filter_upwards [hev] with q' hq'; exact hq'.symm)


/-- **(V1) for the perimeter, noncharacteristic part** (CKL-JS Proposition 2.6; the case of
CKL-JS Proposition 2.7 "`W` supported in a noncharacteristic part"): if in every chart `W ∘ φ_ℓ`
vanishes outside a compact set of noncharacteristic points (`N_H ≠ 0`), then `s ↦ P_c(Id + sW)` is
differentiable at `0`, with derivative `Σ_ℓ ∫ υ_ℓ ⟨Ĝ, ∂_s G⟩` under the integral sign. -/
theorem hasDerivAt_Pc_affFam_reg [FiniteDimensional ℝ E]
    (b : Module.Basis (Fin 𝔪) ℝ E) {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N)
    {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W)
    (hreg : ∀ i ∈ σ.s, ∃ KW, IsCompact KW ∧ KW ⊆ (c i).U ∧
      (∀ y ∈ (c i).U, y ∉ KW → W ((c i).φ y) = 0) ∧ ∀ y ∈ KW, (N ((c i).φ y)).1 ≠ 0) :
    HasDerivAt (fun s => σ.Pc b (affFam W s))
      (∑ i ∈ σ.s, ∫ y in (c i).U, σ.χ i ((c i).φ y) * pdensDeriv (c i) W b 0 y ∂b.addHaar) 0 := by
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hfun : (fun s => σ.Pc b (affFam W s)) = fun s => ∑ i ∈ σ.s, ∫ y in (c i).U,
      σ.χ i ((c i).φ y) * ‖gdens (c i) W b s y‖ ∂b.addHaar := by
    funext s
    refine Finset.sum_congr rfl fun i _ => ?_
    refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
    rw [cofG_affFam b hWd hy]
  rw [hfun]
  refine HasDerivAt.fun_sum fun i hi => ?_
  obtain ⟨K, hKc, hKU, hK0⟩ := σ.compactSupport i hi
  obtain ⟨KW, hKWc, hKWU, hKW0, hKWreg⟩ := hreg i hi
  exact hasDerivAt_chart_Pc b (hN.chart i) hW (σ.continuous i) hKc hKU hK0 hKWc hKWU hKW0 hKWreg

end HPerimeterData

end PansuC2
