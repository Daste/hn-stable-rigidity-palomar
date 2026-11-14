/-
Partitions of unity of an atlas hypersurface (`HPerimeterData`): the chart-wise integral `∫_Σ f dσ_H`
and its basic properties, and the perimeter `P₀(Σ) = σ_H(Σ)` (setting of CKL-RIG §3–4).
-/
module

public import PansuC2.HorizontalFrame

@[expose] public section

open Complex Filter Topology Set MeasureTheory

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

/-! ### The density of `σ_H` in a chart -/

section Density

variable {S : Set (V × ℝ)} {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-- The frame coordinates `(v_H, Θ(v))` of a tangent vector, as a linear map. -/
def frameLin (p : V × ℝ) : (V × ℝ) →ₗ[ℝ] (V × ℝ) where
  toFun v := (v.1, Θc p v)
  map_add' v w := by ext <;> simp [Θc, rip_add_right]; ring
  map_smul' c v := by ext <;> simp [Θc, rip_rsmul_right]; ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma frameLin_injective (p : V × ℝ) : Function.Injective (frameLin p) := by
  intro v w h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [frameLin, LinearMap.coe_mk, AddHom.coe_mk, Θc] at h1 h2
  rw [h1] at h2
  exact Prod.ext h1 (by linarith)

/-- The `g₁`-Gram matrix of the chart vectors `dφ_y(b_k)`: `g₁` is the Euclidean inner product of
the frame coordinates (`WithLp 2 (V × ℝ)`). -/
def gramC (ch : C2Chart E S) (b : Module.Basis ι' ℝ E) (y : E) : Matrix ι' ι' ℝ :=
  Matrix.gram ℝ fun k => WithLp.toLp 2 (frameLin (ch.φ y) (fderiv ℝ ch.φ y (b k)))

omit [Fintype ι'] [DecidableEq ι'] in
/-- Sanity check: the entries of `gramC` are `g₁(dφ b_k, dφ b_l)`. -/
lemma gramC_apply (ch : C2Chart E S) (b : Module.Basis ι' ℝ E) (y : E) (k l : ι') :
    gramC ch b y k l = g1 (Heis.ofProd (ch.φ y)) (fderiv ℝ ch.φ y (b k)) (fderiv ℝ ch.φ y (b l)) := by
  simp only [gramC, Matrix.gram_apply, WithLp.prod_inner_apply, frameLin, LinearMap.coe_mk,
    AddHom.coe_mk]
  show inner ℝ (fderiv ℝ ch.φ y (b k)).1 (fderiv ℝ ch.φ y (b l)).1 +
      inner ℝ (Θc (ch.φ y) (fderiv ℝ ch.φ y (b k))) (Θc (ch.φ y) (fderiv ℝ ch.φ y (b l))) =
    rip (fderiv ℝ ch.φ y (b k)).1 (fderiv ℝ ch.φ y (b l)).1 +
      Θc (ch.φ y) (fderiv ℝ ch.φ y (b k)) * Θc (ch.φ y) (fderiv ℝ ch.φ y (b l))
  rw [← rip_eq_real_inner]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The density of `σ_H = |N_H| σ₁` in the chart, with respect to `b.addHaar`:
`|N_H(φ y)| √det(g₁(dφ_y b_k, dφ_y b_l))` ("Measures": `σ₁` is the `g₁`-area measure,
`σ_H = cos u σ₁` with `cos u = |N_H|`). -/
def sigmaHDensity (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (b : Module.Basis ι' ℝ E) (y : E) : ℝ :=
  ‖(N (ch.φ y)).1‖ * Real.sqrt (gramC ch b y).det

variable {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

lemma sigmaHDensity_nonneg (b : Module.Basis ι' ℝ E) (y : E) : 0 ≤ sigmaHDensity ch N b y :=
  mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

lemma sigmaHDensity_eq_zero (b : Module.Basis ι' ℝ E) {y : E} (h : (N (ch.φ y)).1 = 0) :
    sigmaHDensity ch N b y = 0 := by
  simp [sigmaHDensity, h]

lemma continuousOn_sigmaHDensity (hN : ChartNormal ch N) (b : Module.Basis ι' ℝ E) :
    ContinuousOn (sigmaHDensity ch N b) ch.U := by
  have hφ : ContinuousOn ch.φ ch.U := ch.contDiff.continuousOn
  have hD : ContinuousOn (fderiv ℝ ch.φ) ch.U :=
    ch.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen (by norm_num)
  have hNφ : ContinuousOn (fun y => (N (ch.φ y)).1) ch.U := hN.contDiff.continuousOn.fst
  have hv : ∀ k, ContinuousOn (fun y => WithLp.toLp 2 (frameLin (ch.φ y) (fderiv ℝ ch.φ y (b k))))
      ch.U := by
    intro k
    refine (WithLp.prod_continuous_toLp 2 V ℝ).comp_continuousOn ?_
    have hd : ContinuousOn (fun y => fderiv ℝ ch.φ y (b k)) ch.U :=
      hD.clm_apply continuousOn_const
    refine hd.fst.prodMk ?_
    show ContinuousOn (fun y => Θc (ch.φ y) (fderiv ℝ ch.φ y (b k))) ch.U
    intro y hy
    exact (continuousAt_Θc (hφ.continuousAt (ch.isOpen.mem_nhds hy))
      ((hd.continuousAt (ch.isOpen.mem_nhds hy)))).continuousWithinAt
  have hG : ContinuousOn (gramC ch b) ch.U := by
    refine continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun l => ?_
    simp only [gramC, Matrix.gram_apply]
    exact (hv k).inner (hv l)
  have hdet : ContinuousOn (fun y => (gramC ch b y).det) ch.U :=
    (continuous_id.matrix_det).comp_continuousOn hG
  exact hNφ.norm.mul (Real.continuous_sqrt.comp_continuousOn hdet)

lemma sigmaHDensity_pos [FiniteDimensional ℂ V] [FiniteDimensional ℝ E]
    (b : Module.Basis ι' ℝ E) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    0 < sigmaHDensity ch N b y := by
  have hli : LinearIndependent ℝ
      (fun k => WithLp.toLp 2 (frameLin (ch.φ y) (fderiv ℝ ch.φ y (b k)))) := by
    set f : E →ₗ[ℝ] WithLp 2 (V × ℝ) := (WithLp.linearEquiv 2 ℝ (V × ℝ)).symm.toLinearMap ∘ₗ
      frameLin (ch.φ y) ∘ₗ (fderiv ℝ ch.φ y : E →ₗ[ℝ] V × ℝ)
    have hf : LinearMap.ker f = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      exact (WithLp.linearEquiv 2 ℝ (V × ℝ)).symm.injective.comp
        ((frameLin_injective _).comp (ch.immersion y hy))
    exact b.linearIndependent.map' f hf
  have hdet : 0 < (gramC ch b y).det := (Matrix.posDef_gram_of_linearIndependent hli).det_pos
  exact mul_pos (norm_pos_iff.mpr hreg) (Real.sqrt_pos.mpr hdet)

end Density

/-! ### Integrals over `Σ` with respect to `σ_H` -/

/-- A finite partition of unity `(χ_i)_{i ∈ s}` on `S`, subordinate to injective charts of the atlas,
and a basis `b` of `E` (normalizing the Haar measure `b.addHaar` and the Gram determinants).
With it, `∫_Σ f dσ_H = Σ_{i ∈ s} ∫_{U_i} χ_i(φ_i y) f(φ_i y) ρ_i(y) d(b.addHaar)(y)`,
`ρ_i = sigmaHDensity` (area formula in each chart).
The partition is subordinate in the usual (strong) sense: `spt(χ_i ∘ φ_i) ⋐ U_i`, i.e. `χ_i ∘ φ_i`
vanishes on `U_i` outside a compact subset of `U_i` (`compactSupport`; CKL-JS §2, `𝒦 = spt υ_ℓ`). -/
structure HPerimeterData (S : Set (V × ℝ)) {ι : Type*} (c : ι → C2Chart E S) where
  s : Finset ι
  χ : ι → V × ℝ → ℝ
  continuous : ∀ i, Continuous (χ i)
  nonneg : ∀ i p, 0 ≤ χ i p
  sum_eq_one : ∀ p ∈ S, ∑ i ∈ s, χ i p = 1
  support : ∀ i ∈ s, ∀ p ∈ S, χ i p ≠ 0 → p ∈ (c i).φ '' (c i).U
  injOn : ∀ i ∈ s, InjOn (c i).φ (c i).U
  compactSupport : ∀ i ∈ s, ∃ K, IsCompact K ∧ K ⊆ (c i).U ∧
    ∀ y ∈ (c i).U, y ∉ K → χ i ((c i).φ y) = 0
  basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E

namespace HPerimeterData

variable {S : Set (V × ℝ)} {ι : Type*} {c : ι → C2Chart E S} [MeasurableSpace E] [BorelSpace E]
  (σ : HPerimeterData S c) (N : V × ℝ → V × ℝ)

/-- The weight `χ_i(φ_i y) ρ_i(y)` of chart `i`. -/
def weight (i : ι) (y : E) : ℝ := σ.χ i ((c i).φ y) * sigmaHDensity (c i) N σ.basis y

/-- `∫_Σ f dσ_H` for a chart-wise integrand `f i y = f(φ_i(y))`. -/
def integral (f : ι → E → ℝ) : ℝ :=
  ∑ i ∈ σ.s, ∫ y in (c i).U, σ.weight N i y * f i y ∂σ.basis.addHaar

/-- `f ∈ L¹(σ_H)` (in every chart of the partition). -/
def Integrable (f : ι → E → ℝ) : Prop :=
  ∀ i ∈ σ.s, IntegrableOn (fun y => σ.weight N i y * f i y) (c i).U σ.basis.addHaar

variable {σ N}

omit [MeasurableSpace E] [BorelSpace E] in
lemma weight_nonneg (i : ι) (y : E) : 0 ≤ σ.weight N i y :=
  mul_nonneg (σ.nonneg _ _) (sigmaHDensity_nonneg _ _)

omit [MeasurableSpace E] [BorelSpace E] in
lemma weight_eq_zero {i : ι} {y : E} (h : (N ((c i).φ y)).1 = 0) : σ.weight N i y = 0 := by
  simp [weight, sigmaHDensity_eq_zero _ h]

omit [MeasurableSpace E] [BorelSpace E] in
lemma continuousOn_weight (hN : IsUnitNormal S c N) (i : ι) :
    ContinuousOn (σ.weight N i) (c i).U :=
  ((σ.continuous i).comp_continuousOn (c i).contDiff.continuousOn).mul
    (continuousOn_sigmaHDensity (hN.chart i) σ.basis)

lemma integral_nonneg {f : ι → E → ℝ}
    (hf : ∀ i ∈ σ.s, ∀ y ∈ (c i).U, (N ((c i).φ y)).1 ≠ 0 → 0 ≤ f i y) :
    0 ≤ σ.integral N f := by
  refine Finset.sum_nonneg fun i hi => setIntegral_nonneg (c i).isOpen.measurableSet fun y hy => ?_
  by_cases h : (N ((c i).φ y)).1 = 0
  · rw [weight_eq_zero h, zero_mul]
  · exact mul_nonneg (weight_nonneg i y) (hf i hi y hy h)

/-- Linearity: if `w k = a (w f) + b (w g) + d (w h)` on every chart (it suffices at
noncharacteristic points, since `w = 0` elsewhere), then `∫k = a∫f + b∫g + d∫h`. -/
lemma integral_lincomb {f g h k : ι → E → ℝ} (a b d : ℝ) (hf : σ.Integrable N f)
    (hg : σ.Integrable N g) (hh : σ.Integrable N h)
    (hk : ∀ i ∈ σ.s, ∀ y ∈ (c i).U, (N ((c i).φ y)).1 ≠ 0 →
      k i y = a * f i y + b * g i y + d * h i y) :
    σ.integral N k = a * σ.integral N f + b * σ.integral N g + d * σ.integral N h := by
  simp only [integral, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e : ∫ y in (c i).U, σ.weight N i y * k i y ∂σ.basis.addHaar =
      ∫ y in (c i).U, (a * (σ.weight N i y * f i y) + b * (σ.weight N i y * g i y) +
        d * (σ.weight N i y * h i y)) ∂σ.basis.addHaar := by
    refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
    by_cases h0 : (N ((c i).φ y)).1 = 0
    · simp [weight_eq_zero h0]
    · rw [hk i hi y hy h0]; ring
  have i1 := (hf i hi).const_mul a
  have i2 := (hg i hi).const_mul b
  have i3 := (hh i hi).const_mul d
  rw [e, integral_add (f := fun y => a * (σ.weight N i y * f i y) + b * (σ.weight N i y * g i y))
    (g := fun y => d * (σ.weight N i y * h i y)) (i1.add i2) i3,
    integral_add (f := fun y => a * (σ.weight N i y * f i y))
    (g := fun y => b * (σ.weight N i y * g i y)) i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul]

lemma integral_mono {f g : ι → E → ℝ} (hf : σ.Integrable N f) (hg : σ.Integrable N g)
    (hfg : ∀ i ∈ σ.s, ∀ y ∈ (c i).U, (N ((c i).φ y)).1 ≠ 0 → f i y ≤ g i y) :
    σ.integral N f ≤ σ.integral N g := by
  refine Finset.sum_le_sum fun i hi => setIntegral_mono_on (hf i hi) (hg i hi)
    (c i).isOpen.measurableSet fun y hy => ?_
  by_cases h0 : (N ((c i).φ y)).1 = 0
  · simp [weight_eq_zero h0]
  · exact mul_le_mul_of_nonneg_left (hfg i hi y hy h0) (weight_nonneg i y)

omit [NormedSpace ℝ E] in
/-- A set integral of a nonnegative integrable function which is positive near a point of the
(open) domain is positive. -/
lemma setIntegral_pos_of_eventually {μ : Measure E} [μ.IsOpenPosMeasure] {U : Set E}
    (hU : IsOpen U) {g : E → ℝ} (hg0 : ∀ y ∈ U, 0 ≤ g y) (hint : IntegrableOn g U μ) {y1 : E}
    (hy1 : y1 ∈ U) (hpos : ∀ᶠ y in 𝓝 y1, 0 < g y) : 0 < ∫ y in U, g y ∂μ := by
  have hae : 0 ≤ᵐ[μ.restrict U] g :=
    (ae_restrict_iff' hU.measurableSet).mpr (Eventually.of_forall hg0)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hae hint]
  obtain ⟨O, hO, hOopen, hy1O⟩ := eventually_nhds_iff.mp (hpos.and (hU.mem_nhds hy1))
  have hsub : O ⊆ Function.support g ∩ U := fun y hy =>
    ⟨(hO y hy).1.ne', (hO y hy).2⟩
  exact (hOopen.measure_pos μ ⟨y1, hy1O⟩).trans_le (measure_mono hsub)

/-- One chart term is positive ⇒ the integral is positive. -/
lemma integral_pos_of_chart {f : ι → E → ℝ} (hf : σ.Integrable N f)
    (hf0 : ∀ i ∈ σ.s, ∀ y ∈ (c i).U, (N ((c i).φ y)).1 ≠ 0 → 0 ≤ f i y)
    {i : ι} (hi : i ∈ σ.s) {y1 : E} (hy1 : y1 ∈ (c i).U)
    (hpos : ∀ᶠ y in 𝓝 y1, 0 < σ.weight N i y * f i y) : 0 < σ.integral N f := by
  have hnn : ∀ j ∈ σ.s, ∀ y ∈ (c j).U, 0 ≤ σ.weight N j y * f j y := by
    intro j hj y hy
    by_cases h0 : (N ((c j).φ y)).1 = 0
    · simp [weight_eq_zero h0]
    · exact mul_nonneg (weight_nonneg j y) (hf0 j hj y hy h0)
  have hterm := setIntegral_pos_of_eventually (μ := σ.basis.addHaar) (c i).isOpen (hnn i hi)
    (hf i hi) hy1 hpos
  refine hterm.trans_le ?_
  exact Finset.single_le_sum (f := fun j => ∫ y in (c j).U, σ.weight N j y * f j y ∂σ.basis.addHaar)
    (fun j hj => setIntegral_nonneg (c j).isOpen.measurableSet (hnn j hj)) hi

/-- Cauchy–Schwarz for `σ_H`: `(∫g)² ≤ (∫1)(∫g²)`. -/
lemma integral_sq_le {g : ι → E → ℝ} (h1 : σ.Integrable N fun _ _ => 1) (hg : σ.Integrable N g)
    (hg2 : σ.Integrable N fun i y => g i y ^ 2) (hP : 0 < σ.integral N fun _ _ => 1) :
    σ.integral N g ^ 2 ≤ (σ.integral N fun _ _ => 1) * σ.integral N fun i y => g i y ^ 2 := by
  set A := σ.integral N fun i y => g i y ^ 2
  set B := σ.integral N g
  set C := σ.integral N fun _ _ => 1
  have key : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    intro t
    have e := integral_lincomb (σ := σ) (N := N) (k := fun i y => (g i y - t) ^ 2) 1 (-2 * t) (t ^ 2)
      hg2 hg h1 (fun i _ y _ _ => by ring)
    have hnn : 0 ≤ σ.integral N fun i y => (g i y - t) ^ 2 :=
      integral_nonneg fun i _ y _ _ => sq_nonneg _
    rw [e] at hnn
    linarith
  have := key (B / C)
  have hC : C ≠ 0 := hP.ne'
  have e2 : A - 2 * (B / C) * B + (B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
    field_simp; ring
  rw [e2] at this
  have := (div_nonneg_iff.mp this)
  rcases this with ⟨h, _⟩ | ⟨_, h⟩
  · nlinarith
  · exact absurd h (not_le.mpr hP)

/-! ### The integrated quantities of -/

variable [FiniteDimensional ℂ V] (σ N)

/-- `P₀(Σ) = σ_H(Σ)`. -/
def P0 : ℝ := σ.integral N fun _ _ => 1
