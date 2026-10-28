/-
CKL-RIG Theorem 1.1 , conditional on the analytic inputs.

The hypersurface is modelled as in `ZeroEnergy.lean` (compact `S ⊆ V × ℝ` with an atlas of
`C2Chart`s and a `C¹` unit normal). Integrals over `Σ` with respect to the horizontal perimeter
measure `σ_H = cos u σ₁ = |N_H| σ₁` are written with a partition of unity `(χ_i)` subordinate to
injective charts and the chart densities of `σ_H` (`sigmaHDensity`: `|N_H| √det(g₁-Gram of dφ)` with
respect to the Haar measure `b.addHaar` normalized by a basis `b` of `E`) — `HPerimeterData`.
The densities `𝔢`, `|E_u|²`, `|∇^H_Σ u|²`, `Zu`, `F`, `H₀` are the chart quantities of
`HorizontalFrame.lean`.

The second variation and the weak (distributional) identities of and CKL-JS §2 are not
constructed; they enter as the fields of `RigidityInputs`, each one a statement of the informal proof (CKL-RIG §3–4).
-/
module

public import PansuC2.HorizontalFrame
public import PansuC2.Critical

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
/-- `I_F = ∫_Σ F dσ_H`, `F = 1 + u tan u` (CKL-RIG Lemma 3.4). -/
def IF : ℝ := σ.integral N fun i y => FC (c i) N y
/-- `β = ∫_Σ (Zu + 1) dσ_H` (CKL-RIG Lemma 3.4). -/
def beta : ℝ := σ.integral N fun i y => ZuC (c i) N y + 1
/-- The centre energy `𝓔 = ∫_Σ 𝔢 dσ_H` (before the square identity for the centre energy). -/
def cEnergy : ℝ := σ.integral N fun i y => centreEnergyC (c i) N y
/-- `∫_Σ |E_u|² dσ_H`. -/
def IEu : ℝ := σ.integral N fun i y => EuSqC (c i) N y
/-- `∫_Σ |∇^H_Σ u|² dσ_H`. -/
def IgradU : ℝ := σ.integral N fun i y => gradUSqC (c i) N y

/-- The scalar `𝒬(X_F,X_F)` of CKL-RIG Theorem 4.1 in Step-2 form (with `c_* = 4n²/((2n+1)P₀)`,
CKL-RIG Proposition 3.2, and `δV[X_F] = I_F`): `−𝓔 − ∫|∇^H_Σ u|² − 2n P₀(Σ) + 4n²/((2n+1)P₀(Σ)) I_F²`.
With CKL-RIG Proposition 4.4 this equals `−(𝓔 + ∫|E_u|²) + β²/((2n+1)P₀(Σ))` (`centreQ_eq`). -/
def centreQ : ℝ :=
  -σ.cEnergy N - σ.IgradU N - 2 * (Module.finrank ℂ V : ℝ) * σ.P0 N +
    4 * (Module.finrank ℂ V : ℝ) ^ 2 / ((2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N) * σ.IF N ^ 2

end HPerimeterData

/-! ### Restricting charts -/

/-- The restriction of a chart to an open subset of its domain. -/
def C2Chart.restrict {S : Set (V × ℝ)} (ch : C2Chart E S) (O : Set E) (hO : IsOpen O)
    (hOU : O ⊆ ch.U) : C2Chart E S where
  U := O
  φ := ch.φ
  isOpen := hO
  contDiff := ch.contDiff.mono hOU
  immersion y hy := ch.immersion y (hOU hy)
  mapsTo := ch.mapsTo.mono_left hOU
  nhds_image y hy W hW := ch.nhds_image y (hOU hy) W hW

/-- `H₀ ≡ h` on `Σ_reg`, chart by chart. -/
def HZeroEq [FiniteDimensional ℂ V] {S : Set (V × ℝ)} {ι : Type*} (c : ι → C2Chart E S) (N : V × ℝ → V × ℝ) (h : ℝ) :
    Prop :=
  ∀ i, ∀ y ∈ (c i).U, (N ((c i).φ y)).1 ≠ 0 → H0C (c i) N y = h

/-! ### The analytic inputs -/

/-- The decomposition of CKL-RIG Theorem 4.1, Step 2, into three statements
(documentation of the combined identity `RigidityInputs.step2`; `IFLF = ∫_Σ F·LF dσ_H`):
* CKL-RIG Proposition 3.3, integrated: `∫ F·LF = ∫ j^H + ∫ div^H_Σ(u∇^H_Σ u)`;
* CKL-RIG Proposition 4.3 (CKL-RIG (4.8), weakly CKL-RIG Lemma 4.2 / the Codazzi contraction for C³ hypersurfaces), integrated:
  `∫ j^H = −𝓔 − ∫|∇^H_Σ u|² − 2n P₀(Σ) + ∫ div^H_Σ Y_ω` (pointwise algebra:
  `LocalData.local_identity`);
* CKL-RIG Lemma B.1 (`n ≥ 2`), applied to `Y_ω + u∇^H_Σ u`:
  `∫ div^H_Σ(u∇^H_Σ u) + ∫ div^H_Σ Y_ω = 0`.
All three are stated under `H₀ ≡ 2n` on `Σ_reg`. Only their consequence `Step2Data.step2` is used. -/
structure Step2Data [FiniteDimensional ℂ V] [MeasurableSpace E] [BorelSpace E]
    {S : Set (V × ℝ)} {ι : Type*} (c : ι → C2Chart E S) (N : V × ℝ → V × ℝ)
    (σ : HPerimeterData S c) (IFLF : ℝ) where
  /-- `∫_Σ j^H dσ_H`. -/
  IjH : ℝ
  /-- `∫_Σ div^H_Σ(u ∇^H_Σ u) dσ_H`. -/
  IdivU : ℝ
  /-- `∫_Σ div^H_Σ Y_ω dσ_H`, `Y_ω = ω(E_𝔖 − (H₀−2n)Id)Z`. -/
  IdivY : ℝ
  /-- CKL-RIG Proposition 3.3, integrated. -/
  LF_d : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)) → IFLF = IjH + IdivU
  /-- CKL-RIG Proposition 4.3, integrated. -/
  local_id : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)) →
    IjH = -σ.cEnergy N - σ.IgradU N - 2 * (Module.finrank ℂ V : ℝ) * σ.P0 N + IdivY
  /-- CKL-RIG Lemma B.1. -/
  div_ext : IdivU + IdivY = 0

/-- CKL-RIG Theorem 4.1, Step 2 (combined): under `H₀ ≡ 2n`,
`∫ F·LF = −𝓔 − ∫|∇^H_Σ u|² − 2n P₀(Σ)`. -/
theorem Step2Data.step2 [FiniteDimensional ℂ V] [MeasurableSpace E] [BorelSpace E]
    {S : Set (V × ℝ)} {ι : Type*} {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ}
    {σ : HPerimeterData S c} {IFLF : ℝ} (D : Step2Data c N σ IFLF) :
    HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)) →
      IFLF = -σ.cEnergy N - σ.IgradU N - 2 * (Module.finrank ℂ V : ℝ) * σ.P0 N := fun h => by
  rw [D.LF_d h, D.local_id h]; linarith [D.div_ext]

/-- The analytic inputs of CKL-RIG Theorem 1.1, for a hypersurface `S` with atlas `c`, unit normal `N`
and partition data `σ` (`n = dim_ℂ V`, all integrals with respect to `σ_H`). The second variation is
an abstract symmetric bilinear form `Hess = Hess_{2n}` on an abstract space `M` of `C¹` fields
(`StabData`, which also records CKL-RIG Proposition 3.2: `Hess(Dil, W) = −h δV[W]`); the weak quantity
`∫ F·LF` is the real number `IFLF`. Each field is one statement of the informal proof (references in the
docstrings).

**Caveat.** `M`, `stab`, `XF` are not tied to `S`: "volume-preserving stable" is nominal here. Given
the concrete fields, the abstract part (`stab`, `XF`, `stable`, `mult`, `dV_Dil`, `dV_XF`,
`IFLF`, `hess_XF`, `step2`) is *equivalent* to the single scalar inequality
`0 ≤ HPerimeterData.centreQ` (`RigidityInputs.centreQ_nonneg` and `RigidityInputs.ofInequality`). -/
structure RigidityInputs [FiniteDimensional ℂ V] [MeasurableSpace E] [BorelSpace E]
    (M : Type*) [AddCommGroup M] [Module ℝ M] {S : Set (V × ℝ)} {ι : Type*}
    (c : ι → C2Chart E S) (N : V × ℝ → V × ℝ) (σ : HPerimeterData S c) where
  /-- `Hess = Hess_h`, `δV`, `Dil`, `h`; includes CKL-RIG Proposition 3.2 `Hess(Dil,W) = −h δV[W]`
  (from (V2)–(V3) and homogeneity) and `δV[Dil] > 0`. -/
  stab : StabData M
  /-- The test field `X_F` (CKL-RIG Lemma 3.4: a `C¹` field). -/
  XF : M
  /-- CKL-RIG Proposition 3.2: a volume-preserving stable boundary is connected. -/
  connected : IsConnected S
  /-- Volume-preserving stability, in the form of CKL-RIG Lemma 3.1:
  `Hess_h(W,W) ≥ 0` for every `C¹` field `W` with `δV[W] = 0`. -/
  stable : ∀ W, stab.δV W = 0 → 0 ≤ stab.Hess W W
  /-- CKL-RIG Lemma 3.1 and the normalization H₀ = 2n by a dilation: the multiplier is the constant value `h = 2n` of `H₀`. -/
  mult : stab.h = 2 * (Module.finrank ℂ V : ℝ)
  /-- CKL-RIG Lemma 3.1 (homogeneity): `δV[Dil] = (2n+2)|Ω| = (2n+1)P₀(Σ)/h`, with `h = 2n`. -/
  dV_Dil : stab.δV stab.D =
    (2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N / (2 * (Module.finrank ℂ V : ℝ))
  /-- CKL-RIG Lemma 3.4 with φ_W = ⟨W,N⟩/cos u: `δV[X_F] = ∫_Σ φ_{X_F} dσ_H = ∫_Σ F dσ_H = I_F`. -/
  dV_XF : stab.δV XF = σ.IF N
  /-- `∫_Σ F·LF dσ_H` (`LF` in the weak sense of CKL-RIG Proposition 3.3). -/
  IFLF : ℝ
  /-- CKL-RIG Proposition 4.6 (CKL-RIG Theorem 4.1, Step 1): `Hess(X_F,X_F) = ∫_Σ F·LF dσ_H`. -/
  hess_XF : stab.Hess XF XF = IFLF
  /-- CKL-RIG Theorem 4.1, Step 2, after the divergence terms integrate to zero: if `H₀ ≡ 2n` on
  `Σ_reg`, `∫ F·LF = −𝓔 − ∫|∇^H_Σ u|² − 2n P₀(Σ)`. This combines CKL-RIG Proposition 3.3, CKL-RIG Proposition 4.3
  (weakly: CKL-RIG Lemma 4.2) and CKL-RIG Lemma B.1 (`n ≥ 2`, applied to
  `Y_ω + u∇^H_Σ u`); see `Step2Data` and `Step2Data.step2` for the decomposition. -/
  step2 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)) →
    IFLF = -σ.cEnergy N - σ.IgradU N - 2 * (Module.finrank ℂ V : ℝ) * σ.P0 N
  /-- CKL-RIG Proposition 4.4 (CKL-RIG Lemma 3.4): `2n I_F = (2n+1)P₀(Σ) − β`. -/
  flux : 2 * (Module.finrank ℂ V : ℝ) * σ.IF N =
    (2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N - σ.beta N
  /-- Finiteness: `P₀(Σ) < ∞`. -/
  int_one : σ.Integrable N fun _ _ => 1
  /-- Finiteness (CKL-RIG Lemma 3.4): `I_F < ∞` (guards the junk value of `∫`; not used). -/
  int_F : σ.Integrable N fun i y => FC (c i) N y
  /-- Finiteness (CKL-RIG Lemma 3.4): `β < ∞`. -/
  int_beta : σ.Integrable N fun i y => ZuC (c i) N y + 1
  /-- Finiteness (CKL-RIG Theorem 4.1): `𝓔 < ∞`. -/
  int_energy : σ.Integrable N fun i y => centreEnergyC (c i) N y
  /-- Finiteness (CKL-RIG Theorem 4.1): `∫|E_u|² < ∞`. -/
  int_Eu : σ.Integrable N fun i y => EuSqC (c i) N y

/-! ### Steps of the proof -/

namespace HPerimeterData

variable {S : Set (V × ℝ)} {ι : Type*} {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ}
  [MeasurableSpace E] [BorelSpace E] (σ : HPerimeterData S c)

omit [MeasurableSpace E] [BorelSpace E] in
lemma exists_pos {p : V × ℝ} (hp : p ∈ S) : ∃ i ∈ σ.s, 0 < σ.χ i p := by
  by_contra h
  push Not at h
  have := Finset.sum_nonpos h
  rw [σ.sum_eq_one p hp] at this
  norm_num at this

variable [FiniteDimensional ℂ V] [FiniteDimensional ℝ E]

/-- `P₀(Σ) > 0`: every chart contains noncharacteristic points (density of the noncharacteristic part). -/
theorem P0_pos (hV : 0 < Module.finrank ℂ V) (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hne : S.Nonempty) (hN : IsUnitNormal S c N) (h1 : σ.Integrable N fun _ _ => 1) :
    0 < σ.P0 N := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨i, hi, hχ⟩ := σ.exists_pos hp
  obtain ⟨y, hy, rfl⟩ := σ.support i hi _ hp hχ.ne'
  have hU : (c i).U ∈ 𝓝 y := (c i).isOpen.mem_nhds hy
  have hχc : ∀ᶠ y' in 𝓝 y, 0 < σ.χ i ((c i).φ y') :=
    ((σ.continuous i).continuousAt.comp ((c i).contDiff.continuousOn.continuousAt hU)).eventually
      (lt_mem_nhds hχ)
  have hfreq : ∃ᶠ y' in 𝓝 y, ¬ ∀ v, Θc ((c i).φ y') (fderiv ℝ (c i).φ y' v) = 0 := by
    rw [← not_eventually]
    intro h
    exact char_interior hV hE ((c i).contDiff.contDiffAt hU) ((c i).immersion y hy) h
  obtain ⟨y', hreg', hy'U, hχ'⟩ := (hfreq.and_eventually ((Filter.eventually_mem_set.mpr hU).and hχc)).exists
  push Not at hreg'
  have h0 := normal_H_ne_zero hN.unit (hN.normal i) hy'U hreg'
  have hw : 0 < σ.weight N i y' :=
    mul_pos hχ' (sigmaHDensity_pos σ.basis hy'U h0)
  have hwc : ContinuousAt (σ.weight N i) y' :=
    (σ.continuousOn_weight hN i).continuousAt ((c i).isOpen.mem_nhds hy'U)
  refine σ.integral_pos_of_chart h1 (fun _ _ _ _ _ => zero_le_one) hi hy'U ?_
  filter_upwards [hwc.eventually (lt_mem_nhds hw)] with z hz
  rwa [mul_one]

/-- `𝓔 ≤ 0` forces the zero-energy condition at every noncharacteristic point where some `χ_i > 0`
("`𝔢 ≡ 0` on `Σ_reg` by continuity", CKL-RIG Theorem 1.1). -/
theorem zero_condition_of_cEnergy_nonpos (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : IsUnitNormal S c N) (hint : σ.Integrable N fun i y => centreEnergyC (c i) N y)
    (hle : σ.cEnergy N ≤ 0) {i : ι} (hi : i ∈ σ.s) {y : E} (hy : y ∈ (c i).U)
    (hχ : 0 < σ.χ i ((c i).φ y)) (hreg : (N ((c i).φ y)).1 ≠ 0) {v : E}
    (hv : Θc ((c i).φ y) (fderiv ℝ (c i).φ y v) = 0) :
    zDer (c i) N y v = 0 ∧
      uDer (c i) N y v + rip (I • nuC (c i) N y) (fderiv ℝ (c i).φ y v).1 = 0 := by
  by_contra hfail
  have he := centreEnergyC_pos_nhds hE (hN.chart i) hy hreg hv hfail
  have hw : 0 < σ.weight N i y := mul_pos hχ (sigmaHDensity_pos σ.basis hy hreg)
  have hwc : ContinuousAt (σ.weight N i) y :=
    (σ.continuousOn_weight hN i).continuousAt ((c i).isOpen.mem_nhds hy)
  have hpos := σ.integral_pos_of_chart hint
    (fun j _ z _ _ => centreEnergyC_nonneg (ch := c j) (N := N) (y := z)) hi hy
    (by filter_upwards [hwc.eventually (lt_mem_nhds hw), he] with z h1 h2 using mul_pos h1 h2)
  exact absurd hle (not_le.mpr hpos)

/-- `|∇^H_Σ u|² = |E_u|² − 2Zu − 1`, integrated: `∫|∇^H_Σ u|² = ∫|E_u|² − 2β + P₀(Σ)`. -/
theorem IgradU_eq (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : IsUnitNormal S c N)
    (h1 : σ.Integrable N fun _ _ => 1) (hb : σ.Integrable N fun i y => ZuC (c i) N y + 1)
    (hEu : σ.Integrable N fun i y => EuSqC (c i) N y) :
    σ.IgradU N = σ.IEu N - 2 * σ.beta N + σ.P0 N := by
  have := σ.integral_lincomb (N := N) (k := fun i y => gradUSqC (c i) N y) 1 (-2) 1 hEu hb h1
    (fun i _ y hy h0 => by rw [gradUSqC_eq hE (hN.chart i) hy h0]; ring)
  rw [IgradU, IEu, beta, P0, this]; ring

omit [FiniteDimensional ℝ E] in
lemma IEu_nonneg : 0 ≤ σ.IEu N :=
  σ.integral_nonneg fun i _ y _ _ => by unfold EuSqC frameSum; positivity

/-- Cauchy–Schwarz (CKL-RIG Theorem 4.1): `β² ≤ P₀(Σ) ∫|E_u|²`. -/
theorem beta_sq_le (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : IsUnitNormal S c N)
    (h1 : σ.Integrable N fun _ _ => 1) (hb : σ.Integrable N fun i y => ZuC (c i) N y + 1)
    (hEu : σ.Integrable N fun i y => EuSqC (c i) N y) (hP : 0 < σ.P0 N) :
    σ.beta N ^ 2 ≤ σ.P0 N * σ.IEu N := by
  have hbound : ∀ i ∈ σ.s, ∀ y ∈ (c i).U, (N ((c i).φ y)).1 ≠ 0 →
      (ZuC (c i) N y + 1) ^ 2 ≤ EuSqC (c i) N y :=
    fun i _ y hy h0 => ZuC_add_one_sq_le hE (hN.chart i) hy h0
  have hb2 : σ.Integrable N fun i y => (ZuC (c i) N y + 1) ^ 2 := by
    intro i hi
    set w := σ.weight N i
    set g := fun y => ZuC (c i) N y + 1
    have hwg := (hb i hi).aestronglyMeasurable
    have hw := (σ.continuousOn_weight hN i).aestronglyMeasurable (μ := σ.basis.addHaar)
      (c i).isOpen.measurableSet
    have e : (fun y => w y * g y ^ 2) = fun y => (w y * g y) ^ 2 / w y := by
      funext y
      by_cases h : w y = 0
      · simp [h]
      · field_simp
    have hm : AEStronglyMeasurable (fun y => w y * g y ^ 2) (σ.basis.addHaar.restrict (c i).U) := by
      rw [e]
      exact ((hwg.aemeasurable.pow_const 2).div hw.aemeasurable).aestronglyMeasurable
    refine Integrable.mono' (hEu i hi) hm ?_
    refine (ae_restrict_iff' (c i).isOpen.measurableSet).mpr (Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_nonneg i y) (sq_nonneg _))]
    by_cases h0 : (N ((c i).φ y)).1 = 0
    · simp [w, weight_eq_zero h0]
    · exact mul_le_mul_of_nonneg_left (hbound i hi y hy h0) (weight_nonneg i y)
  have hcs := σ.integral_sq_le h1 hb hb2 hP
  have hmono := σ.integral_mono hb2 hEu hbound
  calc σ.beta N ^ 2 ≤ σ.P0 N * σ.integral N (fun i y => (ZuC (c i) N y + 1) ^ 2) := hcs
    _ ≤ σ.P0 N * σ.IEu N := mul_le_mul_of_nonneg_left hmono hP.le

/-- CKL-RIG Theorem 4.1 in the form `𝒬(X_F,X_F) = −∫(𝔢 + |E_u|²) dσ_H + β²/((2n+1)P₀(Σ))`:
with CKL-RIG Proposition 4.4 and `∫|∇^H_Σ u|² = ∫|E_u|² − 2β + P₀`, `centreQ` equals this. -/
theorem centreQ_eq (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : IsUnitNormal S c N)
    (h1 : σ.Integrable N fun _ _ => 1) (hb : σ.Integrable N fun i y => ZuC (c i) N y + 1)
    (hEu : σ.Integrable N fun i y => EuSqC (c i) N y) (hP : 0 < σ.P0 N)
    (hflux : 2 * (Module.finrank ℂ V : ℝ) * σ.IF N =
      (2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N - σ.beta N) :
    σ.centreQ N = -(σ.cEnergy N + σ.IEu N) +
      σ.beta N ^ 2 / ((2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N) := by
  have hg := σ.IgradU_eq hE hN h1 hb hEu
  have hP' : 0 < (2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N := by positivity
  have key : 4 * (Module.finrank ℂ V : ℝ) ^ 2 * σ.IF N ^ 2 =
      ((2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N - σ.beta N) ^ 2 := by
    rw [← hflux]; ring
  unfold centreQ
  rw [hg]
  field_simp
  linear_combination key

end HPerimeterData

/-! ### The abstract inputs reduce to one scalar inequality -/

namespace RigidityInputs

variable [FiniteDimensional ℂ V] [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [AddCommGroup M] [Module ℝ M] {S : Set (V × ℝ)} {ι : Type*}
  {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ} {σ : HPerimeterData S c}

/-- The inputs force `n ≥ 1` and `P₀(Σ) > 0` (from `δV[Dil] = (2n+1)P₀/(2n) > 0`). -/
theorem P0_pos (R : RigidityInputs M c N σ) : 0 < σ.P0 N := by
  have h := R.stab.hD
  rw [R.dV_Dil] at h
  by_contra hP
  push Not at hP
  have : (2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hP
  exact absurd h (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg this (by positivity)))

/-- CKL-RIG Theorem 4.1 Steps 1–2 with CKL-RIG Proposition 3.2: under `H₀ ≡ 2n`,
`𝒬(X_F,X_F) = centreQ`. -/
theorem Q_XF_eq (R : RigidityInputs M c N σ) (hH0 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ))) :
    R.stab.Q R.XF R.XF = σ.centreQ N := by
  have hD := R.stab.hD
  have hP := R.P0_pos
  simp only [StabData.Q, StabData.ccrit, R.mult, R.dV_Dil, R.dV_XF, R.hess_XF, R.step2 hH0,
    HPerimeterData.centreQ]
  rw [R.dV_Dil] at hD
  have hn : (Module.finrank ℂ V : ℝ) ≠ 0 := by
    rintro h0; rw [h0] at hD; simp at hD
  field_simp
  ring

/-- **The inputs imply the scalar inequality** (CKL-RIG Theorem 4.1 + volume-preserving stability):
under `H₀ ≡ 2n`, `0 ≤ −𝓔 − ∫|∇^H_Σ u|² − 2n P₀ + 4n²/((2n+1)P₀) I_F²`. -/
theorem centreQ_nonneg (R : RigidityInputs M c N σ)
    (hH0 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ))) : 0 ≤ σ.centreQ N := by
  rw [← R.Q_XF_eq hH0]
  exact (R.stab.stable_iff.mp R.stable) R.XF

/-- The model second variation on `M = ℝ²` used by `ofInequality`, with `Dil = e₁`, `X_F = e₂`:
`Hess(x,y) = −2n d x₁y₁ − 2n I (x₁y₂ + x₂y₁) + L x₂y₂`, `δV(x) = d x₁ + I x₂`, `h = 2n`. -/
def modelStab (n d I L : ℝ) (hd : 0 < d) : StabData (ℝ × ℝ) where
  Hess := LinearMap.mk₂ ℝ (fun x y => -2 * n * d * (x.1 * y.1) - 2 * n * I * (x.1 * y.2 + x.2 * y.1) +
      L * (x.2 * y.2))
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
  hsymm U W := by simp only [LinearMap.mk₂_apply]; ring
  δV := d • LinearMap.fst ℝ ℝ ℝ + I • LinearMap.snd ℝ ℝ ℝ
  D := (1, 0)
  h := 2 * n
  hD := by simpa using hd
  hHD W := by simp only [LinearMap.mk₂_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]; ring

/-- **Converse: the scalar inequality gives the inputs.** From `P₀(Σ) > 0`, the inequality
`0 ≤ centreQ`, connectedness, CKL-RIG Proposition 4.4 and the finiteness fields, the abstract part of
`RigidityInputs` is realized on `M = ℝ²` (`modelStab`): `Dil = e₁`, `X_F = e₂`,
`δV[e₁] = (2n+1)P₀/(2n)`, `δV[e₂] = I_F`, `Hess(e₁,·) = −2n δV`,
`Hess(e₂,e₂) = ∫F·LF := −𝓔 − ∫|∇^H_Σ u|² − 2nP₀`. Then `𝒬(W,W) = W₂² · centreQ ≥ 0`, and
CKL-RIG Proposition 3.2 gives stability. -/
def ofInequality (hn : 1 ≤ Module.finrank ℂ V) (hconn : IsConnected S) (hP : 0 < σ.P0 N)
    (hQ : 0 ≤ σ.centreQ N)
    (hflux : 2 * (Module.finrank ℂ V : ℝ) * σ.IF N =
      (2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N - σ.beta N)
    (h1 : σ.Integrable N fun _ _ => 1) (hF : σ.Integrable N fun i y => FC (c i) N y)
    (hb : σ.Integrable N fun i y => ZuC (c i) N y + 1)
    (he : σ.Integrable N fun i y => centreEnergyC (c i) N y)
    (hEu : σ.Integrable N fun i y => EuSqC (c i) N y) :
    RigidityInputs (ℝ × ℝ) c N σ :=
  have hn0 : (0 : ℝ) < Module.finrank ℂ V := by exact_mod_cast hn
  have hd : 0 < (2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N / (2 * (Module.finrank ℂ V : ℝ)) := by
    positivity
  { stab := modelStab (Module.finrank ℂ V) _ (σ.IF N)
      (-σ.cEnergy N - σ.IgradU N - 2 * (Module.finrank ℂ V : ℝ) * σ.P0 N) hd
    XF := (0, 1)
    connected := hconn
    stable := by
      refine (StabData.stable_iff _).mpr fun W => ?_
      have e : (modelStab (Module.finrank ℂ V) _ (σ.IF N)
          (-σ.cEnergy N - σ.IgradU N - 2 * (Module.finrank ℂ V : ℝ) * σ.P0 N) hd).Q W W =
          W.2 ^ 2 * σ.centreQ N := by
        simp only [StabData.Q, StabData.ccrit, modelStab, LinearMap.mk₂_apply,
          LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          smul_eq_mul, HPerimeterData.centreQ]
        field_simp
        ring
      rw [e]; exact mul_nonneg (sq_nonneg _) hQ
    mult := rfl
    dV_Dil := by simp [modelStab]
    dV_XF := by simp [modelStab]
    IFLF := -σ.cEnergy N - σ.IgradU N - 2 * (Module.finrank ℂ V : ℝ) * σ.P0 N
    hess_XF := by simp [modelStab]
    step2 := fun _ => rfl
    flux := hflux
    int_one := h1
    int_F := hF
    int_beta := hb
    int_energy := he
    int_Eu := hEu }

end RigidityInputs

/-- **CKL-RIG Theorem 1.1 from the scalar inequality** (normalized form). Let `n ≥ 2` and let `Σ` be a
compact connected embedded `C²` hypersurface (`S` with atlas `c`, `dim E = 2n`) with `C¹` unit
normal `N`, satisfying CKL-RIG Proposition 4.4 `2n I_F = (2n+1)P₀ − β`, with `P₀`, `β`, `𝓔`, `∫|E_u|²`
finite, and
`𝒬(X_F,X_F) = −𝓔 − ∫|∇^H_Σ u|² − 2nP₀ + 4n²/((2n+1)P₀) I_F² ≥ 0`
(`centreQ`; by `centreQ_eq` equivalently `−(𝓔 + ∫|E_u|²) + β²/((2n+1)P₀) ≥ 0`, the conclusion of
CKL-RIG Theorem 4.1 + stability). Then `Σ = 𝒮_a` and `N` is its outward normal.
`H₀ ≡ 2n` is not a hypothesis here: in the source it is used only to derive the inequality
(Step 2), which is now assumed directly. -/
theorem C2_rigidity_of_inequality [FiniteDimensional ℂ V] (hV : 2 ≤ Module.finrank ℂ V)
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    {S : Set (V × ℝ)} (hSc : IsCompact S) (hconn : IsConnected S) {ι : Type*} (c : ι → C2Chart E S)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (σ : HPerimeterData S c)
    (hflux : 2 * (Module.finrank ℂ V : ℝ) * σ.IF N =
      (2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N - σ.beta N)
    (h1 : σ.Integrable N fun _ _ => 1) (hb : σ.Integrable N fun i y => ZuC (c i) N y + 1)
    (he : σ.Integrable N fun i y => centreEnergyC (c i) N y)
    (hEu : σ.Integrable N fun i y => EuSqC (c i) N y)
    (hQ : 0 ≤ σ.centreQ N) :
    ∃ a : Heis V, S = modelSet a ∧ ∀ p ∈ S, IsOutwardNormalAt a p (N p) := by
  classical
  have hn1 : 1 ≤ Module.finrank ℂ V := by omega
  have hP := σ.P0_pos (by omega) hE hconn.nonempty hN h1
  -- CKL-RIG Theorem 4.1 + Cauchy–Schwarz: `0 ≤ 𝒬(X_F,X_F) ≤ −(𝓔 + 2n/(2n+1) ∫|E_u|²)`
  have hQe := σ.centreQ_eq hE hN h1 hb hEu hP hflux
  have hcs := σ.beta_sq_le hE hN h1 hb hEu hP
  have hP' : 0 < (2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N := by positivity
  have hle : σ.beta N ^ 2 / ((2 * (Module.finrank ℂ V : ℝ) + 1) * σ.P0 N) ≤
      σ.IEu N / (2 * (Module.finrank ℂ V : ℝ) + 1) := by
    rw [div_le_div_iff₀ hP' (by positivity)]; nlinarith
  have hcE : σ.cEnergy N ≤ 0 := by
    have h0 : 0 ≤ σ.IEu N := σ.IEu_nonneg
    have : σ.IEu N / (2 * (Module.finrank ℂ V : ℝ) + 1) ≤ σ.IEu N :=
      div_le_self h0 (by have : (0 : ℝ) ≤ Module.finrank ℂ V := by positivity
                         linarith)
    linarith
  -- `𝓔 ≤ 0 ⇒ 𝔢 ≡ 0` on `Σ_reg`: on the atlas of the sets `{χ_i > 0}`
  let O : σ.s → Set E := fun i => (c i).U ∩ (c i).φ ⁻¹' {q | 0 < σ.χ i q}
  have hO : ∀ i, IsOpen (O i) := fun i =>
    (c i).contDiff.continuousOn.isOpen_inter_preimage (c i).isOpen
      (isOpen_lt continuous_const (σ.continuous i))
  let c' : σ.s → C2Chart E S := fun i => (c i).restrict (O i) (hO i) inter_subset_left
  have hN' : IsUnitNormal S c' N :=
    ⟨hN.unit, fun i y hy v => hN.normal i y hy.1 v,
      fun i => (hN.contDiff i).mono inter_subset_left⟩
  have hcov' : ∀ p ∈ S, ∃ i, p ∈ (c' i).φ '' (c' i).U := by
    intro p hp
    obtain ⟨i, hi, hχ⟩ := σ.exists_pos hp
    obtain ⟨y, hy, rfl⟩ := σ.support i hi _ hp hχ.ne'
    exact ⟨⟨i, hi⟩, y, ⟨hy, hχ⟩, rfl⟩
  have hZ : ZeroCentreEnergy c' N := fun i y hy h0 v hv =>
    σ.zero_condition_of_cEnergy_nonpos hE hN he hcE i.2 hy.1 hy.2 h0 hv
  -- CKL-RIG Proposition 2.2
  exact (zero_energy hV hE hSc hconn c' hcov' hN').mp hZ

/-- **CKL-RIG Theorem 1.1**, conditional on the analytic inputs (`RigidityInputs`), in the normalized
form of the normalization H₀ = 2n by a dilation. Let `n ≥ 2` and let `Σ` be a compact embedded `C²` hypersurface (`S` with
the atlas `c`, `dim E = 2n`) with `C¹` unit normal `N`, and suppose `H₀ ≡ 2n` on `Σ_reg`
(CKL-RIG Lemma 3.1 and the normalization H₀ = 2n by a dilation: a volume-preserving stable boundary has `H₀ ≡ h > 0`, and the
dilation by `h/2n` normalizes `h = 2n`). If `Σ` is volume-preserving stable — in the sense of the
inputs `R` — then `Σ` is a unit Pansu surface `𝒮_a` and `N` is its outward normal.
(The abstract stability part of `R` is nominal: it amounts to `0 ≤ centreQ`, see
`RigidityInputs.centreQ_nonneg`, `RigidityInputs.ofInequality`, `C2_rigidity_of_inequality`.) -/
theorem C2_rigidity [FiniteDimensional ℂ V] (hV : 2 ≤ Module.finrank ℂ V)
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    {S : Set (V × ℝ)} (hSc : IsCompact S) {ι : Type*} (c : ι → C2Chart E S)
    {N : V × ℝ → V × ℝ} (hN : IsUnitNormal S c N) (σ : HPerimeterData S c)
    (hH0 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ)))
    {M : Type*} [AddCommGroup M] [Module ℝ M] (R : RigidityInputs M c N σ) :
    ∃ a : Heis V, S = modelSet a ∧ ∀ p ∈ S, IsOutwardNormalAt a p (N p) :=
  C2_rigidity_of_inequality hV hE hSc R.connected c hN σ R.flux R.int_one R.int_beta R.int_energy
    R.int_Eu (R.centreQ_nonneg hH0)

end PansuC2
