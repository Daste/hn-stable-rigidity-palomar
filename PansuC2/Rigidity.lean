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

The definitions and first lemmas are in `HPerimeterData.lean`.
-/
module

public import PansuC2.HorizontalFrame
public import PansuC2.Critical
public import PansuC2.HPerimeterData
public import PansuC2.ZeroEnergy

@[expose] public section
open Complex Filter Topology Set MeasureTheory
noncomputable section
namespace PansuC2
open Heis
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
attribute [local instance] InnerProductSpace.complexToReal
namespace HPerimeterData
variable {S : Set (V × ℝ)} {ι : Type*} {c : ι → C2Chart E S} [MeasurableSpace E] [BorelSpace E]
  (σ : HPerimeterData S c) (N : V × ℝ → V × ℝ)
variable {σ N}
variable [FiniteDimensional ℂ V] (σ N)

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

/-- The analytic inputs of CKL-RIG Theorem 1.1, for a hypersurface `S` with atlas `c`, unit normal `N`
and partition data `σ` (`n = dim_ℂ V`, all integrals with respect to `σ_H`). The second variation is
an abstract symmetric bilinear form `Hess = Hess_{2n}` on an abstract space `M` of `C¹` fields
(`StabData`, which also records CKL-RIG Proposition 3.2: `Hess(Dil, W) = −h δV[W]`); the weak quantity
`∫ F·LF` is the real number `IFLF`. Each field is one statement of the informal proof (references in the
docstrings).

**Caveat.** `M`, `stab`, `XF` are not tied to `S`: "volume-preserving stable" is nominal here. Given
the concrete fields, the abstract part (`stab`, `XF`, `stable`, `mult`, `dV_Dil`, `dV_XF`,
`IFLF`, `hess_XF`, `step2`) is *equivalent* to the single scalar inequality
`0 ≤ HPerimeterData.centreQ` (`RigidityInputs.centreQ_nonneg`; conversely the inputs can be built from the inequality). -/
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
  `Y_ω + u∇^H_Σ u`); proved as `HPerimeterData.step2` (`Step2.lean`). -/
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
`RigidityInputs.centreQ_nonneg`.) -/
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
