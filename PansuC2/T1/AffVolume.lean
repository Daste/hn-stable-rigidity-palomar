/-
T1, step 5b: **the volume of `(Id + sU)Ω` is a smooth function of `s`** near `0`:
`|(Id + sU)Ω| = g(s) = |Ω| + ∫_Ω (det(I + s DU) − 1)` for `|s| L < 1` (`volume_affFam_image`),
`g ∈ C^∞` (`contDiff_gVol`) by `contDiff_setIntegral_param`.
-/
module

public import PansuC2.ChartVariation
public import PansuC2.Surface
public import PansuC2.T1.Diffeo
public import PansuC2.T1.GaussGreenGlobal
public import PansuC2.T1.ParamSmooth

@[expose] public section

open Complex Filter Topology Set MeasureTheory Function Matrix
open scoped NNReal ContDiff ENNReal

noncomputable section

namespace PansuC2

open Heis

variable {n : ℕ} {U : StableRigidity.Heis n → StableRigidity.Heis n}

/-- The Jacobian `det(I + s DU(x))` of `Id + sU`. -/
def jac (U : StableRigidity.Heis n → StableRigidity.Heis n) (s : ℝ) (x : StableRigidity.Heis n) :
    ℝ :=
  LinearMap.det ((ContinuousLinearMap.id ℝ (StableRigidity.Heis n) + s • fderiv ℝ U x :
    StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n) :
      StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n)

lemma jac_eq_detP (s : ℝ) (x : StableRigidity.Heis n) :
    jac U s x = detP (fun i j => (1 : Matrix (Fin (Module.finrank ℝ (StableRigidity.Heis n)))
      (Fin (Module.finrank ℝ (StableRigidity.Heis n))) ℝ) i j +
        s * (Module.finBasis ℝ (StableRigidity.Heis n)).repr
          (fderiv ℝ U x ((Module.finBasis ℝ (StableRigidity.Heis n)) j)) i) := by
  classical
  set B := Module.finBasis ℝ (StableRigidity.Heis n)
  rw [jac, ← LinearMap.det_toMatrix B, detP]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply, Matrix.one_apply, B, Finsupp.single_apply, eq_comm]

lemma contDiff_jac (hU : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (uncurry (jac U)) := by
  classical
  set B := Module.finBasis ℝ (StableRigidity.Heis n)
  have he : uncurry (jac U) = fun q : ℝ × StableRigidity.Heis n =>
      detP (fun i j => (1 : Matrix (Fin (Module.finrank ℝ (StableRigidity.Heis n)))
        (Fin (Module.finrank ℝ (StableRigidity.Heis n))) ℝ) i j +
          q.1 * B.repr (fderiv ℝ U q.2 (B j)) i) := by
    funext q; exact jac_eq_detP q.1 q.2
  rw [he]
  refine contDiff_detP.comp (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_)
  refine contDiff_const.add (contDiff_fst.mul ?_)
  have hc : ContDiff ℝ ∞ (B.coord i) :=
    (LinearMap.toContinuousLinearMap (B.coord i)).contDiff
  have hd : ContDiff ℝ ∞ fun x => fderiv ℝ U x (B j) :=
    (hU.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (hc.comp (hd.comp contDiff_snd))

lemma jac_eq_one {s : ℝ} {x : StableRigidity.Heis n} (hx : x ∉ tsupport U) : jac U s x = 1 := by
  rw [jac, fderiv_eq_zero_of_notMem_tsupport hx]
  simp

lemma jac_zero (x : StableRigidity.Heis n) : jac U 0 x = 1 := by
  simp [jac]

/-- `g(s) = |Ω| + ∫_Ω (det(I + s DU) − 1)`. -/
def gVol (U : StableRigidity.Heis n → StableRigidity.Heis n) (Ω : Set (StableRigidity.Heis n))
    (s : ℝ) : ℝ :=
  (∫ x in Ω, (jac U s x - 1)) + (volume Ω).toReal

variable {Ω : Set (StableRigidity.Heis n)}

lemma contDiff_gVol (hU : ContDiff ℝ ∞ U) (hUc : HasCompactSupport U) (hΩ : IsOpen Ω) :
    ContDiff ℝ ∞ (gVol U Ω) := by
  haveI : (volume : Measure (StableRigidity.Heis n)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  refine ContDiff.add ?_ contDiff_const
  refine contDiff_setIntegral_param volume hΩ.measurableSet (G := fun s x => jac U s x - 1)
    ((contDiff_jac hU).sub contDiff_const) hUc.isCompact fun s x hx => ?_
  rw [jac_eq_one hx, sub_self]

lemma gVol_zero : gVol U Ω 0 = (volume Ω).toReal := by
  simp [gVol, jac_zero]

/-- **`|(Id + sU)Ω| = g(s)`** for `|s| L < 1`. -/
theorem volume_affFam_image (hU : ContDiff ℝ ∞ U) (hUc : HasCompactSupport U) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {L : ℝ≥0} (hL : LipschitzWith L U) {s : ℝ}
    (hs : |s| * L < 1) : volume (affFam U s '' Ω) = ENNReal.ofReal (gVol U Ω s) := by
  haveI : (volume : Measure (StableRigidity.Heis n)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hUd : Differentiable ℝ U := hU.differentiable (by simp)
  have hA : ∀ x, ‖fderiv ℝ U x‖ ≤ L := fun x => norm_fderiv_le_of_lipschitz ℝ hL
  have hinj : InjOn (affFam U s) Ω := by
    have := (affHomeo hU hUc hL hs).injective
    rw [coe_affHomeo] at this
    exact this.injOn
  have hpos : ∀ x, 0 < jac U s x := fun x => det_id_add_pos (hA x) hs
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hΩ.measurableSet
    (fun x _ => (hasFDerivAt_affFam hUd s x).hasFDerivWithinAt) hinj]
  have hΩfin : volume Ω < ⊤ := hb.measure_lt_top
  have hint1 : Integrable (fun x => jac U s x - 1) := by
    refine (((contDiff_jac hU).continuous.comp (continuous_const.prodMk continuous_id)).sub
      continuous_const).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.intro hUc.isCompact fun x hx => by
      show jac U s x - 1 = 0
      rw [jac_eq_one hx, sub_self]
  have hint : IntegrableOn (jac U s) Ω := by
    have h2 : IntegrableOn (fun _ => (1 : ℝ)) Ω := integrableOn_const hΩfin.ne
    have := hint1.integrableOn.add h2
    exact this.congr_fun (fun x _ => by simp) hΩ.measurableSet
  have hcongr : (∫⁻ x in Ω, ENNReal.ofReal |(ContinuousLinearMap.id ℝ (StableRigidity.Heis n) +
      s • fderiv ℝ U x).det|) = ∫⁻ x in Ω, ENNReal.ofReal (jac U s x) := by
    refine setLIntegral_congr_fun hΩ.measurableSet fun x _ => ?_
    show ENNReal.ofReal |jac U s x| = _
    rw [abs_of_pos (hpos x)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => (hpos x).le)]
  congr 1
  have h3 : ∫ x in Ω, (jac U s x - 1) = (∫ x in Ω, jac U s x) - (volume Ω).toReal := by
    rw [integral_sub hint (integrableOn_const hΩfin.ne), setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [gVol, h3]
  ring

end PansuC2
