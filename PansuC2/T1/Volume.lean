/-
T1, step 3e: **the Lebesgue volume of a bounded `C²` domain is the chart volume `V_c(Id)`**
(`volume_eq_Vc`): Gauss–Green with the field `θ(q) t ∂_t`, `θ ≡ 1` near `Ω̄`, whose divergence is `1`
on `Ω`, and `det[t e_t, ∂φ] = t det D(z∘φ) = v_φ` (the volume cofactor density).
-/
module

public import PansuC2.T1.DefiningFunction
public import PansuC2.T1.GaussGreenThm
public import PansuC2.VolumeVariation

@[expose] public section

open Complex Filter Topology Set MeasureTheory Matrix Function
open scoped ContDiff

noncomputable section

namespace PansuC2

open Heis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))) ℝ E}
  {Ω : Set (StableRigidity.Heis n)} {ρ : StableRigidity.Heis n → ℝ}
  {O : Set (StableRigidity.Heis n)}

/-- The vertical position field `q ↦ (0, t)`. -/
def tField (q : StableRigidity.Heis n) : StableRigidity.Heis n := ((0 : EuclideanSpace ℂ (Fin n)), q.2)

lemma fderiv_tField (q : StableRigidity.Heis n) :
    fderiv ℝ tField q = (ContinuousLinearMap.inr ℝ (EuclideanSpace ℂ (Fin n)) ℝ).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℂ (Fin n)) ℝ) := by
  have : HasFDerivAt (tField (n := n)) ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℂ (Fin n)) ℝ).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℂ (Fin n)) ℝ)) q :=
    ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℂ (Fin n)) ℝ).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℂ (Fin n)) ℝ)).hasFDerivAt
  exact this.fderiv

/-- `div (t ∂_t) = 1`. -/
lemma divergence_tField (q : StableRigidity.Heis n) : StableRigidity.divergence tField q = 1 := by
  rw [StableRigidity.divergence, fderiv_tField]
  have : (((ContinuousLinearMap.inr ℝ (EuclideanSpace ℂ (Fin n)) ℝ).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℂ (Fin n)) ℝ) :
        StableRigidity.Heis n →L[ℝ] StableRigidity.Heis n) :
          StableRigidity.Heis n →ₗ[ℝ] StableRigidity.Heis n) =
      (LinearMap.inr ℝ (EuclideanSpace ℂ (Fin n)) ℝ).comp
        (LinearMap.snd ℝ (EuclideanSpace ℂ (Fin n)) ℝ) := rfl
  rw [this, LinearMap.trace_comp_comm']
  have h2 : (LinearMap.snd ℝ (EuclideanSpace ℂ (Fin n)) ℝ).comp
      (LinearMap.inr ℝ (EuclideanSpace ℂ (Fin n)) ℝ) = LinearMap.id := by
    ext; simp
  rw [h2, LinearMap.trace_id, Module.finrank_self]
  simp

/-- `det[t e_t, ∂φ] = v_φ` (the volume cofactor density). -/
lemma detCol_tField {S : Set (StableRigidity.Heis n)} (ch : C2Chart E S) (y : E) :
    detCol (fun j => fderiv ℝ ch.φ y (b j)) (tField (ch.φ y)) = cofV b ch.φ y := by
  have h : tField (ch.φ y) = (ch.φ y).2 • eT := by
    simp [tField, eT]
  rw [h, map_smul, smul_eq_mul, cofV, ← detP_zmat]
  rfl

/-- **The volume of a bounded `C²` domain is the chart volume**: `|Ω| = V_c(Id)` for every atlas of
`∂Ω` with a partition of unity, orientations taken relative to the outward unit normal. -/
theorem volume_eq_Vc (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hD : IsDefFun Ω ρ O)
    {ι : Type*} {c : ι → C2Chart E (frontier Ω)} (σ : HPerimeterData (frontier Ω) c) :
    (volume Ω).toReal = σ.Vc b (unitN ρ) id := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  let θb : ContDiffBump (0 : StableRigidity.Heis n) :=
    ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  have hθ1 : ∀ x ∈ Metric.ball (0 : StableRigidity.Heis n) (max R 0 + 1), θb x = 1 :=
    fun x hx => θb.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hclos : closure Ω ⊆ Metric.ball (0 : StableRigidity.Heis n) (max R 0 + 1) := by
    refine (closure_minimal hR Metric.isClosed_closedBall).trans fun x hx => ?_
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    linarith [le_max_left R 0]
  set X : StableRigidity.Heis n → StableRigidity.Heis n := fun q => θb q • tField q
  have htC : ContDiff ℝ 1 (tField (n := n)) :=
    ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℂ (Fin n)) ℝ).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℂ (Fin n)) ℝ)).contDiff
  have hX : ContDiff ℝ 1 X := θb.contDiff.smul htC
  have hXc : HasCompactSupport X :=
    HasCompactSupport.intro θb.hasCompactSupport.isCompact fun q hq => by
      simp [X, image_eq_zero_of_notMem_tsupport hq]
  have hXeq : ∀ x ∈ Metric.ball (0 : StableRigidity.Heis n) (max R 0 + 1),
      X =ᶠ[𝓝 x] tField := fun x hx => by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
    simp [X, hθ1 z hz]
  have hGG := gaussGreen_atlas (b := b) hΩ hb hD σ hX hXc
  have hlhs : ∫ x in Ω, StableRigidity.divergence X x = (volume Ω).toReal := by
    have : ∀ x ∈ Ω, StableRigidity.divergence X x = 1 := by
      intro x hx
      rw [StableRigidity.divergence, (hXeq x (hclos (subset_closure hx))).fderiv_eq]
      exact divergence_tField x
    rw [setIntegral_congr_fun hΩ.measurableSet this, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [← hlhs, hGG, ggChart, HPerimeterData.Vc]
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (c i).isOpen.measurableSet
    fun y hy => ?_
  have hφ : X ((c i).φ y) = tField ((c i).φ y) := by
    simp [X, hθ1 _ (hclos (frontier_subset_closure ((c i).mapsTo hy)))]
  simp only [ggDens, hφ, detCol_tField, Function.id_comp]
  ring

end PansuC2
