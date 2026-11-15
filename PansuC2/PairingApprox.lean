/-
CKL-JS Proposition 2.9 for `C¹` fields (the `C³` route): approximation by `C²` fields.

* `speedL`: the speed `φ_W = g₁(N, W)/|N_H|` along a chart as `L(z)[W(φ z)]` with a `C¹` family `L` of
  linear functionals; bounds `|φ_W| ≤ ‖L‖|W|`, `|D(φ_W∘φ)| ≤ (‖DL‖ + ‖L‖‖Dφ‖)(|W| + |DW|)`.
* `exists_jacobiForm_bound`: `|𝒥(φ_U, φ_W)| ≤ C |U|_{C¹} |W|_{C¹}` for fields vanishing on `S` off a
  compact noncharacteristic `K`.
* `localPairing`: **CKL-JS Proposition 2.9** (`HPerimeterData.LocalPairing`) for `C²` hypersurfaces, from `localPairing_C2`, `exists_hessF_bound` and the bound above.
-/
module

public import PansuC2.ChartLocality
public import PansuC2.LocalPairing
public import PansuC2.NormalExtension
public import PansuC2.PairingGlobal
public import PansuC2.SmoothApproxC1

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff Manifold InnerProductSpace
open Matrix (vecCons)

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

variable {S : Set (V × ℝ)}

/-! ### The speed through two `C¹` coefficient functions -/

section SpeedL

variable [FiniteDimensional ℝ E] {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- `a(z) = (N_H + N_T Jz)/|N_H|` at `φ(z)`. -/
def speedA (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (z : E) : V :=
  (‖(N (ch.φ z)).1‖)⁻¹ • ((N (ch.φ z)).1 + (N (ch.φ z)).2 • (I • (ch.φ z).1))

/-- `c(z) = N_T/|N_H|` at `φ(z)`. -/
def speedB (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (z : E) : ℝ :=
  (N (ch.φ z)).2 / ‖(N (ch.φ z)).1‖

lemma speedFn_eq_ab (W : V × ℝ → V × ℝ) (z : E) :
    speedFn N W (ch.φ z) = inner ℝ (speedA ch N z) (W (ch.φ z)).1 + speedB ch N z * (W (ch.φ z)).2 := by
  simp only [speedFn, speedA, speedB, g1pair_eq, Θc, inner_smul_left, inner_add_left,
    rip_eq_real_inner, real_inner_smul_left, conj_trivial]
  ring

lemma contDiffAt_speedA (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : ContDiffAt ℝ 1 (speedA ch N) y := by
  have hNφ : ContDiffAt ℝ 1 (N ∘ ch.φ) y := hN.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  have hφ : ContDiffAt ℝ 1 ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).of_le (by norm_num)
  have hn : ContDiffAt ℝ 1 (fun z => ‖(N (ch.φ z)).1‖) y := (contDiffAt_norm ℝ hreg).comp y hNφ.fst
  exact (hn.inv (norm_ne_zero_iff.mpr hreg)).smul (hNφ.fst.add (hNφ.snd.smul (hφ.fst.const_smul I)))

lemma contDiffAt_speedB (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) : ContDiffAt ℝ 1 (speedB ch N) y := by
  have hNφ : ContDiffAt ℝ 1 (N ∘ ch.φ) y := hN.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  have hn : ContDiffAt ℝ 1 (fun z => ‖(N (ch.φ z)).1‖) y := (contDiffAt_norm ℝ hreg).comp y hNφ.fst
  have : speedB ch N = fun z => (N (ch.φ z)).2 * (‖(N (ch.φ z)).1‖)⁻¹ := by
    funext z; rw [speedB, div_eq_mul_inv]
  rw [this]
  exact hNφ.snd.mul (hn.inv (norm_ne_zero_iff.mpr hreg))

/-- The coefficient of the jet bound for the speed. -/
def speedCoef (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (y : E) : ℝ :=
  ‖fderiv ℝ (speedA ch N) y‖ + ‖speedA ch N y‖ * ‖fderiv ℝ ch.φ y‖ +
    ‖fderiv ℝ (speedB ch N) y‖ + |speedB ch N y| * ‖fderiv ℝ ch.φ y‖ + ‖speedA ch N y‖ + |speedB ch N y|

lemma speedCoef_nonneg (y : E) : 0 ≤ speedCoef ch N y := by unfold speedCoef; positivity

lemma continuousOn_speedCoef (hN : ChartNormal ch N) :
    ContinuousOn (speedCoef ch N) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} := by
  intro y hy
  have hA := contDiffAt_speedA hN hy.1 hy.2
  have hB := contDiffAt_speedB hN hy.1 hy.2
  have hD : ContinuousAt (fun z => ‖fderiv ℝ ch.φ z‖) y :=
    ((ch.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen (by norm_num)).norm).continuousAt
      (ch.isOpen.mem_nhds hy.1)
  have hA' : ContinuousAt (fun z => ‖fderiv ℝ (speedA ch N) z‖) y :=
    continuous_norm.continuousAt.comp (hA.continuousAt_fderiv one_ne_zero)
  have hB' : ContinuousAt (fun z => ‖fderiv ℝ (speedB ch N) z‖) y :=
    continuous_norm.continuousAt.comp (hB.continuousAt_fderiv one_ne_zero)
  exact (((((hA'.add (hA.continuousAt.norm.mul hD)).add hB').add
    (hB.continuousAt.abs.mul hD)).add hA.continuousAt.norm).add
      hB.continuousAt.abs).continuousWithinAt

lemma jet_le_left (W : V × ℝ → V × ℝ) (p : V × ℝ) : ‖W p‖ ≤ jetNorm W p :=
  le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg _)

lemma jet_le_right (W : V × ℝ → V × ℝ) (p : V × ℝ) : ‖fderiv ℝ W p‖ ≤ jetNorm W p :=
  le_add_of_nonneg_left (norm_nonneg _)

lemma abs_speed_le {y : E} (W : V × ℝ → V × ℝ) :
    |speedFn N W (ch.φ y)| ≤ speedCoef ch N y * jetNorm W (ch.φ y) := by
  rw [speedFn_eq_ab]
  have h1 : |inner ℝ (speedA ch N y) (W (ch.φ y)).1| ≤ ‖speedA ch N y‖ * ‖W (ch.φ y)‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) (norm_nonneg _))
  have h2 : |speedB ch N y * (W (ch.φ y)).2| ≤ |speedB ch N y| * ‖W (ch.φ y)‖ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by simpa using norm_snd_le (W (ch.φ y))) (abs_nonneg _)
  have hj := jet_le_left W (ch.φ y)
  have hc : ‖speedA ch N y‖ + |speedB ch N y| ≤ speedCoef ch N y := by
    unfold speedCoef
    have := ContinuousLinearMap.opNorm_nonneg (fderiv ℝ (speedA ch N) y)
    have := ContinuousLinearMap.opNorm_nonneg (fderiv ℝ (speedB ch N) y)
    have := mul_nonneg (norm_nonneg (speedA ch N y)) (ContinuousLinearMap.opNorm_nonneg (fderiv ℝ ch.φ y))
    have := mul_nonneg (abs_nonneg (speedB ch N y)) (ContinuousLinearMap.opNorm_nonneg (fderiv ℝ ch.φ y))
    linarith
  calc _ ≤ |inner ℝ (speedA ch N y) (W (ch.φ y)).1| + |speedB ch N y * (W (ch.φ y)).2| := abs_add_le _ _
    _ ≤ (‖speedA ch N y‖ + |speedB ch N y|) * ‖W (ch.φ y)‖ := by linarith
    _ ≤ speedCoef ch N y * jetNorm W (ch.φ y) :=
        mul_le_mul hc hj (norm_nonneg _) (speedCoef_nonneg y)

/-- `|D(φ_W∘φ)(y)| ≤ C(y) (|W| + |DW|)(φ y)`. -/
lemma norm_fderiv_speed_le (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U)
    (hreg : (N (ch.φ y)).1 ≠ 0) {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) :
    ‖fderiv ℝ (fun z => speedFn N W (ch.φ z)) y‖ ≤ speedCoef ch N y * jetNorm W (ch.φ y) := by
  have hφd : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hA : HasFDerivAt (speedA ch N) (fderiv ℝ (speedA ch N) y) y :=
    ((contDiffAt_speedA hN hy hreg).differentiableAt one_ne_zero).hasFDerivAt
  have hB : HasFDerivAt (speedB ch N) (fderiv ℝ (speedB ch N) y) y :=
    ((contDiffAt_speedB hN hy hreg).differentiableAt one_ne_zero).hasFDerivAt
  set DW := (fderiv ℝ W (ch.φ y)).comp (fderiv ℝ ch.φ y)
  have hWφ : HasFDerivAt (W ∘ ch.φ) DW y :=
    ((hW.differentiable one_ne_zero _).hasFDerivAt).comp y hφd.hasFDerivAt
  have hfun : (fun z => speedFn N W (ch.φ z)) = fun z =>
      inner ℝ (speedA ch N z) ((W ∘ ch.φ) z).1 + speedB ch N z * ((W ∘ ch.φ) z).2 := by
    funext z; rw [speedFn_eq_ab]; rfl
  set L : E →L[ℝ] ℝ := (fderivInnerCLM ℝ (speedA ch N y, ((W ∘ ch.φ) y).1)).comp
      ((fderiv ℝ (speedA ch N) y).prod ((ContinuousLinearMap.fst ℝ V ℝ).comp DW)) +
    (speedB ch N y • (ContinuousLinearMap.snd ℝ V ℝ).comp DW +
      ((W ∘ ch.φ) y).2 • fderiv ℝ (speedB ch N) y)
  have hD : HasFDerivAt (fun z => inner ℝ (speedA ch N z) ((W ∘ ch.φ) z).1 +
      speedB ch N z * ((W ∘ ch.φ) z).2) L y := (hA.inner ℝ hWφ.fst).add (hB.mul hWφ.snd)
  rw [hfun, hD.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (speedCoef_nonneg y)
    (jetNorm_nonneg W _)) fun v => ?_
  simp only [L, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Function.comp_apply]
  set Wy := W (ch.φ y)
  set nA := ‖fderiv ℝ (speedA ch N) y‖
  set nB := ‖fderiv ℝ (speedB ch N) y‖
  set nφ := ‖fderiv ℝ ch.φ y‖
  set nW := ‖fderiv ℝ W (ch.φ y)‖
  have hnA : 0 ≤ nA := ContinuousLinearMap.opNorm_nonneg _
  have hnB : 0 ≤ nB := ContinuousLinearMap.opNorm_nonneg _
  have hnφ : 0 ≤ nφ := ContinuousLinearMap.opNorm_nonneg _
  have hnW : 0 ≤ nW := ContinuousLinearMap.opNorm_nonneg _
  have hDWv : ‖DW v‖ ≤ nW * nφ * ‖v‖ := by
    calc ‖DW v‖ ≤ ‖DW‖ * ‖v‖ := DW.le_opNorm v
      _ ≤ _ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
  have e1 : |inner ℝ (speedA ch N y) (DW v).1| ≤ ‖speedA ch N y‖ * (nW * nφ * ‖v‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hDWv)
      (norm_nonneg _))
  have e2 : |inner ℝ (fderiv ℝ (speedA ch N) y v) Wy.1| ≤ nA * ‖v‖ * ‖Wy‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul ((fderiv ℝ (speedA ch N) y).le_opNorm v)
      (norm_fst_le _) (norm_nonneg _) (mul_nonneg hnA (norm_nonneg v)))
  have e3 : |speedB ch N y * (DW v).2| ≤ |speedB ch N y| * (nW * nφ * ‖v‖) := by
    rw [abs_mul]
    have hs : |(DW v).2| ≤ ‖DW v‖ := by simpa using norm_snd_le (DW v)
    exact mul_le_mul_of_nonneg_left (hs.trans hDWv) (abs_nonneg _)
  have e4 : |Wy.2 * fderiv ℝ (speedB ch N) y v| ≤ ‖Wy‖ * (nB * ‖v‖) := by
    rw [abs_mul]
    exact mul_le_mul (by simpa using norm_snd_le Wy)
      (by simpa using (fderiv ℝ (speedB ch N) y).le_opNorm v) (abs_nonneg _) (norm_nonneg _)
  have hj := jet_le_left W (ch.φ y)
  have hj' := jet_le_right W (ch.φ y)
  rw [Real.norm_eq_abs]
  have hsum := abs_add_le (inner ℝ (speedA ch N y) (DW v).1 + inner ℝ (fderiv ℝ (speedA ch N) y v) Wy.1)
    (speedB ch N y * (DW v).2 + Wy.2 * fderiv ℝ (speedB ch N) y v)
  have hs1 := abs_add_le (inner ℝ (speedA ch N y) (DW v).1) (inner ℝ (fderiv ℝ (speedA ch N) y v) Wy.1)
  have hs2 := abs_add_le (speedB ch N y * (DW v).2) (Wy.2 * fderiv ℝ (speedB ch N) y v)
  have hnv := norm_nonneg v
  have hcoef : speedCoef ch N y = nA + ‖speedA ch N y‖ * nφ + nB + |speedB ch N y| * nφ +
      ‖speedA ch N y‖ + |speedB ch N y| := rfl
  rw [hcoef]
  have hjn := jetNorm_nonneg W (ch.φ y)
  have ha := norm_nonneg (speedA ch N y)
  have hb := abs_nonneg (speedB ch N y)
  have k1 : ‖speedA ch N y‖ * (nW * nφ * ‖v‖) ≤ ‖speedA ch N y‖ * nφ * jetNorm W (ch.φ y) * ‖v‖ := by
    have := mul_le_mul_of_nonneg_left hj' (mul_nonneg (mul_nonneg ha hnφ) hnv)
    linarith
  have k2 : nA * ‖v‖ * ‖Wy‖ ≤ nA * jetNorm W (ch.φ y) * ‖v‖ := by
    have := mul_le_mul_of_nonneg_left hj (mul_nonneg hnA hnv)
    linarith
  have k3 : |speedB ch N y| * (nW * nφ * ‖v‖) ≤ |speedB ch N y| * nφ * jetNorm W (ch.φ y) * ‖v‖ := by
    have := mul_le_mul_of_nonneg_left hj' (mul_nonneg (mul_nonneg hb hnφ) hnv)
    linarith
  have k4 : ‖Wy‖ * (nB * ‖v‖) ≤ nB * jetNorm W (ch.φ y) * ‖v‖ := by
    have := mul_le_mul_of_nonneg_left hj (mul_nonneg hnB hnv)
    linarith
  have k5 : 0 ≤ (‖speedA ch N y‖ + |speedB ch N y|) * jetNorm W (ch.φ y) * ‖v‖ := by positivity
  linarith

end SpeedL

/-! ### The bound for `𝒥` on fields -/

section JacBound

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- The coefficient of the pointwise bound of the Jacobi density. -/
def jacCoef (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (y : E) : ℝ :=
  ((∑ k, ‖liftC b ch N y (projPerp (nuC ch N y) (eV k))‖ ^ 2) + |qC ch N y|) * speedCoef ch N y ^ 2

lemma continuousOn_jacCoef (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) :
    ContinuousOn (jacCoef b ch N) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} := by
  intro y hy
  have hν := continuousAt_nuC hN hy.1 hy.2
  have hl : ∀ k, ContinuousAt (fun z => liftC b ch N z (projPerp (nuC ch N z) (eV k))) y := fun k =>
    continuousAt_liftC_comp b hN hy.1 (continuousAt_projPerp hν (eV k))
  have hq := (continuousOn_qC hE hN).continuousAt ((isOpen_reg hN).mem_nhds hy)
  have hs := (continuousOn_speedCoef hN).continuousAt ((isOpen_reg hN).mem_nhds hy)
  have hsum : ContinuousAt (fun z => ∑ k, ‖liftC b ch N z (projPerp (nuC ch N z) (eV k))‖ ^ 2) y :=
    tendsto_finsetSum _ fun k _ => ((hl k).norm.pow 2)
  have h := (hsum.add hq.abs).mul (hs.pow 2)
  exact h.continuousWithinAt

/-- **Pointwise bound of the Jacobi density of two speeds.** -/
lemma abs_jacDens_speed_le (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) {ι : Type*}
    {c : ι → C2Chart E S} (hN : IsUnitNormal S c N) {i : ι} {y : E} (hy : y ∈ (c i).U)
    (hreg : (N ((c i).φ y)).1 ≠ 0) {A B : V × ℝ → V × ℝ} (hA : ContDiff ℝ 1 A)
    (hB : ContDiff ℝ 1 B) :
    |jacDens c N (speedFn N A) (speedFn N B) i y| ≤
      jacCoef b (c i) N y * (jetNorm A ((c i).φ y) * jetNorm B ((c i).φ y)) := by
  set C := speedCoef (c i) N y
  have hC := speedCoef_nonneg (ch := c i) (N := N) y
  have hdA := norm_fderiv_speed_le (hN.chart i) hy hreg hA
  have hdB := norm_fderiv_speed_le (hN.chart i) hy hreg hB
  have hsA := abs_speed_le (ch := c i) (N := N) (y := y) A
  have hsB := abs_speed_le (ch := c i) (N := N) (y := y) B
  have hjA := jetNorm_nonneg A ((c i).φ y)
  have hjB := jetNorm_nonneg B ((c i).φ y)
  rw [jacDens, gradPair_eq_form b hE (hN.chart i) hy hreg]
  set v : Fin 𝔪 → E := fun k => liftC b (c i) N y (projPerp (nuC (c i) N y) (eV k))
  have hgp : |∑ k, fderiv ℝ (fun z => speedFn N A ((c i).φ z)) y (v k) *
      fderiv ℝ (fun z => speedFn N B ((c i).φ z)) y (v k)| ≤
      (∑ k, ‖v k‖ ^ 2) * C ^ 2 * (jetNorm A ((c i).φ y) * jetNorm B ((c i).φ y)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    have h1 : |fderiv ℝ (fun z => speedFn N A ((c i).φ z)) y (v k)| ≤ C * jetNorm A ((c i).φ y) * ‖v k‖ :=
      by rw [← Real.norm_eq_abs]; exact ((fderiv ℝ _ y).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hdA (norm_nonneg _))
    have h2 : |fderiv ℝ (fun z => speedFn N B ((c i).φ z)) y (v k)| ≤ C * jetNorm B ((c i).φ y) * ‖v k‖ :=
      by rw [← Real.norm_eq_abs]; exact ((fderiv ℝ _ y).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hdB (norm_nonneg _))
    calc _ ≤ (C * jetNorm A ((c i).φ y) * ‖v k‖) * (C * jetNorm B ((c i).φ y) * ‖v k‖) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hq : |qC (c i) N y * speedFn N A ((c i).φ y) * speedFn N B ((c i).φ y)| ≤
      |qC (c i) N y| * C ^ 2 * (jetNorm A ((c i).φ y) * jetNorm B ((c i).φ y)) := by
    rw [abs_mul, abs_mul]
    calc _ ≤ |qC (c i) N y| * (C * jetNorm A ((c i).φ y)) * (C * jetNorm B ((c i).φ y)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsA (abs_nonneg _)) hsB (abs_nonneg _) (by positivity)
      _ = _ := by ring
  calc _ ≤ _ := abs_sub _ _
    _ ≤ (∑ k, ‖v k‖ ^ 2) * C ^ 2 * (jetNorm A ((c i).φ y) * jetNorm B ((c i).φ y)) +
        |qC (c i) N y| * C ^ 2 * (jetNorm A ((c i).φ y) * jetNorm B ((c i).φ y)) := add_le_add hgp hq
    _ = _ := by simp only [jacCoef, v, C]; ring

end JacBound

/-! ### Approximation of a cut-off field -/

section Approx

omit [FiniteDimensional ℂ V] in
/-- `|ζ F|_{C¹} ≤ (1 + M) |F|_{C¹}` for `0 ≤ ζ ≤ 1`, `|Dζ| ≤ M`. -/
lemma jetNorm_fun_smul_le {ζ : V × ℝ → ℝ} {F : V × ℝ → V × ℝ} {p : V × ℝ} (hζ : DifferentiableAt ℝ ζ p)
    (hF : DifferentiableAt ℝ F p) {M : ℝ} (hM : ‖fderiv ℝ ζ p‖ ≤ M) (h01 : |ζ p| ≤ 1) :
    jetNorm (fun q => ζ q • F q) p ≤ (1 + M) * jetNorm F p := by
  unfold jetNorm
  rw [fderiv_fun_smul hζ hF]
  have hM0 : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans hM
  have h1 : ‖ζ p • F p‖ ≤ ‖F p‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_of_le_one_left (norm_nonneg _) h01)
  have h2 : ‖ζ p • fderiv ℝ F p + (fderiv ℝ ζ p).smulRight (F p)‖ ≤ ‖fderiv ℝ F p‖ + M * ‖F p‖ := by
    refine (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (ContinuousLinearMap.opNorm_nonneg _) h01
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right hM (norm_nonneg _)
  have h3 := ContinuousLinearMap.opNorm_nonneg (fderiv ℝ F p)
  linear_combination h1 + h2 + mul_nonneg hM0 h3

/-- A smooth `[0,1]`-valued function equal to `1` near the closed `t` and `0` near the disjoint
closed `s`. -/
lemma exists_smooth_cut {s t : Set (V × ℝ)} (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    ∃ ζ : V × ℝ → ℝ, ContDiff ℝ 2 ζ ∧ (∀ p ∈ s, ζ p = 0) ∧ (∀ p ∈ t, ζ =ᶠ[𝓝 p] fun _ => 1) ∧
      ∀ p, ζ p ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, V × ℝ) hs ht hd
    (n := 2)
  exact ⟨f, contMDiff_iff_contDiff.mp f.contMDiff,
    fun p hp => (hf0.filter_mono (nhds_le_nhdsSet hp)).self_of_nhds,
    fun p hp => hf1.filter_mono (nhds_le_nhdsSet hp), hf⟩

/-- **Approximation**: a `C¹` field `F` with `F = 0` off `cthickening (δ/2) K` (`K` compact, the
`δ`-thickening compact) is approximated in `C¹` by smooth fields vanishing off `thickening δ K`. -/
lemma exists_approx_field {K : Set (V × ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hcpt : IsCompact (Metric.cthickening δ K)) {F : V × ℝ → V × ℝ} (hF : ContDiff ℝ 1 F)
    (hF0 : ∀ p, p ∉ Metric.cthickening (δ / 2) K → F p = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε > 0, ∃ G : V × ℝ → V × ℝ, ContDiff ℝ 2 G ∧
      (∀ p, p ∉ Metric.thickening δ K → G p = 0) ∧ ∀ p, jetNorm (G - F) p ≤ (1 + M) * (2 * ε) := by
  -- the outer cut-off
  have hd : Disjoint (Metric.thickening δ K)ᶜ (Metric.cthickening (δ / 2) K) := by
    rw [disjoint_compl_left_iff_subset]
    exact Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) K
  obtain ⟨ζ, hζ, hζ0, hζ1, hζ01⟩ := exists_smooth_cut Metric.isOpen_thickening.isClosed_compl
    Metric.isClosed_cthickening hd
  have hζd : Continuous (fun p => ‖fderiv ℝ ζ p‖) :=
    continuous_norm.comp (hζ.continuous_fderiv (by norm_num))
  have hζsupp : ∀ p, p ∉ Metric.cthickening δ K → fderiv ℝ ζ p = 0 := by
    intro p hp
    have hp' : p ∈ (Metric.thickening δ K)ᶜ := fun h => hp (Metric.thickening_subset_cthickening _ _ h)
    have hev : ζ =ᶠ[𝓝 p] fun _ => 0 := by
      have ho : IsOpen (Metric.cthickening δ K)ᶜ := Metric.isClosed_cthickening.isOpen_compl
      filter_upwards [ho.mem_nhds hp] with q hq
      exact hζ0 q fun h => hq (Metric.thickening_subset_cthickening _ _ h)
    rw [hev.fderiv_eq, fderiv_const_apply]
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound hcpt hζd.continuousOn
  have hMall : ∀ p, ‖fderiv ℝ ζ p‖ ≤ M := fun p => by
    by_cases hp : p ∈ Metric.cthickening δ K
    · have := hM p hp
      rwa [Real.norm_eq_abs, abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)] at this
    · rw [hζsupp p hp, ContinuousLinearMap.opNorm_zero]; exact hM0
  have hFc : HasCompactSupport F := by
    refine HasCompactSupport.intro hcpt fun p hp => hF0 p fun h => hp ?_
    exact Metric.cthickening_mono (by linarith) K h
  refine ⟨M, hM0, fun ε hε => ?_⟩
  obtain ⟨g, hg, -, hgε⟩ := exists_smooth_C1_approx hF hFc hε
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_cast)
  refine ⟨fun p => ζ p • g p, hζ.smul hg2, fun p hp => by
    show ζ p • g p = 0
    rw [hζ0 p hp, zero_smul], fun p => ?_⟩
  -- `ζ g − F = ζ (g − F)` because `ζ = 1` where `F ≠ 0`
  have hζF : ∀ q, ζ q • F q = F q := by
    intro q
    by_cases hq : q ∈ Metric.cthickening (δ / 2) K
    · rw [(hζ1 q hq).eq_of_nhds, one_smul]
    · rw [hF0 q hq, smul_zero]
  have he : ((fun p => ζ p • g p) - F) = fun q => ζ q • (g - F) q := by
    funext q; simp only [Pi.sub_apply, smul_sub, hζF q]
  rw [he]
  have hgd : DifferentiableAt ℝ g p := hg2.differentiable (by norm_num) p
  have hFd : DifferentiableAt ℝ F p := hF.differentiable one_ne_zero p
  refine (jetNorm_fun_smul_le (hζ.differentiable (by norm_num) p) (hgd.sub hFd) (hMall p) ?_).trans ?_
  · rw [abs_le]; constructor <;> linarith [(hζ01 p).1, (hζ01 p).2]
  · refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    unfold jetNorm
    rw [fderiv_sub hgd hFd, Pi.sub_apply]
    linarith [(hgε p).1, (hgε p).2]

end Approx

namespace HPerimeterData

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

/-- **`𝒥` is bounded on `C¹` fields supported in a compact noncharacteristic set**:
`|𝒥(φ_A, φ_B)| ≤ C |A|_{C¹} |B|_{C¹}`. -/
theorem exists_jacobiForm_bound (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : IsUnitNormal S c N) {K₁ : Set (V × ℝ)} (hK₁ : IsCompact K₁)
    (hK₁reg : ∀ p ∈ K₁, (N p).1 ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ A B : V × ℝ → V × ℝ, ContDiff ℝ 1 A → ContDiff ℝ 1 B →
      (∀ p ∈ S, p ∉ K₁ → A p = 0) → ∀ a a' : ℝ, 0 ≤ a → 0 ≤ a' →
      (∀ p ∈ S, jetNorm A p ≤ a) → (∀ p ∈ S, jetNorm B p ≤ a') →
      |σ.jacobiForm N (speedFn N A) (speedFn N B)| ≤ C * (a * a') := by
  classical
  have b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E :=
    Module.finBasisOfFinrankEq ℝ E (by rw [hE, finrank_real_of_complex])
  have hchart : ∀ i ∈ σ.s, ∃ C, 0 ≤ C ∧ ∀ A B : V × ℝ → V × ℝ, ContDiff ℝ 1 A → ContDiff ℝ 1 B →
      (∀ p ∈ S, p ∉ K₁ → A p = 0) → ∀ a a' : ℝ, 0 ≤ a → 0 ≤ a' →
      (∀ p ∈ S, jetNorm A p ≤ a) → (∀ p ∈ S, jetNorm B p ≤ a') →
      |∫ y in (c i).U, σ.weight N i y * jacDens c N (speedFn N A) (speedFn N B) i y ∂σ.basis.addHaar|
        ≤ C * (a * a') := by
    intro i hi
    obtain ⟨Kχ, hKχ, hKχU, hKχ0⟩ := σ.compactSupport i hi
    set M := Kχ ∩ (c i).φ ⁻¹' K₁
    have hMc : IsClosed M := ContinuousOn.preimage_isClosed_of_isClosed
      ((c i).contDiff.continuousOn.mono hKχU) hKχ.isClosed hK₁.isClosed
    have hM : IsCompact M := hKχ.of_isClosed_subset hMc inter_subset_left
    have hMr : M ⊆ {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0} := fun y hy =>
      ⟨hKχU hy.1, hK₁reg _ hy.2⟩
    obtain ⟨Cw, hCw0, hCw⟩ := exists_nonneg_bound hKχ ((σ.continuousOn_weight hN i).mono hKχU)
    obtain ⟨CJ, hCJ0, hCJ⟩ := exists_nonneg_bound hM ((continuousOn_jacCoef b hE (hN.chart i)).mono hMr)
    refine ⟨Cw * (CJ * σ.basis.addHaar.real Kχ), by positivity,
      fun A B hA hB hA0 a a' ha ha' hAa hBa => ?_⟩
    have hconst : IntegrableOn (fun _ : E => CJ * (a * a')) Kχ σ.basis.addHaar :=
      integrableOn_const hKχ.measure_lt_top.ne
    refine (abs_setIntegral_weight_mul_le hKχU (c i).isOpen.measurableSet
      (fun y hy => by simpa using hCw y hy) (fun y hy hyK => by simp [HPerimeterData.weight, hKχ0 y hy hyK]) hconst (fun y hy => ?_) hKχ.isClosed.measurableSet).trans ?_
    · by_cases hyM : y ∈ M
      · have hr := (hMr hyM).2
        refine (abs_jacDens_speed_le b hE hN (hKχU hy) hr hA hB).trans ?_
        have h1 : jacCoef b (c i) N y ≤ CJ := by
          have := hCJ y hyM; rw [Real.norm_eq_abs] at this; exact (le_abs_self _).trans this
        have h2 := hAa _ ((c i).mapsTo (hKχU hy))
        have h3 := hBa _ ((c i).mapsTo (hKχU hy))
        have hj := mul_le_mul h2 h3 (jetNorm_nonneg _ _) ha
        have hjc : 0 ≤ jacCoef b (c i) N y := mul_nonneg (add_nonneg
          (Finset.sum_nonneg fun k _ => sq_nonneg _) (abs_nonneg _)) (sq_nonneg _)
        exact mul_le_mul h1 hj (mul_nonneg (jetNorm_nonneg _ _) (jetNorm_nonneg _ _)) hCJ0
      · have hyK : (c i).φ y ∉ K₁ := fun h' => hyM ⟨hy, h'⟩
        have hev : (fun z => speedFn N A ((c i).φ z)) =ᶠ[𝓝 y] fun _ => 0 := by
          have hca := (c i).contDiff.continuousOn.continuousAt ((c i).isOpen.mem_nhds (hKχU hy))
          filter_upwards [hca.preimage_mem_nhds (hK₁.isClosed.isOpen_compl.mem_nhds hyK),
            (c i).isOpen.mem_nhds (hKχU hy)] with z hz hzU
          exact speedFn_eq_zero (hA0 _ ((c i).mapsTo hzU) hz)
        rw [jacDens_comm, jacDens_eq_zero_of_eventually hev, abs_zero]
        positivity
    · rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
      exact le_of_eq (by ring)
  choose! C hC0 hC using hchart
  refine ⟨∑ i ∈ σ.s, C i, Finset.sum_nonneg fun i hi => hC0 i hi,
    fun A B hA hB hA0 a a' ha ha' hAa hBa => ?_⟩
  simp only [jacobiForm, HPerimeterData.integral]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => hC i hi A B hA hB hA0 a a' ha ha' hAa hBa

end HPerimeterData

/-! ### CKL-JS Proposition 2.9 for `C¹` fields -/

lemma speedFn_sub {N : V × ℝ → V × ℝ} (A B : V × ℝ → V × ℝ) (p : V × ℝ) :
    speedFn N (A - B) p = speedFn N A p - speedFn N B p := by
  simp only [speedFn, ← sub_div, Pi.sub_apply]
  congr 1
  rw [← g1Lin_apply, ← g1Lin_apply, ← g1Lin_apply, map_sub]

lemma jacDens_sub_left {ι : Type*} {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ} {f f' g : V × ℝ → ℝ}
    {i : ι} {y : E} (hf : DifferentiableAt ℝ (fun z => f ((c i).φ z)) y)
    (hf' : DifferentiableAt ℝ (fun z => f' ((c i).φ z)) y) :
    jacDens c N (fun p => f p - f' p) g i y = jacDens c N f g i y - jacDens c N f' g i y := by
  have hX : ∀ X, horDer (c i) (fun p => f p - f' p) y X = horDer (c i) f y X - horDer (c i) f' y X := by
    intro X
    simp only [horDer]
    rw [fderiv_fun_sub hf hf', sub_apply]
  simp only [jacDens, gradPair, frameSum, hX, sub_mul, Finset.sum_sub_distrib]
  ring

namespace HPerimeterData

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c) {N : V × ℝ → V × ℝ}

lemma jacobiForm_sub_left (hV : 0 < Module.finrank ℂ V) (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : IsUnitNormal S c N) {f f' g : V × ℝ → ℝ} (hf : IsRegTest c N f) (hf' : IsRegTest c N f')
    (hg : IsRegC1 c N g) :
    σ.jacobiForm N (fun p => f p - f' p) g = σ.jacobiForm N f g - σ.jacobiForm N f' g := by
  simp only [jacobiForm, HPerimeterData.integral, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have i1 := σ.integrable_jacDens hV hE hN hg hf i hi
  have i2 := σ.integrable_jacDens hV hE hN hg hf' i hi
  simp only [jacDens_comm g] at i1 i2
  rw [← integral_sub i1 i2]
  refine setIntegral_congr_fun (c i).isOpen.measurableSet fun y hy => ?_
  rw [← mul_sub, jacDens_sub_left
    (((hf.1 i).differentiableOn one_ne_zero).differentiableAt ((c i).isOpen.mem_nhds hy))
    (((hf'.1 i).differentiableOn one_ne_zero).differentiableAt ((c i).isOpen.mem_nhds hy))]

/-- **CKL-JS Proposition 2.9** (`HPerimeterData.LocalPairing`) for `C²` hypersurfaces, `n ≥ 2`: for every compact `𝒦 ⊂ Σ_reg` with `H₀ ≡ h` on a neighbourhood of `𝒦` and all `C¹`
fields `W₁, W₂` vanishing on `Σ ∖ 𝒦`, `Hess_h(W₁, W₂) = 𝒥(φ_{W₁}, φ_{W₂})`. -/
theorem localPairing (hn : 2 ≤ Module.finrank ℂ V)
    (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hS : IsCompact S) (hN : IsUnitNormal S c N) :
    σ.LocalPairing (σ.cbasis h) N := by
  classical
  intro K hK hKS hKreg hh hO W₁ W₂ hW₁ hW₂ hW₁0 hW₂0
  have hV : 0 < Module.finrank ℂ V := by omega
  obtain ⟨O, hOo, hKO, hHO⟩ := hO
  have hcov : ∀ p ∈ S, ∃ i, p ∈ (c i).φ '' (c i).U := fun p hp => σ.exists_chart hp
  obtain ⟨Nb, hNb, hNbS⟩ := exists_contDiff_extension hE hS c hcov hN.contDiff
  set R : Set (V × ℝ) := {p | (Nb p).1 ≠ 0}
  have hR : IsOpen R := isOpen_ne_fun (hNb.continuous.fst) continuous_const
  have hKR : K ⊆ R := fun p hp => by
    show (Nb p).1 ≠ 0
    rw [hNbS p (hKS hp)]; exact hKreg p hp
  obtain ⟨δ₁, hδ₁, hδ₁O⟩ := hK.exists_cthickening_subset_open (hOo.inter hR) (subset_inter hKO hKR)
  obtain ⟨δ₂, hδ₂, hδ₂c⟩ := hK.exists_isCompact_cthickening
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hcδ : IsCompact (Metric.cthickening δ K) :=
    hδ₂c.of_isClosed_subset Metric.isClosed_cthickening (Metric.cthickening_mono (min_le_right _ _) K)
  have hδO : Metric.cthickening δ K ⊆ O ∩ R := (Metric.cthickening_mono (min_le_left _ _) K).trans hδ₁O
  -- the compact set `𝒦₁ = S ∩ cthickening δ K`
  set K₁ := S ∩ Metric.cthickening δ K
  have hK₁ : IsCompact K₁ := hS.inter_right Metric.isClosed_cthickening
  have hK₁S : K₁ ⊆ S := inter_subset_left
  have hK₁reg : ∀ p ∈ K₁, (N p).1 ≠ 0 := fun p hp => by
    have h1 : (Nb p).1 ≠ 0 := (hδO hp.2).2
    rwa [hNbS p hp.1] at h1
  have hO₁ : ∃ O' : Set (V × ℝ), IsOpen O' ∧ K₁ ⊆ O' ∧
      ∀ i, ∀ y ∈ (c i).U, (c i).φ y ∈ O' → (N ((c i).φ y)).1 ≠ 0 → H0C (c i) N y = hh :=
    ⟨O, hOo, fun p hp => (hδO hp.2).1, hHO⟩
  -- the cut-off fields
  have hd : Disjoint (Metric.thickening (δ / 2) K)ᶜ K := by
    rw [disjoint_compl_left_iff_subset]; exact Metric.self_subset_thickening (by linarith) K
  obtain ⟨ζ, hζ, hζ0, hζ1, -⟩ := exists_smooth_cut Metric.isOpen_thickening.isClosed_compl
    hK.isClosed hd
  set F₁ : V × ℝ → V × ℝ := fun p => ζ p • W₁ p
  set F₂ : V × ℝ → V × ℝ := fun p => ζ p • W₂ p
  have hF₁ : ContDiff ℝ 1 F₁ := (hζ.of_le (by norm_num)).smul hW₁
  have hF₂ : ContDiff ℝ 1 F₂ := (hζ.of_le (by norm_num)).smul hW₂
  have hFS : ∀ {W : V × ℝ → V × ℝ}, (∀ p ∈ S, p ∉ K → W p = 0) → ∀ p ∈ S, ζ p • W p = W p := by
    intro W hW p hp
    by_cases hpK : p ∈ K
    · rw [(hζ1 p hpK).eq_of_nhds, one_smul]
    · rw [hW p hp hpK, smul_zero]
  have hF0 : ∀ {W : V × ℝ → V × ℝ}, ∀ p, p ∉ Metric.cthickening (δ / 2) K → ζ p • W p = 0 := by
    intro W p hp
    rw [hζ0 p fun h => hp (Metric.thickening_subset_cthickening _ _ h), zero_smul]
  -- replacing `W_i` by `F_i` changes neither side
  have hEqH : σ.hessF (σ.cbasis h) N hh W₁ W₂ = σ.hessF (σ.cbasis h) N hh F₁ F₂ := by
    have e1 : σ.hessF (σ.cbasis h) N hh W₁ W₂ = σ.hessF (σ.cbasis h) N hh F₁ W₂ := by
      refine σ.hessF_congr_left_chart hh fun i y hy => Or.inl ?_
      filter_upwards [(c i).isOpen.mem_nhds hy] with z hz
      exact (hFS hW₁0 _ ((c i).mapsTo hz)).symm
    have e2 : σ.hessF (σ.cbasis h) N hh F₁ W₂ = σ.hessF (σ.cbasis h) N hh F₁ F₂ := by
      rw [hessF_comm, hessF_comm hh F₁]
      refine σ.hessF_congr_left_chart hh fun i y hy => Or.inl ?_
      filter_upwards [(c i).isOpen.mem_nhds hy] with z hz
      exact (hFS hW₂0 _ ((c i).mapsTo hz)).symm
    rw [e1, e2]
  have hEqJ : σ.jacobiForm N (speedFn N W₁) (speedFn N W₂) =
      σ.jacobiForm N (speedFn N F₁) (speedFn N F₂) := by
    rw [σ.jacobiForm_congr_left (f' := speedFn N F₁) fun p hp => by
      simp only [speedFn, F₁, hFS hW₁0 p hp], jacobiForm_comm,
      σ.jacobiForm_congr_left (f' := speedFn N F₂) fun p hp => by
      simp only [speedFn, F₂, hFS hW₂0 p hp], jacobiForm_comm]
  rw [hEqH, hEqJ]
  -- bounds
  obtain ⟨CH, hCH0, hCH⟩ := σ.exists_hessF_bound (b := σ.cbasis h) hn hN hh
  obtain ⟨CJ, hCJ0, hCJ⟩ := σ.exists_jacobiForm_bound hE hN hK₁ hK₁reg
  obtain ⟨a₁, ha₁, hja₁⟩ := exists_jetNorm_bound hS hF₁
  obtain ⟨a₂, ha₂, hja₂⟩ := exists_jetNorm_bound hS hF₂
  obtain ⟨M₁, hM₁0, happ₁⟩ := exists_approx_field hδ hcδ hF₁ fun p hp => hF0 p hp
  obtain ⟨M₂, hM₂0, happ₂⟩ := exists_approx_field hδ hcδ hF₂ fun p hp => hF0 p hp
  set M := max M₁ M₂
  have hM0 : 0 ≤ M := le_max_of_le_left hM₁0
  set A := 2 * (1 + M)
  have hA0 : 0 ≤ A := by positivity
  have hoff : ∀ {G : V × ℝ → V × ℝ}, (∀ p, p ∉ Metric.thickening δ K → G p = 0) →
      ∀ p ∈ S, p ∉ K₁ → G p = 0 := fun hG p hp hpK =>
    hG p fun h' => hpK ⟨hp, Metric.thickening_subset_cthickening _ _ h'⟩
  have hFoff : ∀ {W : V × ℝ → V × ℝ}, ∀ p ∈ S, p ∉ K₁ → ζ p • W p = 0 := fun p hp hpK =>
    hF0 p fun h' => hpK ⟨hp, Metric.cthickening_mono (by linarith) K h'⟩
  refine sub_eq_zero.mp (eq_zero_of_abs_le_mul (K := (CH + CJ) * (A * a₂ + (a₁ + A) * A))
    fun ε hε hε1 => ?_)
  obtain ⟨G₁, hG₁, hG₁0, hG₁ε⟩ := happ₁ ε hε
  obtain ⟨G₂, hG₂, hG₂0, hG₂ε⟩ := happ₂ ε hε
  set e := A * ε
  have he0 : 0 ≤ e := by positivity
  have hG₁1 : ContDiff ℝ 1 G₁ := hG₁.of_le (by norm_num)
  have hG₂1 : ContDiff ℝ 1 G₂ := hG₂.of_le (by norm_num)
  have hFG₁ : ContDiff ℝ 1 (F₁ - G₁) := hF₁.sub hG₁1
  have hFG₂ : ContDiff ℝ 1 (F₂ - G₂) := hF₂.sub hG₂1
  have hGF₁ : ContDiff ℝ 1 (G₁ - F₁) := hG₁1.sub hF₁
  have hj₁ : ∀ p, jetNorm (G₁ - F₁) p ≤ e := fun p => (hG₁ε p).trans
    (by simp only [e, A]; nlinarith [le_max_left M₁ M₂])
  have hj₂ : ∀ p, jetNorm (G₂ - F₂) p ≤ e := fun p => (hG₂ε p).trans
    (by simp only [e, A]; nlinarith [le_max_right M₁ M₂])
  have hjF₁G : ∀ p, jetNorm (F₁ - G₁) p ≤ e := fun p => by
    rw [show F₁ - G₁ = -(G₁ - F₁) by abel, jetNorm_neg]; exact hj₁ p
  have hjF₂G : ∀ p, jetNorm (F₂ - G₂) p ≤ e := fun p => by
    rw [show F₂ - G₂ = -(G₂ - F₂) by abel, jetNorm_neg]; exact hj₂ p
  have hjG₁ : ∀ p ∈ S, jetNorm G₁ p ≤ a₁ + e := fun p hp => by
    have := jetNorm_add_le (hGF₁.differentiable one_ne_zero p) (hF₁.differentiable one_ne_zero p)
    rw [show G₁ - F₁ + F₁ = G₁ by abel] at this
    linarith [hj₁ p, hja₁ p hp]
  -- the `C²` identity
  have hC2 := σ.localPairing_C2 hn hE h hS hN hK₁ hK₁S hK₁reg hO₁ hG₁ hG₂ (hoff hG₁0)
  -- Hessian differences
  have hH1 : σ.hessF (σ.cbasis h) N hh F₁ F₂ = σ.hessF (σ.cbasis h) N hh (F₁ - G₁) F₂ +
      σ.hessF (σ.cbasis h) N hh G₁ F₂ := by
    rw [← σ.hessF_add_left hn hN hh hFG₁ hG₁1 hF₂, sub_add_cancel]
  have hH2 : σ.hessF (σ.cbasis h) N hh G₁ F₂ = σ.hessF (σ.cbasis h) N hh G₁ (F₂ - G₂) +
      σ.hessF (σ.cbasis h) N hh G₁ G₂ := by
    rw [hessF_comm, hessF_comm hh G₁ (F₂ - G₂), hessF_comm hh G₁ G₂,
      ← σ.hessF_add_left hn hN hh hFG₂ hG₂1 hG₁1, sub_add_cancel]
  have bH1 := hCH (F₁ - G₁) F₂ hFG₁ hF₂ e a₂ he0 ha₂ (fun p _ => hjF₁G p) hja₂
  have bH2 := hCH G₁ (F₂ - G₂) hG₁1 hFG₂ (a₁ + e) e (by positivity) he0 hjG₁
    (fun p _ => hjF₂G p)
  -- Jacobi differences
  have hT : ∀ {W : V × ℝ → V × ℝ}, ContDiff ℝ 1 W → (∀ p ∈ S, p ∉ K₁ → W p = 0) →
      IsRegTest c N (speedFn N W) := fun hW hW0 =>
    isRegTest_speedFn hN hNb.continuous hNbS hW hK₁ hK₁S hK₁reg hW0
  have tF₁ := hT hF₁ (fun p hp hpK => hFoff p hp hpK)
  have tG₁ := hT hG₁1 (hoff hG₁0)
  have tF₂ := hT hF₂ (fun p hp hpK => hFoff p hp hpK)
  have tG₂ := hT hG₂1 (hoff hG₂0)
  have hsub : ∀ A B : V × ℝ → V × ℝ, (fun p => speedFn N A p - speedFn N B p) = speedFn N (A - B) :=
    fun A B => funext fun p => (speedFn_sub A B p).symm
  have hJ1 : σ.jacobiForm N (speedFn N F₁) (speedFn N F₂) =
      σ.jacobiForm N (speedFn N (F₁ - G₁)) (speedFn N F₂) +
        σ.jacobiForm N (speedFn N G₁) (speedFn N F₂) := by
    rw [← hsub, σ.jacobiForm_sub_left hV hE hN tF₁ tG₁ (isRegC1_speedFn hN hF₂)]; ring
  have hJ2 : σ.jacobiForm N (speedFn N G₁) (speedFn N F₂) =
      σ.jacobiForm N (speedFn N G₁) (speedFn N (F₂ - G₂)) +
        σ.jacobiForm N (speedFn N G₁) (speedFn N G₂) := by
    rw [jacobiForm_comm, jacobiForm_comm (f := speedFn N G₁) (g := speedFn N (F₂ - G₂)),
      jacobiForm_comm (f := speedFn N G₁) (g := speedFn N G₂), ← hsub,
      σ.jacobiForm_sub_left hV hE hN tF₂ tG₂ (isRegC1_speedFn hN hG₁1)]; ring
  have bJ1 := hCJ (F₁ - G₁) F₂ hFG₁ hF₂ (fun p hp hpK => by
    rw [Pi.sub_apply, show F₁ p = ζ p • W₁ p from rfl, hFoff p hp hpK, hoff hG₁0 p hp hpK,
      sub_zero]) e a₂ he0 ha₂
    (fun p _ => hjF₁G p) hja₂
  have bJ2 : |σ.jacobiForm N (speedFn N G₁) (speedFn N (F₂ - G₂))| ≤ CJ * ((a₁ + e) * e) :=
    hCJ G₁ (F₂ - G₂) hG₁1 hFG₂ (hoff hG₁0) (a₁ + e) e (by positivity) he0 hjG₁
      (fun p _ => hjF₂G p)
  rw [hH1, hH2, hJ1, hJ2, hC2]
  have key : |σ.hessF (σ.cbasis h) N hh (F₁ - G₁) F₂ + (σ.hessF (σ.cbasis h) N hh G₁ (F₂ - G₂) +
      σ.jacobiForm N (speedFn N G₁) (speedFn N G₂)) -
      (σ.jacobiForm N (speedFn N (F₁ - G₁)) (speedFn N F₂) +
        (σ.jacobiForm N (speedFn N G₁) (speedFn N (F₂ - G₂)) +
          σ.jacobiForm N (speedFn N G₁) (speedFn N G₂)))| ≤
      CH * (e * a₂) + CH * ((a₁ + e) * e) + CJ * (e * a₂) + CJ * ((a₁ + e) * e) := by
    have := abs_add_le (σ.hessF (σ.cbasis h) N hh (F₁ - G₁) F₂ + σ.hessF (σ.cbasis h) N hh G₁ (F₂ - G₂))
      (-(σ.jacobiForm N (speedFn N (F₁ - G₁)) (speedFn N F₂) +
        σ.jacobiForm N (speedFn N G₁) (speedFn N (F₂ - G₂))))
    have h1 := abs_add_le (σ.hessF (σ.cbasis h) N hh (F₁ - G₁) F₂) (σ.hessF (σ.cbasis h) N hh G₁ (F₂ - G₂))
    have h2 := abs_add_le (σ.jacobiForm N (speedFn N (F₁ - G₁)) (speedFn N F₂))
      (σ.jacobiForm N (speedFn N G₁) (speedFn N (F₂ - G₂)))
    rw [abs_neg] at this
    calc _ = |σ.hessF (σ.cbasis h) N hh (F₁ - G₁) F₂ + σ.hessF (σ.cbasis h) N hh G₁ (F₂ - G₂) +
          -(σ.jacobiForm N (speedFn N (F₁ - G₁)) (speedFn N F₂) +
            σ.jacobiForm N (speedFn N G₁) (speedFn N (F₂ - G₂)))| := by ring_nf
      _ ≤ _ := by linarith
  refine key.trans ?_
  have heε : e ≤ A * ε := le_rfl
  have hε2 : (a₁ + e) * e ≤ (a₁ + A) * A * ε := by
    have h1 : e ≤ A := by simp only [e]; nlinarith
    have : (a₁ + e) * e ≤ (a₁ + A) * e := mul_le_mul_of_nonneg_right (by linarith) he0
    calc (a₁ + e) * e ≤ (a₁ + A) * e := this
      _ = (a₁ + A) * A * ε := by simp only [e]; ring
  have he2 : e * a₂ = A * a₂ * ε := by simp only [e]; ring
  rw [he2]
  linarith [mul_le_mul_of_nonneg_left hε2 hCH0, mul_le_mul_of_nonneg_left hε2 hCJ0]

end HPerimeterData

end PansuC2
