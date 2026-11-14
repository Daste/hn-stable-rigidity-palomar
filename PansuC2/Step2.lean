/-
**CKL-RIG Theorem 4.1, Step 2** for `C²` hypersurfaces, and the final
form of CKL-RIG Theorem 1.1.

* `Astep b ch N` is the chart field of `Y_ω + u∇^H_Σ u` (`Y_ω = ωY`, `Y = (E_𝔖 − (H₀ − 2n)Id)Z`,
  `ω = dF/dα`): `Dψ̃[Astep] = ω⟨Y, ∇ψ⟩ + u⟨∇u, ∇ψ⟩` on `Σ_reg` (`fderiv_Astep`), continuous on `Σ_reg`,
  with `|N_H| |Astep| ≤ C_K` on compact parts of the charts (`|Y_ω + u∇u| ≤ C/|N_H|`).
* `weak_step2`: for `ψ ∈ C¹_c(Σ_reg)`, `∫⟨Y_ω + u∇u, ∇ψ⟩ = −∫ (F LF + 𝔢 + |∇u|² + 2n) ψ`, i.e.
  `F LF = −𝔢 − |∇u|² − 2n + div^H_Σ(Y_ω + u∇u)` weakly on `Σ_reg` (Step 2's density): from
  CKL-RIG Proposition 3.3 tested with `u cos²u ψ` (`jacobiForm_alpha_eq_zero_C3`), CKL-RIG Lemma 4.2 tested with
  `ωψ` (`weak_codazzi`), and the pointwise algebra (`step2_density`).
* `step2`: `∫ F LF dσ_H = −𝓔 − ∫|∇u|² dσ_H − 2n P₀(Σ)` (CKL-RIG Lemma B.1 for chart fields,
  `n ≥ 2`).
-/
module

public import PansuC2.CentreEnergyChart
public import PansuC2.DivergenceField
public import PansuC2.HessianXFLemmas
public import PansuC2.PairingNormal
public import PansuC2.Step2Pointwise
public import PansuC2.TranslationC3
public import PansuC2.WeakLF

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

/-! ### The field `Y_ω + u∇u` along a chart -/

section Field

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

variable (ch : C2Chart E S) (N : V × ℝ → V × ℝ) in
/-- `∇^H_Σ u = Σ_k (Pe_k u) Pe_k` (basis-free; `P` the projection onto `ν_H^⊥`). -/
def gUvec (y : E) : V :=
  ∑ k, uDer ch N y (liftC b ch N y (projPerp (nuC ch N y) (eV k))) • projPerp (nuC ch N y) (eV k)

variable (ch : C2Chart E S) (N : V × ℝ → V × ℝ) in
/-- `Y = (E_𝔖 − (H₀ − 2n)Id)Z = Dν[lift Z] − H₀Z + (2n − 2)Z`. -/
def Yvec (y : E) : V :=
  fderiv ℝ (nuC ch N) y (liftC b ch N y (I • nuC ch N y)) - H0C ch N y • (I • nuC ch N y) +
    (2 * (Module.finrank ℂ V : ℝ) - 2) • (I • nuC ch N y)

variable (ch : C2Chart E S) (N : V × ℝ → V × ℝ) in
/-- `Y_ω + u∇u = ωY + u∇u`. -/
def Wstep (y : E) : V := dFFn N (ch.φ y) • Yvec b ch N y + tiltC ch N y • gUvec b ch N y

variable (ch : C2Chart E S) (N : V × ℝ → V × ℝ) in
/-- The chart field of `Y_ω + u∇u`. -/
def Astep (y : E) : E := liftC b ch N y (Wstep b ch N y)

variable {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

lemma projPerp_mem {y : E} (hreg : (N (ch.φ y)).1 ≠ 0) (x : V) :
    projPerp (nuC ch N y) x ∈ horSpace (N (ch.φ y)) := by
  rw [mem_horSpace, nuC_smul_eq hreg, rip_rsmul_left, projPerp, rip_sub_right, rip_rsmul_right,
    rip_eq_real_inner, rip_nuC_self hreg]
  ring

lemma gUvec_mem {y : E} (hreg : (N (ch.φ y)).1 ≠ 0) : gUvec b ch N y ∈ horSpace (N (ch.φ y)) :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (projPerp_mem hreg _)

lemma Yvec_mem (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    Yvec b ch N y ∈ horSpace (N (ch.φ y)) := by
  have hZm : I • nuC ch N y ∈ horSpace (N (ch.φ y)) := mem_horSpace.mpr (I_nuC_mem hreg)
  exact Submodule.add_mem _ (Submodule.sub_mem _ (fderiv_nuC_mem hN hy hreg _)
    (Submodule.smul_mem _ _ hZm)) (Submodule.smul_mem _ _ hZm)

lemma Wstep_mem (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    Wstep b ch N y ∈ horSpace (N (ch.φ y)) :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (Yvec_mem b hN hy hreg))
    (Submodule.smul_mem _ _ (gUvec_mem b hreg))

/-- `E ↦ Eψ` is linear on `𝒟 ∩ TΣ`. -/
lemma horDer_add_smul (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (ψ : V × ℝ → ℝ) {X Y : V} (hX : X ∈ horSpace (N (ch.φ y)))
    (hY : Y ∈ horSpace (N (ch.φ y))) (r s : ℝ) :
    horDer ch ψ y (r • X + s • Y) = r * horDer ch ψ y X + s * horDer ch ψ y Y := by
  have e : lift ch y (r • X + s • Y) = r • lift ch y X + s • lift ch y Y := by
    rw [← liftLin_apply hE hN hy ⟨X, hX⟩, ← liftLin_apply hE hN hy ⟨Y, hY⟩,
      ← liftLin_apply hE hN hy ⟨r • X + s • Y, Submodule.add_mem _ (Submodule.smul_mem _ _ hX)
        (Submodule.smul_mem _ _ hY)⟩]
    have e' : (⟨r • X + s • Y, Submodule.add_mem _ (Submodule.smul_mem _ _ hX)
        (Submodule.smul_mem _ _ hY)⟩ : horSpace (N (ch.φ y))) = r • ⟨X, hX⟩ + s • ⟨Y, hY⟩ := rfl
    rw [e', map_add, map_smul, map_smul]
  simp only [horDer, e, map_add, map_smul, smul_eq_mul]

/-- `⟨Y, ∇ψ⟩ = Yψ`. -/
lemma codazziPair_eq_horDer_Yvec (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0)
    (ψ : V × ℝ → ℝ) : codazziPair ch N ψ y = horDer ch ψ y (Yvec b ch N y) := by
  have hZm : I • nuC ch N y ∈ horSpace (N (ch.φ y)) := mem_horSpace.mpr (I_nuC_mem hreg)
  rw [horDer_frame hE hN hy ψ (Yvec_mem b hN hy hreg), codazziPair]
  unfold frameSum
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp only
  rw [codazziY_eq hE hN hy hreg (hframe (N (ch.φ y)) c).2, Yvec, liftC_eq b hE hN hy hZm]

/-- `⟨∇u, ∇ψ⟩ = (∇u)ψ`. -/
lemma gradPair_eq_horDer_gUvec (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0)
    (ψ : V × ℝ → ℝ) : gradPair ch N (uFn N) ψ y = horDer ch ψ y (gUvec b ch N y) := by
  set P : Fin 𝔪 → V := fun k => projPerp (nuC ch N y) (eV k)
  have hP : ∀ k, P k ∈ horSpace (N (ch.φ y)) := fun k => projPerp_mem hreg _
  have hsub : ∀ (t : Finset (Fin 𝔪)) (a : Fin 𝔪 → ℝ),
      horDer ch ψ y (∑ k ∈ t, a k • P k) = ∑ k ∈ t, a k * horDer ch ψ y (P k) := by
    intro t a
    classical
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, horDer]
      rw [show lift ch y 0 = 0 from ?_, map_zero]
      have := liftLin_apply hE hN hy (0 : horSpace (N (ch.φ y)))
      rw [map_zero] at this
      exact this.symm
    | insert q t hq ih =>
      have hmem : ∑ k ∈ t, a k • P k ∈ horSpace (N (ch.φ y)) :=
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hP k)
      rw [Finset.sum_insert hq, Finset.sum_insert hq,
        show a q • P q + ∑ k ∈ t, a k • P k = a q • P q + (1 : ℝ) • ∑ k ∈ t, a k • P k by
          rw [one_smul], horDer_add_smul hE hN hy ψ (hP q) hmem, ih, one_mul]
  rw [gradPair_eq_form b hE hN hy hreg, gUvec, hsub]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [horDer, liftC_eq b hE hN hy (hP k)]
  rfl

/-- **The chart field of `Y_ω + u∇u`**: `Dψ̃[Astep] = ω⟨Y, ∇ψ⟩ + u⟨∇u, ∇ψ⟩` on `Σ_reg`. -/
theorem fderiv_Astep (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V) (hN : ChartNormal ch N)
    {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) (ψ : V × ℝ → ℝ) :
    fderiv ℝ (fun z => ψ (ch.φ z)) y (Astep b ch N y) =
      dFFn N (ch.φ y) * codazziPair ch N ψ y + tiltC ch N y * gradPair ch N (uFn N) ψ y := by
  rw [Astep, liftC_eq b hE hN hy (Wstep_mem b hN hy hreg)]
  change horDer ch ψ y (Wstep b ch N y) = _
  rw [Wstep, horDer_add_smul hE hN hy ψ (Yvec_mem b hN hy hreg) (gUvec_mem b hreg),
    codazziPair_eq_horDer_Yvec b hE hN hy hreg, gradPair_eq_horDer_gUvec b hE hN hy hreg]

/-- The field `Y_ω + u∇u` is continuous on `Σ_reg`. -/
lemma continuousOn_Astep (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) :
    ContinuousOn (Astep b ch N) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} := by
  intro y hyr
  obtain ⟨hy, hreg⟩ := hyr
  have hop : {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} ∈ 𝓝 y := (isOpen_reg hN).mem_nhds ⟨hy, hreg⟩
  have hν := continuousAt_nuC hN hy hreg
  have hu : ContinuousAt (uDer ch N) y :=
    ((contDiffAt_tiltC hN hy hreg).fderiv_right (m := 0) le_rfl).continuousAt
  have ht : ContinuousAt (tiltC ch N) y := (contDiffAt_tiltC hN hy hreg).continuousAt
  have hω : ContinuousAt (fun z => dFFn N (ch.φ z)) y :=
    (contDiff_dFp.continuous.continuousAt).comp (contDiffAt_alphaC hN hy hreg).continuousAt
  have hH : ContinuousAt (H0C ch N) y := (continuousOn_H0C hE hN).continuousAt hop
  have hZ : ContinuousAt (fun z => I • nuC ch N z) y := hν.const_smul I
  have hY : ContinuousAt (Yvec b ch N) y := by
    have h1 : ContinuousAt (fun z => fderiv ℝ (nuC ch N) z (liftC b ch N z (I • nuC ch N z))) y :=
      (continuousAt_fderiv_nuC hN hy hreg).clm_apply (continuousAt_liftC_comp b hN hy hZ)
    exact (h1.sub (hH.smul hZ)).add (continuousAt_const.smul hZ)
  have hg : ContinuousAt (gUvec b ch N) y := by
    refine tendsto_finsetSum _ fun k _ => ?_
    exact (hu.clm_apply (continuousAt_liftC_comp b hN hy (continuousAt_projPerp hν _))).smul
      (continuousAt_projPerp hν _)
  have hW : ContinuousAt (Wstep b ch N) y := (hω.smul hY).add (ht.smul hg)
  exact (continuousAt_liftC_comp b hN hy hW).continuousWithinAt

lemma abs_dFp_le (a : ℝ) : |dFp a| ≤ Real.pi / 2 + 1 := by
  unfold dFp
  have h1 : |Real.arctan a| ≤ Real.pi / 2 := by
    rw [abs_le]; exact ⟨(Real.neg_pi_div_two_lt_arctan a).le, (Real.arctan_lt_pi_div_two a).le⟩
  have hpos : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have h2 : |a / (1 + a ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    nlinarith [abs_nonneg a, sq_abs a, sq_nonneg (|a| - 1)]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **`|Y_ω + u∇u| ≤ C/|N_H|`** on compact parts of a chart (CKL-RIG Lemma 3.5), if `H₀ ≡ 2n` on
`Σ_reg`. -/
lemma exists_Astep_bound (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N)
    (hH : ∀ y ∈ ch.U, (N (ch.φ y)).1 ≠ 0 → H0C ch N y = 2 * (Module.finrank ℂ V : ℝ))
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ch.U) :
    ∃ B, 0 ≤ B ∧ ∀ y ∈ K, (N (ch.φ y)).1 ≠ 0 →
      ‖(N (ch.φ y)).1‖ * ‖Astep b ch N y‖ ≤ B := by
  obtain ⟨BL, hBL0, hBL⟩ := exists_lift_bound hE hN b hK hKU
  have hNc : ContinuousOn (fderiv ℝ (fun z => N (ch.φ z))) ch.U :=
    hN.contDiff.continuousOn_fderiv_of_isOpen ch.isOpen le_rfl
  obtain ⟨BN, hBN0, hBN⟩ := exists_nonneg_bound (F := E →L[ℝ] V × ℝ) hK (hNc.mono hKU)
  set n : ℝ := (Module.finrank ℂ V : ℝ)
  set m : ℝ := (𝔪 : ℝ)
  refine ⟨BL * ((Real.pi / 2 + 1) * (BN * BL + (4 * n + 2)) + Real.pi / 2 * (m * (8 * BN * BL))),
    by positivity, fun y hy hreg => ?_⟩
  have hyU := hKU hy
  have hu1 := hN.unit _ (ch.mapsTo hyU)
  set r := ‖(N (ch.φ y)).1‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := by nlinarith [sq_nonneg (N (ch.φ y)).2]
  have hν1 : ‖nuC ch N y‖ = 1 := norm_nuOf hreg
  have hZ1 : ‖I • nuC ch N y‖ = 1 := by rw [norm_smul, Complex.norm_I, one_mul, hν1]
  have hZm : I • nuC ch N y ∈ horSpace (N (ch.φ y)) := mem_horSpace.mpr (I_nuC_mem hreg)
  -- `|Y|`
  have hYb : r * ‖Yvec b ch N y‖ ≤ BN * BL + (4 * n + 2) := by
    have h1 : r * ‖fderiv ℝ (nuC ch N) y (liftC b ch N y (I • nuC ch N y))‖ ≤ BN * BL := by
      rw [liftC_eq b hE hN hyU hZm]
      refine (norm_mul_fderiv_nuC_le hN hyU hreg _).trans ?_
      refine ((fderiv ℝ (fun z => N (ch.φ z)) y).le_opNorm _).trans ?_
      have := hBL y hy _ hZm
      rw [hZ1, mul_one] at this
      exact mul_le_mul (hBN y hy) this (norm_nonneg _) hBN0
    have hH0 := hH y hyU hreg
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h2 : ‖Yvec b ch N y‖ ≤ ‖fderiv ℝ (nuC ch N) y (liftC b ch N y (I • nuC ch N y))‖ +
        (4 * n + 2) := by
      rw [Yvec]
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
      rw [norm_smul (H0C ch N y) (I • nuC ch N y),
        norm_smul (2 * (Module.finrank ℂ V : ℝ) - 2) (I • nuC ch N y), hZ1, mul_one, mul_one, hH0,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n)]
      have : |2 * n - 2| ≤ 2 * n + 2 := by
        rw [abs_le]; constructor <;> linarith
      linarith
    calc r * ‖Yvec b ch N y‖ ≤ r * (‖fderiv ℝ (nuC ch N) y (liftC b ch N y (I • nuC ch N y))‖ +
          (4 * n + 2)) := mul_le_mul_of_nonneg_left h2 hr0
      _ ≤ BN * BL + (4 * n + 2) := by nlinarith
  -- `|∇u|`
  have hgb : ‖gUvec b ch N y‖ ≤ m * (8 * BN * BL) := by
    have hDu : ‖uDer ch N y‖ ≤ 2 * BN :=
      (norm_fderiv_tiltC_le hN hyU hreg).trans (by
        have := hBN y hy
        rw [show (fun z => N (ch.φ z)) = N ∘ ch.φ from rfl] at *
        linarith)
    have hk : ∀ k, ‖uDer ch N y (liftC b ch N y (projPerp (nuC ch N y) (eV k))) •
        projPerp (nuC ch N y) (eV k)‖ ≤ 8 * BN * BL := by
      intro k
      have hP2 : ‖projPerp (nuC ch N y) (eV k)‖ ≤ 2 := by
        have := norm_projPerp_le hν1 (eV k : V)
        rwa [norm_eV, mul_one] at this
      have hl : ‖liftC b ch N y (projPerp (nuC ch N y) (eV k))‖ ≤ BL * 2 := by
        rw [liftC_eq b hE hN hyU (projPerp_mem hreg _)]
        exact (hBL y hy _ (projPerp_mem hreg _)).trans (mul_le_mul_of_nonneg_left hP2 hBL0)
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |uDer ch N y (liftC b ch N y (projPerp (nuC ch N y) (eV k)))| ≤ 2 * BN * (BL * 2) := by
        rw [← Real.norm_eq_abs]
        exact ((uDer ch N y).le_opNorm _).trans (mul_le_mul hDu hl (norm_nonneg _) (by positivity))
      calc |uDer ch N y (liftC b ch N y (projPerp (nuC ch N y) (eV k)))| *
            ‖projPerp (nuC ch N y) (eV k)‖ ≤ 2 * BN * (BL * 2) * 2 :=
            mul_le_mul h1 hP2 (norm_nonneg _) (by positivity)
        _ = 8 * BN * BL := by ring
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    simp [m]
  -- `|ω|`, `|u|`
  have hω : |dFFn N (ch.φ y)| ≤ Real.pi / 2 + 1 := abs_dFp_le _
  have hu : |tiltC ch N y| ≤ Real.pi / 2 := (abs_tiltOf hu1 hreg).le
  have hW : r * ‖Wstep b ch N y‖ ≤
      (Real.pi / 2 + 1) * (BN * BL + (4 * n + 2)) + Real.pi / 2 * (m * (8 * BN * BL)) := by
    rw [Wstep]
    have e1 : ‖dFFn N (ch.φ y) • Yvec b ch N y‖ = |dFFn N (ch.φ y)| * ‖Yvec b ch N y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    have e2 : ‖tiltC ch N y • gUvec b ch N y‖ = |tiltC ch N y| * ‖gUvec b ch N y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    calc r * ‖dFFn N (ch.φ y) • Yvec b ch N y + tiltC ch N y • gUvec b ch N y‖
        ≤ r * (|dFFn N (ch.φ y)| * ‖Yvec b ch N y‖ + |tiltC ch N y| * ‖gUvec b ch N y‖) := by
          rw [← e1, ← e2]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hr0
      _ = |dFFn N (ch.φ y)| * (r * ‖Yvec b ch N y‖) + |tiltC ch N y| * (r * ‖gUvec b ch N y‖) := by
          ring
      _ ≤ (Real.pi / 2 + 1) * (BN * BL + (4 * n + 2)) + Real.pi / 2 * (m * (8 * BN * BL)) := by
          have a1 : |dFFn N (ch.φ y)| * (r * ‖Yvec b ch N y‖) ≤ (Real.pi / 2 + 1) * (BN * BL + (4 * n + 2)) :=
            mul_le_mul hω hYb (by positivity) (by positivity)
          have hrg : r * ‖gUvec b ch N y‖ ≤ m * (8 * BN * BL) := by
            calc r * ‖gUvec b ch N y‖ ≤ 1 * ‖gUvec b ch N y‖ :=
                  mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)
              _ ≤ m * (8 * BN * BL) := by rw [one_mul]; exact hgb
          have a2 : |tiltC ch N y| * (r * ‖gUvec b ch N y‖) ≤ Real.pi / 2 * (m * (8 * BN * BL)) :=
            mul_le_mul hu hrg (by positivity) (by positivity)
          linarith
  have hA : ‖Astep b ch N y‖ ≤ BL * ‖Wstep b ch N y‖ := by
    rw [Astep, liftC_eq b hE hN hyU (Wstep_mem b hN hyU hreg)]
    exact hBL y hy _ (Wstep_mem b hN hyU hreg)
  calc r * ‖Astep b ch N y‖ ≤ r * (BL * ‖Wstep b ch N y‖) := mul_le_mul_of_nonneg_left hA hr0
    _ = BL * (r * ‖Wstep b ch N y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hW hBL0

end Field

/-! ### The weak Step-2 identity and Step 2 -/

section Weak

variable [FiniteDimensional ℝ E] {ι : Type*} {c : ι → C2Chart E S} {N : V × ℝ → V × ℝ}

/-- The Step-2 density `F LF + 𝔢 + |∇^H_Σ u|² + 2n`. -/
def step2Dens (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (y : E) : ℝ :=
  FC ch N y * LFC ch N y + centreEnergyC ch N y + gradUSqC ch N y + 2 * (Module.finrank ℂ V : ℝ)

/-- `|E_u|² = |∇u|² + 2Zu + 1` (CKL-RIG (2.7)). -/
lemma EuSqC_eq_gradU {ch : C2Chart E S} (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) {y : E} (hy : y ∈ ch.U) (hreg : (N (ch.φ y)).1 ≠ 0) :
    EuSqC ch N y = gradUSqC ch N y + 2 * ZuC ch N y + 1 := by
  have hZm : I • nuC ch N y ∈ horSpace (N (ch.φ y)) := mem_horSpace.mpr (I_nuC_mem hreg)
  have hZu : ZuC ch N y = frameSum (N (ch.φ y)) fun X =>
      uDer ch N y (lift ch y X) * rip X (I • nuC ch N y) := by
    rw [ZuC, clm_lift_frame hE hN hy (uDer ch N y) hZm]
    unfold frameSum
    exact Finset.sum_congr rfl fun a _ => by rw [smul_eq_mul, mul_comm]
  have hz2 := sum_hframe_Z_sq (ch := ch) (N := N) hreg
  rw [hZu, EuSqC, gradUSqC]
  unfold frameSum
  rw [← hz2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [rip_comm (I • nuC ch N y)]
  ring

lemma continuousOn_gradUSqC {ch : C2Chart E S} (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : ChartNormal ch N) :
    ContinuousOn (gradUSqC ch N) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} := by
  have hu : ContDiffOn ℝ 1 (fun y => uFn N (ch.φ y)) {y | y ∈ ch.U ∧ (N (ch.φ y)).1 ≠ 0} :=
    fun y hy => (contDiffAt_tiltC hN hy.1 hy.2).contDiffWithinAt
  exact (continuousOn_gradPair hE hN hu hu).congr fun y _ => by
    simp only [gradUSqC, gradPair, horDer_uFn, sq]

namespace HPerimeterData

variable [MeasurableSpace E] [BorelSpace E] (σ : HPerimeterData S c)

lemma continuousOn_step2Dens (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN : IsUnitNormal S c N) (i : ι) :
    ContinuousOn (step2Dens (c i) N) {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0} := by
  have b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E :=
    Module.finBasisOfFinrankEq ℝ E (by rw [hE, finrank_real_of_complex])
  have he : ContinuousOn (centreEnergyC (c i) N) {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0} :=
    ((continuousOn_zForm b (hN.chart i)).add (continuousOn_EuForm b (hN.chart i))).congr
      fun y hy => centreEnergyC_eq_form b hE (hN.chart i) hy.1 hy.2
  exact ((((continuousOn_FC hN i).mul (continuousOn_LFC hE hN i)).add he).add
    (continuousOn_gradUSqC hE (hN.chart i))).add continuousOn_const


lemma integrable_gradU (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) : σ.Integrable N fun i y => gradUSqC (c i) N y := by
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis (σ.cbasis h)
  intro i hi
  have h1 := ((σ.integrable_Eu hV h hN i hi).sub ((σ.integrable_beta hV h hN i hi).const_mul 2)).add
    (σ.integrable_one hV h hN i hi)
  refine h1.congr_fun (fun y hy => ?_) (c i).isOpen.measurableSet
  by_cases h0 : (N ((c i).φ y)).1 = 0
  · simp [weight_eq_zero h0]
  · simp only [Pi.add_apply, Pi.sub_apply, EuSqC_eq_gradU hE (hN.chart i) hy h0]
    ring

lemma integrable_step2Dens (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) : σ.Integrable N fun i y => step2Dens (c i) N y := by
  intro i hi
  have h1 := (((σ.integrable_FLF hV h hN i hi).add (σ.integrable_energy hV h hN i hi)).add
    (σ.integrable_gradU hV h hN i hi)).add
    ((σ.integrable_one hV h hN i hi).const_mul (2 * (Module.finrank ℂ V : ℝ)))
  refine h1.congr_fun (fun y _ => ?_) (c i).isOpen.measurableSet
  simp only [Pi.add_apply, step2Dens]
  ring

lemma integrable_step2Dens_test (hV : 0 < Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪)
    (hN : IsUnitNormal S c N) {ψ : V × ℝ → ℝ} (hψ : IsRegTest c N ψ) :
    σ.Integrable N fun i y => step2Dens (c i) N y * ψ ((c i).φ y) := by
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis (σ.cbasis h)
  obtain ⟨τ, hτ, hψ0⟩ := hψ.2
  intro i hi
  refine σ.integrableOn_of_reg_vanish hV hE hN hi ?_ (fun y _ h0 => by simp [weight, h0]) hτ
    (fun y hy hlt => by beta_reduce; rw [hψ0 _ ((c i).mapsTo hy) hlt.le, mul_zero, mul_zero])
  have hreg : {y | y ∈ (c i).U ∧ (N ((c i).φ y)).1 ≠ 0} ⊆ (c i).U := fun y hy => hy.1
  exact ((σ.continuousOn_weight hN i).mono hreg).mul
    ((continuousOn_step2Dens hE hN i).mul ((hψ.1 i).continuousOn.mono hreg))

/-- **CKL-RIG Theorem 4.1 Step 2, weak density identity** (`C²` hypersurfaces, `n ≥ 2`,
`H₀ ≡ 2n` on `Σ_reg`): for every `ψ ∈ C¹_c(Σ_reg)`,
`∫⟨Y_ω + u∇u, ∇^H_Σ ψ⟩ dσ_H = −∫ (F LF + 𝔢 + |∇^H_Σ u|² + 2n) ψ dσ_H`, i.e.
`F LF = −𝔢 − |∇^H_Σ u|² − 2n + div^H_Σ(Y_ω + u∇^H_Σ u)` weakly on `Σ_reg`. -/
theorem weak_step2 (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪) (hS : IsCompact S)
    (hN : IsUnitNormal S c N)
    (hH0 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ))) {ψ : V × ℝ → ℝ} (hψ : IsRegTest c N ψ) :
    σ.integral N (fun i y => fderiv ℝ (fun z => ψ ((c i).φ z)) y (Astep (σ.cbasis h) (c i) N y)) =
      -σ.integral N (fun i y => step2Dens (c i) N y * ψ ((c i).φ y)) := by
  set cb := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis cb
  have hV : 0 < Module.finrank ℂ V := by omega
  set φ₁ : V × ℝ → ℝ := fun p => G1 (alphaFn N p) * ψ p
  set φ₂ : V × ℝ → ℝ := fun p => dFFn N p * ψ p
  have hφ₁ : IsRegTest c N φ₁ := hψ.mul_left hN (isRegC1_comp_alphaFn hN contDiff_G1)
  have hφ₂ : IsRegTest c N φ₂ := hψ.mul_left hN (isRegC1_comp_alphaFn hN contDiff_dFp)
  -- CKL-RIG Proposition 3.3 tested with `u cos²u ψ`
  have h0a : σ.integral N (jacDens c N (alphaFn N) φ₁) = 0 :=
    σ.jacobiForm_alpha_eq_zero_C3 hn hE hS hN hH0 hφ₁
  -- CKL-RIG Lemma 4.2 tested with `ωψ`
  have h0b : σ.integral N (fun i y => codazziPair (c i) N φ₂ y) = 0 := by
    rw [σ.weak_codazzi hV h hN hφ₂]
    have : σ.integral N (fun i y => alphaC (c i) N y *
        (H0C (c i) N y - 2 * (Module.finrank ℂ V : ℝ)) * φ₂ ((c i).φ y)) =
        σ.integral N (fun _ _ => 0) := σ.integral_congr_reg fun i _ y hy hr => by
          rw [hH0 i y hy hr, sub_self, mul_zero, zero_mul]
    rw [this]
    simp [HPerimeterData.integral]
  have i1 := σ.integrable_codazziPair hV h hN hφ₂
  have i2 := σ.integrable_jacDens hV hE hN (isRegC1_alphaFn hN) hφ₁
  have i3 := σ.integrable_step2Dens_test hV h hN hψ
  have hlin := σ.integral_lincomb (N := N)
    (k := fun i y => fderiv ℝ (fun z => ψ ((c i).φ z)) y (Astep cb (c i) N y)) 1 1 (-1) i1 i2 i3
    fun i _ y hy hreg => by
      have hψd : DifferentiableAt ℝ (fun z => ψ ((c i).φ z)) y :=
        ((hψ.1 i).contDiffAt ((c i).isOpen.mem_nhds hy)).differentiableAt one_ne_zero
      rw [fderiv_Astep cb hE (hN.chart i) hy hreg, codazziPair_omega_mul hN hy hreg hψd,
        jacDens_alpha_G1 hN hy hreg hψd]
      have hs := step2_density cb hE (hN.chart i) hy hreg (hH0 i y hy hreg)
      simp only [step2Dens] at hs ⊢
      linear_combination ψ ((c i).φ y) * hs
  rw [hlin, h0a, h0b]
  ring

/-- **CKL-RIG Theorem 4.1, Step 2** (`C²` hypersurfaces, `n ≥ 2`, `H₀ ≡ 2n` on `Σ_reg`):
`∫_Σ F LF dσ_H = −𝓔 − ∫_Σ |∇^H_Σ u|² dσ_H − 2n P₀(Σ)`. The divergence of `Y_ω + u∇u` integrates to
zero by CKL-RIG Lemma B.1 (chart-field form), `|Y_ω + u∇u| ≤ C/|N_H|`. -/
theorem step2 (hn : 2 ≤ Module.finrank ℂ V) (h : Module.finrank ℝ E = 𝔪) (hS : IsCompact S)
    (hN : IsUnitNormal S c N)
    (hH0 : HZeroEq c N (2 * (Module.finrank ℂ V : ℝ))) :
    σ.integral N (fun i y => FC (c i) N y * LFC (c i) N y) =
      -σ.cEnergy N - σ.IgradU N - 2 * (Module.finrank ℂ V : ℝ) * σ.P0 N := by
  set cb := σ.cbasis h
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V := finrank_E_of_basis cb
  have hV : 0 < Module.finrank ℂ V := by omega
  have hcutC : ∀ τ > 0, IsChartC1 c (cutoff N τ) := fun τ hτ i y hy =>
    (contDiffAt_cutoff (hN.chart i) hτ hy).contDiffWithinAt
  have hext := σ.divergence_extension_cut_field hn h hN (A := fun i => Astep cb (c i) N)
    (fun i => continuousOn_Astep cb hE (hN.chart i))
    (fun i _ K hK hKU => exists_Astep_bound cb hE (hN.chart i) (hH0 i) hK hKU)
    (F := fun i y => step2Dens (c i) N y) (ψ := fun _ => 1) (fun i => contDiffOn_const)
    (σ.integrable_step2Dens hV h hN) fun τ hτ => by
      have htest : IsRegTest c N (cutoff N τ) :=
        ⟨hcutC τ hτ, τ, hτ, fun p _ hle => cutoff_eq_zero hτ hle⟩
      have hw := σ.weak_step2 hn h hS hN hH0 htest
      simp only [one_mul]
      rw [hw]
      congr 1
      exact σ.integral_congr_reg fun i _ y _ _ => mul_comm _ _
  have hzero : σ.integral N (fun i y => fderiv ℝ (fun z => (fun _ : V × ℝ => (1 : ℝ)) ((c i).φ z)) y
      (Astep cb (c i) N y)) = 0 := by
    simp [HPerimeterData.integral]
  rw [hzero] at hext
  have hg : σ.integral N (fun i y => step2Dens (c i) N y) = 0 := by linarith
  have iA : σ.Integrable N fun i y => FC (c i) N y * LFC (c i) N y + centreEnergyC (c i) N y +
      gradUSqC (c i) N y := fun i hi =>
    (((σ.integrable_FLF hV h hN i hi).add (σ.integrable_energy hV h hN i hi)).add
      (σ.integrable_gradU hV h hN i hi)).congr_fun (fun y _ => by simp only [Pi.add_apply]; ring)
      (c i).isOpen.measurableSet
  have l1 := σ.integral_lincomb (N := N) (k := fun i y => step2Dens (c i) N y) 1
    (2 * (Module.finrank ℂ V : ℝ)) 0 iA (σ.integrable_one hV h hN) (σ.integrable_one hV h hN)
    fun i _ y _ _ => by simp only [step2Dens]; ring
  have l2 := σ.integral_lincomb (N := N) (k := fun i y => FC (c i) N y * LFC (c i) N y +
      centreEnergyC (c i) N y + gradUSqC (c i) N y) 1 1 1 (σ.integrable_FLF hV h hN)
    (σ.integrable_energy hV h hN) (σ.integrable_gradU hV h hN) fun i _ y _ _ => by ring
  rw [l2] at l1
  simp only [cEnergy, IgradU, P0]
  linarith

end HPerimeterData

end Weak

end PansuC2
