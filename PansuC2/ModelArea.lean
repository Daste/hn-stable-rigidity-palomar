/-
CKL-JS Corollary 3.2: the area densities of `𝒮` in the meridian chart,
`ι^*σ₁ = cos^{2n−1}u du dvol_{𝕊^{2n−1}}` and `ι^*σ_H = cos^{2n}u du dvol_{𝕊^{2n−1}}`.

`σ₁` is the `g₁`-area, so in the chart its density with respect to `du dvol_{𝕊^{2n−1}}` is
`√det G`, where `G` is the `g₁`-Gram matrix of the images under `dι` of an orthonormal basis of
`T_{(u,ζ)}(ℝ × 𝕊^{2n−1})`. We take the orthonormal basis `∂_u`, `iζ`, `w_1, …, w_m` with
`(w_k)` orthonormal and complex-orthogonal to `ζ` (`m = 2n − 2` for a basis; the computation holds
for any `m`). Then `G` is block diagonal, `det G = cos^{2(m+1)} u`, and `σ_H = cos u σ₁`.
-/
module

public import PansuC2.CharInterior

@[expose] public section

open Complex Matrix

noncomputable section

namespace PansuC2

open Heis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The chart directions `(a, w)`: `∂_u`, `iζ`, `w_k`. -/
def chartDir (ζ : V) {m : ℕ} (w : Fin m → V) : Fin 2 ⊕ Fin m → ℝ × V
  | Sum.inl 0 => (1, 0)
  | Sum.inl 1 => (0, I • ζ)
  | Sum.inr k => (0, w k)

/-- The `g₁`-Gram matrix of the chart tangent vectors. -/
def gramChart (u : ℝ) (ζ : V) {m : ℕ} (w : Fin m → V) : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℝ :=
  fun i j => g1 (ι u ζ) (Xc u (chartDir ζ w i).1 ζ (chartDir ζ w i).2)
    (Xc u (chartDir ζ w j).1 ζ (chartDir ζ w j).2)

/-- The chart directions are orthonormal in `ℝ × V` (`ℝ × T_ζ𝕊^{2n−1}`). -/
lemma chartDir_orthonormal {ζ : V} (hζ : ‖ζ‖ = 1) {m : ℕ} {w : Fin m → V}
    (hw : ∀ k l, rip (w k) (w l) = if k = l then 1 else 0) (hwζ : ∀ k, inner ℂ ζ (w k) = 0)
    (i j : Fin 2 ⊕ Fin m) :
    (chartDir ζ w i).1 * (chartDir ζ w j).1 + rip (chartDir ζ w i).2 (chartDir ζ w j).2 =
      if i = j then 1 else 0 := by
  have hwζ' : ∀ k, inner ℂ (w k) ζ = 0 := fun k => inner_w_zeta (hwζ k)
  have hIζ : rip (I • ζ) (I • ζ) = 1 := by rw [rip_I_I, rip_self, hζ]; norm_num
  have hIw : ∀ k, rip (I • ζ) (w k) = 0 := fun k => by simp [rip, inner_smul_left, hwζ]
  have hwI : ∀ k, rip (w k) (I • ζ) = 0 := fun k => by rw [rip_comm]; exact hIw k
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;> simp [chartDir, hIζ]
  · fin_cases i <;> simp [chartDir, hIw]
  · fin_cases j <;> simp [chartDir, hwI]
  · simp only [chartDir, zero_mul, zero_add, hw, Sum.inr.injEq]

/-- `|cos u e^{−iu}|² = cos²u`. -/
lemma conj_chart_coeff_mul (u : ℝ) :
    (starRingEnd ℂ) ((Real.cos u : ℂ) * eJ (-u)) * ((Real.cos u : ℂ) * eJ (-u)) =
      ((Real.cos u ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> trig_simp <;> trig_close

lemma g1_Xc (u : ℝ) {ζ : V} (hζ : ‖ζ‖ = 1) (a b : ℝ) (w w' : V) :
    g1 (ι u ζ) (Xc u a ζ w) (Xc u b ζ w') =
      rip (Xc u a ζ w).1 (Xc u b ζ w').1 +
        (Real.cos u ^ 2 * (inner ℂ ζ w).im) * (Real.cos u ^ 2 * (inner ℂ ζ w').im) := by
  rw [g1, Θ_Xc hζ, Θ_Xc hζ]

/-- The Gram matrix is block diagonal: `[[1, −cos²u], [−cos²u, cos²u + cos⁴u]] ⊕ cos²u·Id`. -/
theorem gramChart_eq {u : ℝ} {ζ : V} (hζ : ‖ζ‖ = 1) {m : ℕ} {w : Fin m → V}
    (hw : ∀ k l, rip (w k) (w l) = if k = l then 1 else 0) (hwζ : ∀ k, inner ℂ ζ (w k) = 0) :
    gramChart u ζ w = fromBlocks
      !![1, -Real.cos u ^ 2; -Real.cos u ^ 2, Real.cos u ^ 2 + Real.cos u ^ 4] 0 0
      (Real.cos u ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  set c : ℂ := (Real.cos u : ℂ) * eJ (-u)
  have hwζ' : ∀ k, inner ℂ (w k) ζ = 0 := fun k => inner_w_zeta (hwζ k)
  -- horizontal parts
  have X0 : (Xc u 1 ζ 0).1 = -Zm u ζ := by rw [Xc_fst]; simp
  have X1 : (Xc u 0 ζ (I • ζ)).1 = c • (I • ζ) := by rw [Xc_fst]; simp [c]
  have Xk : ∀ k, (Xc u 0 ζ (w k)).1 = c • w k := fun k => by rw [Xc_fst]; simp [c]
  -- inner products
  have iζζ : inner ℂ ζ ζ = 1 := inner_self_unit hζ
  have iI : inner ℂ ζ (I • ζ) = I := by rw [inner_smul_right, iζζ, mul_one]
  have iw : ∀ k, inner ℂ ζ (w k) = 0 := hwζ
  have r00 : rip (-Zm u ζ) (-Zm u ζ) = 1 := by
    rw [rip_neg_left, rip_neg_right, neg_neg, rip_self, norm_Zm hζ]; norm_num
  have rcc : ∀ x y : V, rip (c • x) (c • y) = Real.cos u ^ 2 * rip x y := by
    intro x y
    have hcc : (starRingEnd ℂ) c * c = ((Real.cos u ^ 2 : ℝ) : ℂ) := conj_chart_coeff_mul u
    simp only [rip, inner_smul_left, inner_smul_right, ← mul_assoc]
    rw [mul_comm c, hcc, Complex.re_ofReal_mul]
  have rZc : ∀ y : V, rip (-Zm u ζ) (c • y) =
      -((starRingEnd ℂ) (I * eJ (-(2 * u))) * c * inner ℂ ζ y).re := by
    intro y; simp only [Zm, nuH, smul_smul, rip_neg_left, rip_smul_smul]
  have r01 : rip (-Zm u ζ) (c • (I • ζ)) = -Real.cos u ^ 2 := by
    rw [rZc, iI]; simp only [c]; trig_simp; trig_close
  have r0k : ∀ k, rip (-Zm u ζ) (c • w k) = 0 := fun k => by rw [rZc, iw]; simp
  have r11 : rip (c • (I • ζ)) (c • (I • ζ)) = Real.cos u ^ 2 := by
    rw [rcc, rip_I_I, rip_self, hζ]; ring
  have r1k : ∀ k, rip (c • (I • ζ)) (c • w k) = 0 := fun k => by
    rw [rcc]; simp [rip, inner_smul_left, iw]
  have imI : (inner ℂ ζ (I • ζ)).im = 1 := by rw [iI]; simp
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      simp only [gramChart, chartDir, g1_Xc u hζ, fromBlocks_apply₁₁, X0, X1, inner_zero_right,
        Complex.zero_im, mul_zero, add_zero, imI, mul_one] <;> simp
    · rw [r00]
    · rw [r01]
    · rw [rip_comm, r01]
    · rw [r11]; ring
  · fin_cases i <;>
      simp only [gramChart, chartDir, g1_Xc u hζ, fromBlocks_apply₁₂, X0, X1, Xk, inner_zero_right,
        Complex.zero_im, mul_zero, add_zero, iw, Matrix.zero_apply, r0k, r1k]
  · fin_cases j <;>
      simp only [gramChart, chartDir, g1_Xc u hζ, fromBlocks_apply₂₁, X0, X1, Xk, inner_zero_right,
        Complex.zero_im, mul_zero, add_zero, zero_mul, iw, Matrix.zero_apply] <;>
      rw [rip_comm] <;> simp only [r0k, r1k]
  · simp only [gramChart, chartDir, g1_Xc u hζ, fromBlocks_apply₂₂, Xk, iw, Complex.zero_im,
      mul_zero, add_zero, rcc, hw, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

/-- CKL-JS Corollary 3.2: `det G = cos^{2(m+1)} u`, so `ι^*σ₁` has density `√det G = cos^{m+1} u` and
`ι^*σ_H = cos u · ι^*σ₁` has density `cos^{m+2} u` (`m + 2 = 2n`). -/
theorem area_density_model {u : ℝ} (hu : |u| < Real.pi / 2) {ζ : V} (hζ : ‖ζ‖ = 1) {m : ℕ}
    {w : Fin m → V} (hw : ∀ k l, rip (w k) (w l) = if k = l then 1 else 0)
    (hwζ : ∀ k, inner ℂ ζ (w k) = 0) :
    (gramChart u ζ w).det = Real.cos u ^ (2 * (m + 1)) ∧
    Real.sqrt (gramChart u ζ w).det = Real.cos u ^ (m + 1) ∧
    Real.cos u * Real.sqrt (gramChart u ζ w).det = Real.cos u ^ (m + 2) := by
  have hc := cos_pos_of_abs_lt hu
  have hdet : (gramChart u ζ w).det = Real.cos u ^ (2 * (m + 1)) := by
    rw [gramChart_eq hζ hw hwζ, det_fromBlocks_zero₂₁, det_fin_two_of, det_smul, det_one,
      Fintype.card_fin]
    ring
  refine ⟨hdet, ?_, ?_⟩
  · rw [hdet, show 2 * (m + 1) = (m + 1) * 2 by ring, pow_mul, Real.sqrt_sq (by positivity)]
  · rw [hdet, show 2 * (m + 1) = (m + 1) * 2 by ring, pow_mul, Real.sqrt_sq (by positivity)]; ring

/-- `iζ, w_1, …, w_m` is an orthonormal frame of `ζ^⊥ = T_ζ𝕊^{2n−1}` when `(w_k)` is orthonormal and
spans `ζ^{⊥_ℂ}`. -/
def sphereFrame {ζ : V} (hζ : ‖ζ‖ = 1) {m : ℕ} (w : Fin m → V)
    (hw : ∀ k l, rip (w k) (w l) = if k = l then 1 else 0) (hwζ : ∀ k, inner ℂ ζ (w k) = 0)
    (hspan : ∀ v, inner ℂ ζ v = 0 → v = ∑ k, rip v (w k) • w k) : HFrame ζ (m + 1) where
  E := Fin.cons (I • ζ) w
  orth := by
    have hIζ : rip (I • ζ) (I • ζ) = 1 := by rw [rip_I_I, rip_self, hζ]; norm_num
    have hIw : ∀ k, rip (I • ζ) (w k) = 0 := fun k => by simp [rip, inner_smul_left, hwζ]
    intro a b
    induction a using Fin.cases <;> induction b using Fin.cases <;>
      simp [hIζ, hIw, hw, rip_comm (w _) (I • ζ), Fin.succ_inj] <;>
      exact fun h => Fin.succ_ne_zero _ h.symm
  perp := by
    intro a
    induction a using Fin.cases
    · simp [rip_I_self]
    · simp [rip, inner_w_zeta (hwζ _)]
  complete := by
    intro v hv
    set r := rip v (I • ζ)
    have hv' : inner ℂ ζ (v - (r : ℂ) • (I • ζ)) = 0 := by
      apply Complex.ext
      · have : rip ζ (v - (r : ℂ) • (I • ζ)) = 0 := by
          rw [rip_sub_right, rip_real_smul_right, rip_comm ζ v, hv, rip_comm, rip_I_self]; ring
        exact this
      · have h1 : rip (I • ζ) (v - (r : ℂ) • (I • ζ)) = 0 := by
          rw [rip_sub_right, rip_real_smul_right, rip_I_I, rip_self, hζ, rip_comm]; simp [r]
        have key : ∀ y, rip (I • ζ) y = (inner ℂ ζ y).im := fun y => by
          simp [rip, inner_smul_left]
        have h2 := key (v - (r : ℂ) • (I • ζ))
        rw [← h2, h1]; simp
    have e := hspan _ hv'
    have hc : ∀ k, rip (v - (r : ℂ) • (I • ζ)) (w k) = rip v (w k) := by
      intro k
      rw [rip_sub_left, rip_real_smul_left]
      have : rip (I • ζ) (w k) = 0 := by simp [rip, inner_smul_left, hwζ]
      rw [this]; ring
    simp only [hc] at e
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← e, ← Complex.coe_smul]
    abel

/-- CKL-JS Corollary 3.2 with `m = 2n − 2` forced: if `(w_k)` is an orthonormal basis of `ζ^{⊥_ℂ}`, then
`m + 2 = 2n` and the densities are `ι^*σ₁ = cos^{2n−1}u` and `ι^*σ_H = cos^{2n}u`
(`n = dim_ℂ V`). -/
theorem area_density_model_basis [FiniteDimensional ℂ V] {u : ℝ} (hu : |u| < Real.pi / 2) {ζ : V}
    (hζ : ‖ζ‖ = 1) {m : ℕ} {w : Fin m → V} (hw : ∀ k l, rip (w k) (w l) = if k = l then 1 else 0)
    (hwζ : ∀ k, inner ℂ ζ (w k) = 0) (hspan : ∀ v, inner ℂ ζ v = 0 → v = ∑ k, rip v (w k) • w k) :
    m + 2 = 2 * Module.finrank ℂ V ∧
    Real.sqrt (gramChart u ζ w).det = Real.cos u ^ (2 * Module.finrank ℂ V - 1) ∧
    Real.cos u * Real.sqrt (gramChart u ζ w).det = Real.cos u ^ (2 * Module.finrank ℂ V) := by
  have hm := (sphereFrame hζ w hw hwζ hspan).card_eq hζ
  obtain ⟨_, h2, h3⟩ := area_density_model hu hζ hw hwζ
  refine ⟨hm, ?_, ?_⟩
  · rw [h2, show 2 * Module.finrank ℂ V - 1 = m + 1 by omega]
  · rw [h3, show 2 * Module.finrank ℂ V = m + 2 by omega]

end PansuC2
