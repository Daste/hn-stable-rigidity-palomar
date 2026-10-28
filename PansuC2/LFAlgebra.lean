/-
**CKL-RIG Proposition 3.3**, pointwise form, and the density identity of CKL-RIG Theorem 4.1 Step 2.

The source proves CKL-RIG Proposition 3.3 weakly: (a) `Lα = 0` (CKL-RIG Proposition 3.3) is tested with `F₁ψ` and
`cos²u ψ`, using the chain rules `∇F₁ = F₂∇α`, `∇cos²u = −2α cos²u ∇u`. Here the same computation is
done pointwise at a noncharacteristic point (the `C³` situation): the data are the pointwise data
`LocalData` of CKL-RIG Proposition 4.3 together with a number `Δα` (the value of `Δ^H_Σ α`); the
Laplacians of `F = F(α)` and `u = arctan α` are given by the chain rule
`ΔF = F₁Δα + F₂|∇α|²`, `Δu = cos²u Δα − 2α cos⁴u |∇α|²`, with `|∇α| = |∇u|/cos²u`. Under (a),
`−Δα − q α = 0`, the three identities (b), (c), (d) hold (`LF_pointwise`), and with
CKL-RIG Proposition 4.3 (`local_identity`) and `H₀ = 2n` this gives the Step 2 density
`F LF = −𝔢 − |∇u|² − 2n + div^H_Σ(Y_ω + u∇u)` (`step2_pointwise`).

The weak versions (test functions, CKL-RIG Lemma B.1, weak Codazzi) are not formalized here.
-/
module

public import PansuC2.LocalIdentity
public import PansuC2.Dilation

@[expose] public section

open Complex

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

namespace LocalData

variable {ν : V} (L : LocalData ν) {m : ℕ} (F : HFrame ν m) (n : ℕ)

/-- `|∇^H_Σ α|² = |∇^H_Σ u|² / cos⁴u` (chain rule, `α = tan u`). -/
def gradAlphaSq : ℝ := ‖L.gu‖ ^ 2 / Real.cos L.u ^ 4

/-- `LF = −ΔF − q F` with `ΔF = F₁ Δα + F₂ |∇α|²` (chain rule), `F₁, F₂` the derivatives of
`F(α) = 1 + α arctan α`. -/
def LFp (Δα : ℝ) : ℝ :=
  -(dFp L.α * Δα + d2Fp L.α * L.gradAlphaSq) - L.q F n * Fp L.α

/-- `Δ^H_Σ u = cos²u Δα − 2α cos⁴u |∇α|²` (chain rule for `u = arctan α`). -/
def lapU (Δα : ℝ) : ℝ := Real.cos L.u ^ 2 * Δα - 2 * L.α * Real.cos L.u ^ 4 * L.gradAlphaSq

/-- `div^H_Σ(u ∇^H_Σ u) = |∇^H_Σ u|² + u Δ^H_Σ u`. -/
def divUGradU (Δα : ℝ) : ℝ := ‖L.gu‖ ^ 2 + L.u * L.lapU Δα

variable {L F n}

/-- **CKL-RIG Proposition 3.3** (pointwise): if `Lα = −Δα − qα = 0`, then
(b) `LF = −cos²u q − 2|∇^H_Σ u|²`, (c) `Δ^H_Σ u = α LF`, (d) `F LF = j^H + div^H_Σ(u ∇^H_Σ u)`. -/
theorem LF_pointwise {Δα : ℝ} (hLα : -Δα - L.q F n * L.α = 0) :
    L.LFp F n Δα = -(Real.cos L.u ^ 2 * L.q F n) - 2 * ‖L.gu‖ ^ 2 ∧
    L.lapU Δα = L.α * L.LFp F n Δα ∧
    Fp L.α * L.LFp F n Δα = L.jH F n + L.divUGradU Δα := by
  have hc : Real.cos L.u ≠ 0 := (cos_pos_of_abs_lt L.hu).ne'
  obtain ⟨-, -, h2, h3⟩ := F_derivatives L.hu
  have hF : Fp L.α = 1 + L.u * L.α := Fp_tan L.hu
  have hΔ : Δα = -(L.q F n * L.α) := by linarith
  have hb : L.LFp F n Δα = -(Real.cos L.u ^ 2 * L.q F n) - 2 * ‖L.gu‖ ^ 2 := by
    simp only [LFp, gradAlphaSq, α] at *
    rw [hΔ, h2]
    have h3' : dFp (Real.tan L.u) * Real.tan L.u = Fp (Real.tan L.u) - Real.cos L.u ^ 2 := by
      linarith
    field_simp
    linear_combination (L.q F n) * h3'
  have hcc : L.lapU Δα = L.α * L.LFp F n Δα := by
    rw [hb]
    simp only [lapU, gradAlphaSq]
    rw [hΔ]
    field_simp
  refine ⟨hb, hcc, ?_⟩
  rw [hF, jH, divUGradU, hcc, hb]
  ring

/-- **CKL-RIG Theorem 4.1, Step 2, pointwise density**: if `H₀ = 2n`, `Lα = 0` and the divergence
`div^H_Σ Y_ω` is given by the Codazzi identity and the Leibniz rule (as in `local_identity`), then
`F LF = −𝔢 − |∇^H_Σ u|² − 2n + div^H_Σ Y_ω + div^H_Σ(u∇^H_Σ u)`. -/
theorem step2_pointwise (hν : ‖ν‖ = 1) (hm : (m : ℝ) + 1 = 2 * n) {Δα : ℝ}
    (hLα : -Δα - L.q F n * L.α = 0) (hH0 : L.H0 F = 2 * n) (divY divYω : ℝ)
    (hCod : divY = -(2 * n - 2) * L.α * (L.H0 F - 2 * n))
    (hLeib : divYω = L.ω * divY + rip ((2 * Real.cos L.u ^ 2) • L.gu) (L.Y F n)) :
    Fp L.α * L.LFp F n Δα =
      -fe F L.toDefect - ‖L.gu‖ ^ 2 - 2 * n + divYω + L.divUGradU Δα := by
  rw [(LF_pointwise hLα).2.2, local_identity hν hm divY divYω hCod hLeib, hH0]
  ring

end LocalData

/-- Sanity check (consistent with `LF_model`): on the model, `Δα` is determined by `Lα = 0`, and
`LF = −2n` when `q = (2n−2)sec²u` and `|∇u| = 1`, i.e. `−cos²u q − 2|∇u|² = −2n`. -/
example (n : ℕ) {u : ℝ} (hu : |u| < Real.pi / 2) :
    -(Real.cos u ^ 2 * ((2 * n - 2) / Real.cos u ^ 2)) - 2 * (1 : ℝ) ^ 2 = -2 * n := by
  have hc : Real.cos u ≠ 0 := (cos_pos_of_abs_lt hu).ne'
  field_simp
  ring

end PansuC2
