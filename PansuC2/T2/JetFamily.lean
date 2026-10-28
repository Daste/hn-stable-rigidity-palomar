/-
T2, step R5 (part 2): **jets of a nonlinear family of maps.**

For a smooth family `F : ℝ × X → X` (`F(τ, ·) = Φ_τ`) and chart data `(p, v)` (a point and `m`
tangent vectors), the *jet* `jet F (τ, p, v) = (Φ_τ p, (DΦ_τ(p) v_j)_j)` is the data on which the
cofactor and volume densities of `Φ_τ ∘ φ` depend (`G = 𝒢(jet)`). Its `τ`-derivative is the jet of
`∂_τ F` (symmetry of second derivatives), so for a smooth density `𝒢`:
* `∂_τ 𝒢(jet F) = D𝒢(jet F)[jet ∂_τF]`;
* `∂_τ² 𝒢(jet F) = D²𝒢(jet F)[jet ∂_τF, jet ∂_τF] + D𝒢(jet F)[jet ∂_τ²F]`;
and at `τ = 0`, when `Φ₀ = Id`, these are the first derivative along the affine family
`Id + sW` (`W = ∂_τΦ|₀`) and the second derivative along `Id + sW` plus the first derivative along
`Id + sA` (`A = ∂_τ²Φ|₀`). This is the pointwise content of "`P''(0) = Hess_P(W,W) + δP[A]`".
-/
module

public import Mathlib

@[expose] public section

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

namespace PansuC2

namespace Jet

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {m : ℕ}

/-- The `τ`-partial derivative `∂_τ F(τ, p) = DF(τ, p)(1, 0)`. -/
def dτ (F : ℝ × X → X) (q : ℝ × X) : X := fderiv ℝ F q (1, 0)

/-- The jet `(F(τ, p), (D_pF(τ, p) v_j)_j)` at `q = (τ, p, v)`. -/
def jet (F : ℝ × X → X) (q : ℝ × (X × (Fin m → X))) : X × (Fin m → X) :=
  (F (q.1, q.2.1), fun j => fderiv ℝ F (q.1, q.2.1) (0, q.2.2 j))

/-- The jet of the affine family `p ↦ p + sW p` at `q = (s, p, v)`. -/
def jetA (W : X → X) (q : ℝ × (X × (Fin m → X))) : X × (Fin m → X) :=
  (q.2.1 + q.1 • W q.2.1, fun j => q.2.2 j + q.1 • fderiv ℝ W q.2.1 (q.2.2 j))

/-- Its `s`-derivative `(W p, (DW(p) v_j)_j)`. -/
def dir (W : X → X) (p : X) (v : Fin m → X) : X × (Fin m → X) :=
  (W p, fun j => fderiv ℝ W p (v j))

variable {F : ℝ × X → X}

lemma inf_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  exact le_of_eq (by rfl)

lemma contDiff_fderiv (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (fderiv ℝ F) :=
  hF.fderiv_right inf_add_one_le

lemma contDiff_dτ (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (dτ F) :=
  (contDiff_fderiv hF).clm_apply contDiff_const

lemma contDiff_jet (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (jet (m := m) F) := by
  refine (hF.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk ?_
  refine contDiff_pi.2 fun j => ?_
  exact ((contDiff_fderiv hF).comp (contDiff_fst.prodMk contDiff_snd.fst)).clm_apply
    (contDiff_const.prodMk ((contDiff_apply ℝ X j).comp contDiff_snd.snd))

/-- The partial derivative in `p` is the full derivative on `(0, u)`. -/
lemma fderiv_partial {G : ℝ × X → Y} {τ : ℝ} {p : X} (hG : DifferentiableAt ℝ G (τ, p))
    (u : X) : fderiv ℝ (fun p => G (τ, p)) p u = fderiv ℝ G (τ, p) (0, u) := by
  have h : HasFDerivAt (fun p : X => ((τ, p) : ℝ × X))
      (ContinuousLinearMap.inr ℝ ℝ X) p := (hasFDerivAt_const τ p).prodMk (hasFDerivAt_id p)
  have e : (fun p => G (τ, p)) = G ∘ (fun p : X => ((τ, p) : ℝ × X)) := rfl
  rw [e, (hG.hasFDerivAt.comp p h).fderiv]
  rfl

/-- `∂_τ` commutes with `D_p` (symmetry of second derivatives). -/
lemma hasDerivAt_fderiv_apply (hF : ContDiff ℝ ∞ F) (τ : ℝ) (p u : X) :
    HasDerivAt (fun τ => fderiv ℝ F (τ, p) (0, u)) (fderiv ℝ (dτ F) (τ, p) (0, u)) τ := by
  have hc : HasDerivAt (fun τ : ℝ => ((τ, p) : ℝ × X)) (1, 0) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ p)
  have hD : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (τ, p)) (τ, p) :=
    ((contDiff_fderiv hF).differentiable (by simp) _).hasFDerivAt
  have hc2 : HasDerivAt (fun τ => fderiv ℝ F (τ, p)) (fderiv ℝ (fderiv ℝ F) (τ, p) (1, 0)) τ :=
    hD.comp_hasDerivAt τ hc
  have h1 : HasDerivAt (fun τ => fderiv ℝ F (τ, p) (0, u))
      (fderiv ℝ (fderiv ℝ F) (τ, p) (1, 0) (0, u) + fderiv ℝ F (τ, p) 0) τ :=
    hc2.clm_apply (hasDerivAt_const τ ((0 : ℝ), u))
  have h2 : HasFDerivAt (dτ F) ((fderiv ℝ F (τ, p)).comp (0 : ℝ × X →L[ℝ] ℝ × X) +
      (fderiv ℝ (fderiv ℝ F) (τ, p)).flip (1, 0)) (τ, p) :=
    hD.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : X)) (τ, p))
  have hsym := (hF.contDiffAt (x := (τ, p))).isSymmSndFDerivAt (by simp [minSmoothness])
  have e : fderiv ℝ (dτ F) (τ, p) (0, u) =
      (fderiv ℝ (fderiv ℝ F) (τ, p) (1, 0)) (0, u) + (fderiv ℝ F (τ, p)) 0 := by
    rw [h2.fderiv, add_apply, ContinuousLinearMap.comp_apply,
      zero_apply, ContinuousLinearMap.flip_apply, hsym, add_comm]
  rw [e]
  exact h1

/-- **The `τ`-derivative of the jet is the jet of `∂_τ F`.** -/
lemma hasDerivAt_jet (hF : ContDiff ℝ ∞ F) (τ : ℝ) (p : X) (v : Fin m → X) :
    HasDerivAt (fun τ => jet F (τ, p, v)) (jet (dτ F) (τ, p, v)) τ := by
  have hc : HasDerivAt (fun τ : ℝ => ((τ, p) : ℝ × X)) (1, 0) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ p)
  refine HasDerivAt.prodMk ?_ ?_
  · exact ((hF.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt τ hc
  · exact hasDerivAt_pi.2 fun j => hasDerivAt_fderiv_apply hF τ p (v j)

lemma hasDerivAt_jetA (W : X → X) (s : ℝ) (p : X) (v : Fin m → X) :
    HasDerivAt (fun s => jetA W (s, p, v)) (dir W p v) s := by
  refine HasDerivAt.prodMk ?_ ?_
  · simpa using ((hasDerivAt_id s).smul_const (W p)).const_add p
  · refine hasDerivAt_pi.2 fun j => ?_
    simpa using ((hasDerivAt_id s).smul_const (fderiv ℝ W p (v j))).const_add (v j)

@[simp] lemma jetA_zero (W : X → X) (p : X) (v : Fin m → X) : jetA W (0, p, v) = (p, v) := by
  simp [jetA]

/-- At `τ = 0`, for `F(0, ·) = Id`, the jet is the chart data. -/
lemma jet_zero (hF : ContDiff ℝ ∞ F) (hF0 : ∀ p, F (0, p) = p) (p : X) (v : Fin m → X) :
    jet F (0, p, v) = (p, v) := by
  have hid : (fun p => F (0, p)) = id := funext hF0
  refine Prod.ext (hF0 p) (funext fun j => ?_)
  show fderiv ℝ F (0, p) (0, v j) = v j
  rw [← fderiv_partial ((hF.differentiable (by simp)) _), hid, fderiv_id]
  rfl

/-- At `τ = 0`, the jet of `∂_τ F` is the direction of the affine family of `W = ∂_τF(0,·)`. -/
lemma jet_dτ_zero (hF : ContDiff ℝ ∞ F) (p : X) (v : Fin m → X) :
    jet (dτ F) (0, p, v) = dir (fun p => dτ F (0, p)) p v := by
  refine Prod.ext rfl (funext fun j => ?_)
  show fderiv ℝ (dτ F) (0, p) (0, v j) = fderiv ℝ (fun p => dτ F (0, p)) p (v j)
  rw [fderiv_partial (((contDiff_dτ hF).differentiable (by simp)) _)]

/-! ### Densities of jets -/

section Density

/-- `𝒢(jet F)`. -/
def G0 (𝒢 : X × (Fin m → X) → Y) (F : ℝ × X → X) (q : ℝ × (X × (Fin m → X))) : Y := 𝒢 (jet F q)

/-- `∂_τ 𝒢(jet F) = D𝒢(jet F)[jet ∂_τF]`. -/
def G1 (𝒢 : X × (Fin m → X) → Y) (F : ℝ × X → X) (q : ℝ × (X × (Fin m → X))) : Y := fderiv ℝ 𝒢 (jet F q) (jet (dτ F) q)

/-- `∂_τ² 𝒢(jet F) = D²𝒢(jet F)[jet ∂_τF, jet ∂_τF] + D𝒢(jet F)[jet ∂_τ²F]`. -/
def G2 (𝒢 : X × (Fin m → X) → Y) (F : ℝ × X → X) (q : ℝ × (X × (Fin m → X))) : Y :=
  fderiv ℝ (fderiv ℝ 𝒢) (jet F q) (jet (dτ F) q) (jet (dτ F) q) +
    fderiv ℝ 𝒢 (jet F q) (jet (dτ (dτ F)) q)

variable {𝒢 : X × (Fin m → X) → Y}

lemma contDiff_G0 (h𝒢 : ContDiff ℝ ∞ 𝒢) (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (G0 𝒢 F) :=
  h𝒢.comp (contDiff_jet hF)

lemma contDiff_G1 (h𝒢 : ContDiff ℝ ∞ 𝒢) (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (G1 𝒢 F) :=
  ((h𝒢.fderiv_right inf_add_one_le).comp (contDiff_jet hF)).clm_apply
    (contDiff_jet (contDiff_dτ hF))

lemma contDiff_G2 (h𝒢 : ContDiff ℝ ∞ 𝒢) (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (G2 𝒢 F) := by
  have h1 := h𝒢.fderiv_right inf_add_one_le
  have h2 := h1.fderiv_right inf_add_one_le
  exact (((h2.comp (contDiff_jet hF)).clm_apply (contDiff_jet (contDiff_dτ hF))).clm_apply
    (contDiff_jet (contDiff_dτ hF))).add
    ((h1.comp (contDiff_jet hF)).clm_apply (contDiff_jet (contDiff_dτ (contDiff_dτ hF))))

lemma hasDerivAt_G0 (h𝒢 : ContDiff ℝ ∞ 𝒢) (hF : ContDiff ℝ ∞ F) (τ : ℝ) (p : X)
    (v : Fin m → X) :
    HasDerivAt (fun τ => G0 𝒢 F (τ, p, v)) (G1 𝒢 F (τ, p, v)) τ :=
  ((h𝒢.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_jet hF τ p v)

lemma hasDerivAt_G1 (h𝒢 : ContDiff ℝ ∞ 𝒢) (hF : ContDiff ℝ ∞ F) (τ : ℝ) (p : X)
    (v : Fin m → X) :
    HasDerivAt (fun τ => G1 𝒢 F (τ, p, v)) (G2 𝒢 F (τ, p, v)) τ := by
  have h1 := h𝒢.fderiv_right inf_add_one_le
  have hD := ((h1.differentiable (by simp)) (jet F (τ, p, v))).hasFDerivAt.comp_hasDerivAt τ
    (hasDerivAt_jet hF τ p v)
  exact hD.clm_apply (hasDerivAt_jet (contDiff_dτ hF) τ p v)

/-- Along the affine family: first derivative. -/
lemma hasDerivAt_jetA_density (h𝒢 : ContDiff ℝ ∞ 𝒢) (W : X → X) (s : ℝ) (p : X)
    (v : Fin m → X) :
    HasDerivAt (fun s => 𝒢 (jetA W (s, p, v))) (fderiv ℝ 𝒢 (jetA W (s, p, v)) (dir W p v)) s :=
  ((h𝒢.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_jetA W s p v)

/-- Along the affine family: second derivative. -/
lemma hasDerivAt_jetA_density' (h𝒢 : ContDiff ℝ ∞ 𝒢) (W : X → X) (s : ℝ) (p : X)
    (v : Fin m → X) :
    HasDerivAt (fun s => fderiv ℝ 𝒢 (jetA W (s, p, v)) (dir W p v))
      (fderiv ℝ (fderiv ℝ 𝒢) (jetA W (s, p, v)) (dir W p v) (dir W p v)) s := by
  have h1 := h𝒢.fderiv_right inf_add_one_le
  have hD := ((h1.differentiable (by simp)) (jetA W (s, p, v))).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_jetA W s p v)
  have := hD.clm_apply (hasDerivAt_const s (dir W p v))
  simpa using this

/-- **At `τ = 0`**: `𝒢(jet F) = 𝒢(p, v)`, `∂_τ = D𝒢[dir W]`,
`∂_τ² = D²𝒢[dir W, dir W] + D𝒢[dir A]`, with `W = ∂_τF(0,·)`, `A = ∂_τ²F(0,·)`. -/
lemma G_zero (hF : ContDiff ℝ ∞ F) (hF0 : ∀ p, F (0, p) = p) (p : X) (v : Fin m → X) :
    G0 𝒢 F (0, p, v) = 𝒢 (p, v) ∧
    G1 𝒢 F (0, p, v) = fderiv ℝ 𝒢 (p, v) (dir (fun p => dτ F (0, p)) p v) ∧
    G2 𝒢 F (0, p, v) = fderiv ℝ (fderiv ℝ 𝒢) (p, v) (dir (fun p => dτ F (0, p)) p v)
        (dir (fun p => dτ F (0, p)) p v) +
      fderiv ℝ 𝒢 (p, v) (dir (fun p => dτ (dτ F) (0, p)) p v) := by
  refine ⟨by simp [G0, jet_zero hF hF0], by simp [G1, jet_zero hF hF0, jet_dτ_zero hF], ?_⟩
  simp [G2, jet_zero hF hF0, jet_dτ_zero hF, jet_dτ_zero (contDiff_dτ hF)]

end Density

end Jet

end PansuC2
