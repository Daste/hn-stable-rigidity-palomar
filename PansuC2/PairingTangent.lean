/-
The tangential identity (CKL-JS Proposition 2.9, the `C³` route; the pointwise core of
tangential invariance of Hess_h).

For a chart-level tangent field `u = Dφ ξ` (`ξ ∈ C¹`) and a chart-level field `w ∈ C²`, with `Y = Dw ξ`
(the derivative of `w` along `u`) and the first-variation densities `δp[w] = ⟨Ĝ, Ġ_w⟩`, `δv[w] = v̇_w`:

* `hdensP_tangent`: `b(u, w) = div(δp[w] ξ) − δp[Y]`;
* `vmix_tangent`: `v_{uw} = div(δv[w] ξ) − δv[Y]`.

Proof: the family `f_{r,s} = (φ + s w)∘(id + rξ)`. By the transformation rule (`cofG_comp`,
`cofV_comp`) its densities at `y` are `det(1 + r Dξ) ×` the densities of `φ + s w` at `y + rξ(y)`; written
through the jets of `φ` and `w` along the line `r ↦ y + rξ(y)` they are polynomials in `s` whose
`r`-derivatives at `0` are the mixed densities of `(u, w)` plus the first-order densities of `Y`. Equating
`∂_r∂_s` at `0` gives the identities (pointwise, no integration). Checked numerically beforehand
(script not included).
-/
module

public import PansuC2.ChartMixed
public import PansuC2.ChartPartition
public import PansuC2.ChartTransform
public import PansuC2.FirstVariation
public import PansuC2.PairingAlgebra
public import PansuC2.SublevelChart
public import PansuC2.VolumeVariation

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff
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

/-! ### Jets along a line -/

section Jets

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℂ V] in
lemma hasDerivAt_line_value {f : E → F} {y : E} (hf : DifferentiableAt ℝ f y) (ξ : E) :
    HasDerivAt (fun r : ℝ => f (y + r • ξ)) (fderiv ℝ f y ξ) 0 := by
  have hl : HasDerivAt (fun r : ℝ => y + r • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add y
  have hf' : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • ξ) := by simpa using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (0 : ℝ) hl

omit [FiniteDimensional ℂ V] in
/-- `d/dr|₀ Df(y + rξ(y))[v + r Dξ(y) v] = D(x ↦ Df(x)[ξ(x)])(y)[v]` (symmetry of `D²f`). -/
lemma hasDerivAt_line_deriv {f : E → F} {ξ : E → E} {y : E} (hf : ContDiffAt ℝ 2 f y)
    (hξ : DifferentiableAt ℝ ξ y) (v : E) :
    HasDerivAt (fun r : ℝ => fderiv ℝ f (y + r • ξ y) (v + r • fderiv ℝ ξ y v))
      (fderiv ℝ (fun x => fderiv ℝ f x (ξ x)) y v) 0 := by
  have hDD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ f y := hf.isSymmSndFDerivAt (by simp)
  have hl : HasDerivAt (fun r : ℝ => y + r • ξ y) (ξ y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ξ y)).const_add y
  have h1 : HasDerivAt (fun r : ℝ => fderiv ℝ f (y + r • ξ y)) (fderiv ℝ (fderiv ℝ f) y (ξ y)) 0 := by
    have hDD' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) (y + (0 : ℝ) • ξ y) := by
      simpa using hDD
    exact hDD'.comp_hasDerivAt (0 : ℝ) hl
  have h2 : HasDerivAt (fun r : ℝ => v + r • fderiv ℝ ξ y v) (fderiv ℝ ξ y v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ ξ y v)).const_add v
  have h3 := h1.clm_apply h2
  have hR : HasFDerivAt (fun x => fderiv ℝ f x (ξ x))
      ((fderiv ℝ (fderiv ℝ f) y).flip (ξ y) + (fderiv ℝ f y).comp (fderiv ℝ ξ y)) y := by
    have := hDD.clm_apply hξ.hasFDerivAt
    convert this using 1
    ext v'
    simp [ContinuousLinearMap.flip_apply, add_comm]
  rw [hR.fderiv]
  refine h3.congr_deriv ?_
  simp only [zero_smul, add_zero, add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply]
  rw [hsymm (ξ y) v]

end Jets

/-! ### The reparametrized family -/

section Reparam

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  {ch : C2Chart E S}

/-- `F(y + rξ(y))`. -/
def lineVal (F : E → V × ℝ) (ξ : E → E) (y : E) (r : ℝ) : V × ℝ := F (y + r • ξ y)

/-- The columns `DF(y + rξ(y))[b_j + r Dξ(y) b_j]`. -/
def lineCols (F : E → V × ℝ) (ξ : E → E) (y : E) (r : ℝ) : Fin 𝔪 → V × ℝ :=
  fun j => fderiv ℝ F (y + r • ξ y) (b j + r • fderiv ℝ ξ y (b j))

/-- The matrix of `G_a` along the reparametrized family, `s`-independent part. -/
def lineA (ξ : E → E) (y : E) (a : Fin 𝔪) (r : ℝ) : Fin (𝔪 + 1) → Fin (𝔪 + 1) → ℝ :=
  cm (vecCons (hor (lineVal ch.φ ξ y r) (eV a)) (lineCols b ch.φ ξ y r))

/-- The `s`-coefficient. -/
def lineB (w : E → V × ℝ) (ξ : E → E) (y : E) (a : Fin 𝔪) (r : ℝ) :
    Fin (𝔪 + 1) → Fin (𝔪 + 1) → ℝ :=
  cm (vecCons (horD (lineVal w ξ y r) (eV a)) (lineCols b w ξ y r))

omit [FiniteDimensional ℝ E] in
lemma fderiv_line_map {ξ : E → E} {y : E} (hξ : DifferentiableAt ℝ ξ y) (r : ℝ) :
    fderiv ℝ (fun z => z + r • ξ z) y = ContinuousLinearMap.id ℝ E + r • fderiv ℝ ξ y :=
  ((hasFDerivAt_id y).add (hξ.hasFDerivAt.const_smul r)).fderiv

/-- **The reparametrized cofactor vector, two ways**: for `x = y + rξ(y)` in the chart,
`Σ_a −det(A_a(r) + s B_a(r)) e_a = det(1 + r Dξ) · G_{φ + s w}(x)`. -/
lemma reparam_gdens (hinj : InjOn ch.φ ch.U) {w : E → V × ℝ} {ξ : E → E} {y : E}
    (hξ : DifferentiableAt ℝ ξ y) {r : ℝ} (hx : y + r • ξ y ∈ ch.U)
    (hw : DifferentiableAt ℝ w (y + r • ξ y)) (s : ℝ) :
    ∑ a, (-detP (lineA b (ch := ch) ξ y a r + s • lineB b w ξ y a r)) • eV a =
      LinearMap.det ((ContinuousLinearMap.id ℝ E + r • fderiv ℝ ξ y : E →L[ℝ] E) : E →ₗ[ℝ] E) •
        gdens ch (Wof ch w) b s (y + r • ξ y) := by
  set χ : E → E := fun z => z + r • ξ z
  set f : E → V × ℝ := fun z => ch.φ z + s • Wof ch w (ch.φ z)
  have hφx : DifferentiableAt ℝ ch.φ (y + r • ξ y) :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
  have hWx : DifferentiableAt ℝ (Wof ch w ∘ ch.φ) (y + r • ξ y) :=
    hw.congr_of_eventuallyEq (Wof_comp_eventually hinj w hx)
  have hfx : DifferentiableAt ℝ f (y + r • ξ y) := hφx.add (hWx.const_smul s)
  have hχ : DifferentiableAt ℝ χ y := differentiableAt_id.add (hξ.const_smul r)
  have hfd : fderiv ℝ f (y + r • ξ y) = fderiv ℝ ch.φ (y + r • ξ y) +
      s • fderiv ℝ w (y + r • ξ y) := by
    rw [← fderiv_Wof_comp hinj w hx]
    exact (hφx.hasFDerivAt.add (hWx.hasFDerivAt.const_smul s)).fderiv
  have hfx' : DifferentiableAt ℝ f (χ y) := hfx
  have key := cofG_comp b hfx' hχ
  rw [fderiv_line_map hξ r] at key
  rw [← cofG_affFam' b hx hWx s, show cofG b (fun z => ch.φ z + s • Wof ch w (ch.φ z)) (y + r • ξ y) =
    cofG b f (χ y) from rfl, ← key]
  simp only [cofG, detP]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 3
  ext i c
  have hcol : ∀ j, fderiv ℝ (f ∘ χ) y (b j) =
      fderiv ℝ ch.φ (y + r • ξ y) (b j + r • fderiv ℝ ξ y (b j)) +
        s • fderiv ℝ w (y + r • ξ y) (b j + r • fderiv ℝ ξ y (b j)) := by
    intro j
    rw [fderiv_comp y hfx hχ, ContinuousLinearMap.comp_apply, fderiv_line_map hξ r, hfd]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply]
  have hval : (f ∘ χ) y = ch.φ (y + r • ξ y) + s • w (y + r • ξ y) := by
    simp only [Function.comp_apply, f, χ, Wof_apply hinj w hx]
  simp only [Matrix.of_apply, lineA, lineB, cm, lineVal, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hval, hcol]
  unfold lineCols
  cases i using Fin.cases <;> cases c using Fin.cases <;>
    simp [coordMat, hor, horD, smul_add, rip_add_left, rip_add_right, rip_rsmul_right,
      rip_rsmul_left, smul_comm (I : ℂ) s] <;> ring

lemma reparam_vdens (hinj : InjOn ch.φ ch.U) {w : E → V × ℝ} {ξ : E → E} {y : E}
    (hξ : DifferentiableAt ℝ ξ y) {r : ℝ} (hx : y + r • ξ y ∈ ch.U)
    (hw : DifferentiableAt ℝ w (y + r • ξ y)) (s : ℝ) :
    (lineVal ch.φ ξ y r + s • lineVal w ξ y r).2 *
        detP (zmat (lineCols b ch.φ ξ y r) + s • zmat (lineCols b w ξ y r)) =
      LinearMap.det ((ContinuousLinearMap.id ℝ E + r • fderiv ℝ ξ y : E →L[ℝ] E) : E →ₗ[ℝ] E) *
        vdens ch (Wof ch w) b s (y + r • ξ y) := by
  set χ : E → E := fun z => z + r • ξ z
  set f : E → V × ℝ := fun z => ch.φ z + s • Wof ch w (ch.φ z)
  have hφx : DifferentiableAt ℝ ch.φ (y + r • ξ y) :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
  have hWx : DifferentiableAt ℝ (Wof ch w ∘ ch.φ) (y + r • ξ y) :=
    hw.congr_of_eventuallyEq (Wof_comp_eventually hinj w hx)
  have hfx : DifferentiableAt ℝ f (y + r • ξ y) := hφx.add (hWx.const_smul s)
  have hχ : DifferentiableAt ℝ χ y := differentiableAt_id.add (hξ.const_smul r)
  have hfd : fderiv ℝ f (y + r • ξ y) = fderiv ℝ ch.φ (y + r • ξ y) +
      s • fderiv ℝ w (y + r • ξ y) := by
    rw [← fderiv_Wof_comp hinj w hx]
    exact (hφx.hasFDerivAt.add (hWx.hasFDerivAt.const_smul s)).fderiv
  have hfx' : DifferentiableAt ℝ f (χ y) := hfx
  have key := cofV_comp b hfx' hχ
  rw [fderiv_line_map hξ r] at key
  rw [← cofV_affFam' b hx hWx s, show cofV b (fun z => ch.φ z + s • Wof ch w (ch.φ z)) (y + r • ξ y) =
    cofV b f (χ y) from rfl, ← key]
  have hcol : ∀ j, fderiv ℝ (f ∘ χ) y (b j) =
      fderiv ℝ ch.φ (y + r • ξ y) (b j + r • fderiv ℝ ξ y (b j)) +
        s • fderiv ℝ w (y + r • ξ y) (b j + r • fderiv ℝ ξ y (b j)) := by
    intro j
    rw [fderiv_comp y hfx hχ, ContinuousLinearMap.comp_apply, fderiv_line_map hξ r, hfd]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply]
  have hval : (f ∘ χ) y = ch.φ (y + r • ξ y) + s • w (y + r • ξ y) := by
    simp only [Function.comp_apply, f, χ, Wof_apply hinj w hx]
  simp only [cofV, detP, hval, hcol, lineVal]
  congr 2
  ext k j
  simp [zmat, lineCols, rip_add_right, rip_rsmul_right]
  ring

end Reparam

/-! ### Derivatives in `r` -/

section RDeriv

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  {ch : C2Chart E S}

lemma hasDerivAt_cm {u : ℝ → Fin (𝔪 + 1) → V × ℝ} {u' : Fin (𝔪 + 1) → V × ℝ} {r : ℝ}
    (hu : ∀ c, HasDerivAt (fun r => u r c) (u' c) r) :
    HasDerivAt (fun r => cm (u r)) (cm u') r := by
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro c
  have h := (coordVec (V := V) : (V × ℝ) →ₗ[ℝ] (Fin (𝔪 + 1) → ℝ)).toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt r (hu c)
  rw [hasDerivAt_pi] at h
  simpa [cm, coordMat_apply'] using h i

omit [FiniteDimensional ℝ E] in
lemma hasDerivAt_path_fst {p : ℝ → V × ℝ} {p' : V × ℝ} {r : ℝ} (hp : HasDerivAt p p' r) :
    HasDerivAt (fun r => (p r).1) p'.1 r := by
  have h := (hasFDerivAt_fst (p := p r) (𝕜 := ℝ)).comp_hasDerivAt r hp
  exact h

omit [FiniteDimensional ℝ E] in
lemma hasDerivAt_path_snd {p : ℝ → V × ℝ} {p' : V × ℝ} {r : ℝ} (hp : HasDerivAt p p' r) :
    HasDerivAt (fun r => (p r).2) p'.2 r := by
  have h := (hasFDerivAt_snd (p := p r) (𝕜 := ℝ)).comp_hasDerivAt r hp
  exact h

omit [FiniteDimensional ℝ E] in
lemma hasDerivAt_path_rip {f g : ℝ → V} {f' g' : V} {r : ℝ} (hf : HasDerivAt f f' r)
    (hg : HasDerivAt g g' r) :
    HasDerivAt (fun r => rip (f r) (g r)) (rip (f r) g' + rip f' (g r)) r := by
  have h := hf.inner ℝ hg
  simp only [← rip_eq_real_inner] at h
  exact h

lemma hasDerivAt_zmat {u : ℝ → Fin 𝔪 → V × ℝ} {u' : Fin 𝔪 → V × ℝ} {r : ℝ}
    (hu : ∀ j, HasDerivAt (fun r => u r j) (u' j) r) :
    HasDerivAt (fun r => zmat (u r)) (zmat u') r := by
  rw [hasDerivAt_pi]
  intro k
  rw [hasDerivAt_pi]
  intro j
  have h := hasDerivAt_path_rip (hasDerivAt_const r (eV k : V)) (hasDerivAt_path_fst (hu j))
  simpa [zmat] using h

omit [FiniteDimensional ℝ E] in
lemma hasDerivAt_hor_path {p : ℝ → V × ℝ} {p' : V × ℝ} {r : ℝ} (hp : HasDerivAt p p' r)
    (X : V) : HasDerivAt (fun r => hor (p r) X) (horD p' X) r := by
  have h1 : HasDerivAt (fun r => I • (p r).1) (I • p'.1) r := (hasDerivAt_path_fst hp).const_smul I
  have h2 := hasDerivAt_path_rip h1 (hasDerivAt_const r X)
  have h3 := (hasDerivAt_const r X).prodMk h2.neg
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
  · simp [hor]
  · ext <;> simp [horD]

omit [FiniteDimensional ℝ E] in
lemma hasDerivAt_horD_path {p : ℝ → V × ℝ} {p' : V × ℝ} {r : ℝ} (hp : HasDerivAt p p' r)
    (X : V) : HasDerivAt (fun r => horD (p r) X) (horD p' X) r := by
  have h1 : HasDerivAt (fun r => I • (p r).1) (I • p'.1) r := (hasDerivAt_path_fst hp).const_smul I
  have h2 := hasDerivAt_path_rip h1 (hasDerivAt_const r X)
  have h3 := (hasDerivAt_const r (0 : V)).prodMk h2.neg
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
  · simp [horD]
  · ext <;> simp [horD]

end RDeriv

section LineMatrices

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  {ch : C2Chart E S}

lemma gB_eq_cm (W : V × ℝ → V × ℝ) (a : Fin 𝔪) (y : E) :
    gB ch W b a y = cm (vecCons (horD (W (ch.φ y)) (eV a))
      (fun j => fderiv ℝ (W ∘ ch.φ) y (b j))) := rfl

lemma gA_eq_cm (a : Fin 𝔪) (y : E) :
    gA ch b a y = cm (vecCons (hor (ch.φ y) (eV a)) (colsD b ch.φ y)) := rfl

lemma vB_eq_zmat (W : V × ℝ → V × ℝ) (y : E) :
    vB ch W b y = zmat (fun j => fderiv ℝ (W ∘ ch.φ) y (b j)) := rfl

lemma vA_eq_zmat (y : E) : vA ch b y = zmat (colsD b ch.φ y) := rfl

lemma lineCols_zero (F : E → V × ℝ) (ξ : E → E) (y : E) :
    lineCols b F ξ y 0 = fun j => fderiv ℝ F y (b j) := by
  funext j; simp [lineCols]

lemma lineVal_zero (F : E → V × ℝ) (ξ : E → E) (y : E) : lineVal F ξ y 0 = F y := by
  simp [lineVal]

lemma lineA_zero (ξ : E → E) (y : E) (a : Fin 𝔪) : lineA b (ch := ch) ξ y a 0 = gA ch b a y := by
  rw [lineA, lineVal_zero, lineCols_zero, gA_eq_cm]; rfl

lemma lineB_zero (hinj : InjOn ch.φ ch.U) {y : E} (hy : y ∈ ch.U) (w : E → V × ℝ) (ξ : E → E)
    (a : Fin 𝔪) : lineB b w ξ y a 0 = gB ch (Wof ch w) b a y := by
  rw [lineB, lineVal_zero, lineCols_zero, gB_eq_cm, Wof_apply hinj w hy, fderiv_Wof_comp hinj w hy]

/-- The columns along the line: value and derivatives. -/
lemma hasDerivAt_lineCols {F : E → V × ℝ} {ξ : E → E} {y : E} (hF : ContDiffAt ℝ 2 F y)
    (hξ : DifferentiableAt ℝ ξ y) (j : Fin 𝔪) :
    HasDerivAt (fun r => lineCols b F ξ y r j) (fderiv ℝ (fun x => fderiv ℝ F x (ξ x)) y (b j)) 0 :=
  hasDerivAt_line_deriv hF hξ (b j)

lemma hasDerivAt_lineVal {F : E → V × ℝ} {ξ : E → E} {y : E} (hF : DifferentiableAt ℝ F y) :
    HasDerivAt (fun r => lineVal F ξ y r) (fderiv ℝ F y (ξ y)) 0 :=
  hasDerivAt_line_value hF (ξ y)

/-- `d/dr|₀ A_a(r) = [D_a-coefficient of u, ∂u]`, `u = Dφ ξ`. -/
lemma hasDerivAt_lineA (hinj : InjOn ch.φ ch.U) {ξ : E → E} {y : E} (hy : y ∈ ch.U)
    (hξ : DifferentiableAt ℝ ξ y) (a : Fin 𝔪) :
    HasDerivAt (fun r => lineA b (ch := ch) ξ y a r)
      (gB ch (Wof ch fun x => fderiv ℝ ch.φ x (ξ x)) b a y) 0 := by
  have hφ : ContDiffAt ℝ 2 ch.φ y := ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  rw [gB_eq_cm, Wof_apply hinj _ hy, fderiv_Wof_comp hinj _ hy]
  refine hasDerivAt_cm fun c => ?_
  cases c using Fin.cases with
  | zero =>
    simpa [lineA] using hasDerivAt_hor_path (hasDerivAt_lineVal (ξ := ξ)
      (hφ.differentiableAt (by norm_num))) (eV a)
  | succ j =>
    simpa [lineA] using hasDerivAt_lineCols b hφ hξ j

lemma hasDerivAt_lineB (hinj : InjOn ch.φ ch.U) {w : E → V × ℝ} {ξ : E → E} {y : E}
    (hy : y ∈ ch.U) (hw : ContDiffAt ℝ 2 w y) (hξ : DifferentiableAt ℝ ξ y) (a : Fin 𝔪) :
    HasDerivAt (fun r => lineB b w ξ y a r)
      (gB ch (Wof ch fun x => fderiv ℝ w x (ξ x)) b a y) 0 := by
  rw [gB_eq_cm, Wof_apply hinj _ hy, fderiv_Wof_comp hinj _ hy]
  refine hasDerivAt_cm fun c => ?_
  cases c using Fin.cases with
  | zero =>
    simpa [lineB] using hasDerivAt_horD_path (hasDerivAt_lineVal (ξ := ξ)
      (hw.differentiableAt (by norm_num))) (eV a)
  | succ j =>
    simpa [lineB] using hasDerivAt_lineCols b hw hξ j

end LineMatrices

/-! ### Auxiliary regularity and the determinant along `1 + rA` -/

section Aux

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  {ch : C2Chart E S}

/-- `d/dr|₀ det(1 + rA) = tr A`. -/
lemma hasDerivAt_det_id_add (A : E →L[ℝ] E) :
    HasDerivAt (fun r : ℝ => LinearMap.det ((ContinuousLinearMap.id ℝ E + r • A : E →L[ℝ] E) :
      E →ₗ[ℝ] E)) (LinearMap.trace ℝ E (A : E →ₗ[ℝ] E)) 0 := by
  let b := Module.finBasis ℝ E
  set M := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  set q := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C)).divX.divX
  have hfun : (fun r : ℝ => LinearMap.det ((ContinuousLinearMap.id ℝ E + r • A : E →L[ℝ] E) :
      E →ₗ[ℝ] E)) = fun r => 1 + Matrix.trace M * r + q.eval r * r ^ 2 := by
    funext r
    rw [← LinearMap.det_toMatrix b]
    have : LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ E + r • A : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        1 + r • M := by
      rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add, map_smul,
        ContinuousLinearMap.coe_id, LinearMap.toMatrix_id]
    rw [this, Matrix.det_one_add_smul]
  rw [hfun, LinearMap.trace_eq_matrix_trace ℝ b]
  have h1 : HasDerivAt (fun r : ℝ => Matrix.trace M * r) (Matrix.trace M) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Matrix.trace M)
  have h2 : HasDerivAt (fun r : ℝ => q.eval r * r ^ 2) 0 0 := by
    have := (q.hasDerivAt 0).mul ((hasDerivAt_pow 2 (0 : ℝ)))
    exact this.congr_deriv (by simp)
  exact ((h1.const_add 1).add h2).congr_deriv (by ring)

lemma divB_eq_trace (ξ : E → E) (y : E) :
    divB b ξ y = LinearMap.trace ℝ E (fderiv ℝ ξ y : E →ₗ[ℝ] E) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, divB]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

lemma contDiffAt_gB_Wof (hinj : InjOn ch.φ ch.U) {w : E → V × ℝ} {y : E} (hy : y ∈ ch.U)
    (hw : ContDiffAt ℝ 2 w y) (a : Fin 𝔪) : ContDiffAt ℝ 1 (gB ch (Wof ch w) b a) y := by
  have hev : gB ch (Wof ch w) b a =ᶠ[𝓝 y] fun x => fun r c =>
      coordMat (vecCons (horD (w x) (eV a)) (fun j => fderiv ℝ w x (b j))) r c := by
    filter_upwards [ch.isOpen.mem_nhds hy] with x hx
    rw [gB_eq_cm, Wof_apply hinj w hx, fderiv_Wof_comp hinj w hx]; rfl
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hD : ContDiffAt ℝ 1 (fderiv ℝ w) y := hw.fderiv_right (m := 1) (by norm_num)
  refine contDiffAt_coordMat_entry fun c => ?_
  cases c using Fin.cases with
  | zero =>
    simp only [Matrix.cons_val_zero, horD]
    have : (fun x => -rip (I • (w x).1) (eV a)) = fun x => -inner ℝ (I • (w x).1) (eV a) := by
      funext x; rw [rip_eq_real_inner]
    refine contDiffAt_const.prodMk ?_
    rw [this]
    exact ((contDiffAt_const.smul (hw.of_le (by norm_num)).fst).inner ℝ contDiffAt_const).neg
  | succ j =>
    simp only [Matrix.cons_val_succ]
    exact hD.clm_apply contDiffAt_const

lemma differentiableAt_gdot_Wof (hinj : InjOn ch.φ ch.U) {w : E → V × ℝ} {y : E}
    (hy : y ∈ ch.U) (hw : ContDiffAt ℝ 2 w y) : DifferentiableAt ℝ (gdot ch b (Wof ch w)) y := by
  have : gdot ch b (Wof ch w) = fun x => ∑ a, (-(fderiv ℝ detP (gA ch b a x)
      (gB ch (Wof ch w) b a x))) • eV a := rfl
  rw [this]
  have hD : Differentiable ℝ (fderiv ℝ (detP (k := 𝔪 + 1))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  refine DifferentiableAt.fun_sum fun a _ => DifferentiableAt.smul_const ?_ _
  refine (((hD.differentiableAt.comp y ((contDiffAt_gA ch b a hy).differentiableAt
    one_ne_zero)).clm_apply ((contDiffAt_gB_Wof b hinj hy hw a).differentiableAt
      one_ne_zero))).neg

lemma differentiableAt_pdot_Wof (hinj : InjOn ch.φ ch.U) {w : E → V × ℝ} {y : E}
    (hy : y ∈ ch.U) (hw : ContDiffAt ℝ 2 w y) (hG : gdens0 ch b y ≠ 0) :
    DifferentiableAt ℝ (pdot ch b (Wof ch w)) y := by
  have hG1 := (contDiffAt_gdens0 (ch := ch) b hy).differentiableAt one_ne_zero
  have hn : DifferentiableAt ℝ (fun x => ‖gdens0 ch b x‖) y :=
    ((contDiffAt_norm ℝ hG).differentiableAt one_ne_zero).comp y hG1
  have hr : DifferentiableAt ℝ (fun x => rip (gdens0 ch b x) (gdot ch b (Wof ch w) x)) y := by
    simp only [rip_eq_real_inner]
    exact hG1.inner ℝ (differentiableAt_gdot_Wof b hinj hy hw)
  have : pdot ch b (Wof ch w) = fun x =>
      rip (gdens0 ch b x) (gdot ch b (Wof ch w) x) * (‖gdens0 ch b x‖)⁻¹ := by
    funext x; rw [pdot, div_eq_mul_inv]
  rw [this]
  exact hr.mul (hn.inv (norm_ne_zero_iff.mpr hG))

end Aux

/-! ### The tangential identity -/

section Tangent

variable [FiniteDimensional ℝ E] (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)
  {ch : C2Chart E S}

lemma hasDerivAt_sum_detP (A B : Fin 𝔪 → Fin (𝔪 + 1) → Fin (𝔪 + 1) → ℝ) (s : ℝ) :
    HasDerivAt (fun s => ∑ a, (-detP (A a + s • B a)) • (eV a : V))
      (∑ a, (-(fderiv ℝ detP (A a + s • B a) (B a))) • (eV a : V)) s := by
  refine HasDerivAt.fun_sum fun a _ => ?_
  have hlin : HasDerivAt (fun s : ℝ => A a + s • B a) (B a) s := by
    simpa using ((hasDerivAt_id s).smul_const (B a)).const_add (A a)
  have h2 : HasDerivAt (fun s => detP (A a + s • B a)) (fderiv ℝ detP (A a + s • B a) (B a)) s :=
    ((contDiff_detP (n := 1)).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s hlin
  exact h2.neg.smul_const (eV a)

lemma eventually_line {y : E} (hy : y ∈ ch.U) {w : E → V × ℝ} {ξ : E → E} (hw : ContDiffAt ℝ 2 w y) :
    ∀ᶠ r in 𝓝 (0 : ℝ), y + r • ξ y ∈ ch.U ∧ DifferentiableAt ℝ w (y + r • ξ y) := by
  have hc : Tendsto (fun r : ℝ => y + r • ξ y) (𝓝 0) (𝓝 y) := by
    have : Continuous (fun r : ℝ => y + r • ξ y) := continuous_const.add (continuous_id.smul continuous_const)
    simpa using this.tendsto 0
  have h2 := hw.eventually (by simp)
  filter_upwards [hc.eventually (ch.isOpen.mem_nhds hy), hc.eventually h2] with r h1 h2
  exact ⟨h1, h2.differentiableAt (by norm_num)⟩

/-- **The tangential identity (perimeter)**: for `u = Dφ ξ` and `w ∈ C²` (chart-level), at a point with
`G ≠ 0`, `b(u, w) + δp[Dw ξ] = div(δp[w] ξ)`. -/
theorem hdensP_tangent (hinj : InjOn ch.φ ch.U) {y : E} (hy : y ∈ ch.U) (hG : gdens0 ch b y ≠ 0)
    {w : E → V × ℝ} {ξ : E → E} (hw : ContDiffAt ℝ 2 w y) (hξ : ContDiffAt ℝ 1 ξ y) :
    hdensP ch b (Wof ch fun x => fderiv ℝ ch.φ x (ξ x)) (Wof ch w) y +
        pdot ch b (Wof ch fun x => fderiv ℝ w x (ξ x)) y =
      divB b (fun x => pdot ch b (Wof ch w) x • ξ x) y := by
  have hξd : DifferentiableAt ℝ ξ y := hξ.differentiableAt one_ne_zero
  set d : ℝ → ℝ := fun r => LinearMap.det ((ContinuousLinearMap.id ℝ E + r • fderiv ℝ ξ y :
    E →L[ℝ] E) : E →ₗ[ℝ] E)
  have hd := hasDerivAt_det_id_add (fderiv ℝ ξ y)
  have hd0 : d 0 = 1 := by simp [d]
  have hdpos : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < d r := by
    have := hd.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < d 0 by rw [hd0]; norm_num))
    exact this
  set G : ℝ → V := fun r => ∑ a, (-detP (lineA b (ch := ch) ξ y a r)) • (eV a : V)
  set Gd : ℝ → V := fun r => ∑ a, (-(fderiv ℝ detP (lineA b (ch := ch) ξ y a r)
    (lineB b w ξ y a r))) • (eV a : V)
  -- the two ways, at `s = 0` and in `∂_s|₀`
  have hI : ∀ᶠ r in 𝓝 (0 : ℝ), G r = d r • gdens0 ch b (y + r • ξ y) ∧
      Gd r = d r • gdot ch b (Wof ch w) (y + r • ξ y) := by
    filter_upwards [eventually_line (ξ := ξ) hy hw] with r ⟨hxr, hwr⟩
    have hfun := funext fun s => reparam_gdens b hinj hξd hxr hwr s
    constructor
    · have := congrFun hfun 0
      simpa [G, d] using this
    · have h1 := hasDerivAt_sum_detP (fun a => lineA b (ch := ch) ξ y a r)
        (fun a => lineB b w ξ y a r) 0
      have h2 := (hasDerivAt_gdens (ch := ch) (W := Wof ch w) b 0 (y + r • ξ y)).const_smul (d r)
      rw [hfun] at h1
      have := h1.unique h2
      simpa [Gd] using this
  -- derivatives in `r`
  have hA := hasDerivAt_lineA b hinj hy hξd (ξ := ξ)
  have hB := hasDerivAt_lineB b hinj hy hw hξd (w := w)
  have hdet1 : Differentiable ℝ (detP (k := 𝔪 + 1)) :=
    (contDiff_detP (n := 1)).differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ (detP (k := 𝔪 + 1))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hG0 : G 0 = gdens0 ch b y := by simp [G, gdens0, lineA_zero]
  have hGd0 : Gd 0 = gdot ch b (Wof ch w) y := by
    simp [Gd, gdot, lineA_zero, lineB_zero b hinj hy]
  have hG' : HasDerivAt G (gdot ch b (Wof ch fun x => fderiv ℝ ch.φ x (ξ x)) y) 0 := by
    refine (HasDerivAt.fun_sum fun a _ =>
      ((hdet1 _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hA a)).neg.smul_const (eV a)).congr_deriv ?_
    simp [gdot, lineA_zero]
  have hGd' : HasDerivAt Gd (gmix ch b (Wof ch fun x => fderiv ℝ ch.φ x (ξ x)) (Wof ch w) y +
      gdot ch b (Wof ch fun x => fderiv ℝ w x (ξ x)) y) 0 := by
    refine (HasDerivAt.fun_sum fun a _ =>
      (((hD _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hA a)).clm_apply (hB a)).neg.smul_const
        (eV a)).congr_deriv ?_
    simp only [gmix, gdot, lineA_zero, lineB_zero b hinj hy, Function.comp_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← add_smul, neg_add]
  have hP := hasDerivAt_rip_div_norm hG' hGd' (by rw [hG0]; exact hG)
  rw [hG0, hGd0] at hP
  -- the other side
  have hpd := differentiableAt_pdot_Wof b hinj hy hw hG
  have hR := hd.mul (hasDerivAt_line_value hpd (ξ y))
  have heq : (fun r => rip (G r) (Gd r) / ‖G r‖) =ᶠ[𝓝 0]
      fun r => d r * pdot ch b (Wof ch w) (y + r • ξ y) := by
    filter_upwards [hI, hdpos] with r ⟨h1, h2⟩ hpos
    rw [h1, h2, pdot, rip_rsmul_left, rip_rsmul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hpos]
    by_cases h0 : ‖gdens0 ch b (y + r • ξ y)‖ = 0
    · simp [h0]
    · field_simp
  have huniq := (hR.congr_of_eventuallyEq heq).unique hP
  rw [divB_smul b hpd hξd, divB_eq_trace b]
  simp only [hd0, zero_smul, add_zero, one_mul, ContinuousLinearMap.coe_id, LinearMap.det_id]
    at huniq
  rw [mul_comm (pdot ch b (Wof ch w) y), huniq]
  unfold ripDivDeriv hdensP pdot
  rw [rip_add_right]
  ring

lemma differentiableAt_vA {y : E} (hy : y ∈ ch.U) : DifferentiableAt ℝ (vA ch b) y := by
  have hD : DifferentiableAt ℝ (fderiv ℝ ch.φ) y :=
    ((ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  refine differentiableAt_pi.mpr fun k => differentiableAt_pi.mpr fun j => ?_
  simp only [vA, rip_eq_real_inner]
  exact (differentiableAt_const _).inner ℝ (hD.clm_apply (differentiableAt_const _)).fst

lemma differentiableAt_vB_Wof (hinj : InjOn ch.φ ch.U) {w : E → V × ℝ} {y : E} (hy : y ∈ ch.U)
    (hw : ContDiffAt ℝ 2 w y) : DifferentiableAt ℝ (vB ch (Wof ch w) b) y := by
  have hev : vB ch (Wof ch w) b =ᶠ[𝓝 y] fun x => zmat (fun j => fderiv ℝ w x (b j)) := by
    filter_upwards [ch.isOpen.mem_nhds hy] with x hx
    rw [vB_eq_zmat, fderiv_Wof_comp hinj w hx]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hD : DifferentiableAt ℝ (fderiv ℝ w) y :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine differentiableAt_pi.mpr fun k => differentiableAt_pi.mpr fun j => ?_
  simp only [zmat, rip_eq_real_inner]
  exact (differentiableAt_const _).inner ℝ (hD.clm_apply (differentiableAt_const _)).fst

lemma differentiableAt_vdot_Wof (hinj : InjOn ch.φ ch.U) {w : E → V × ℝ} {y : E}
    (hy : y ∈ ch.U) (hw : ContDiffAt ℝ 2 w y) : DifferentiableAt ℝ (vdot ch b (Wof ch w)) y := by
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hev : vdot ch b (Wof ch w) =ᶠ[𝓝 y] fun x => (w x).2 * detP (vA ch b x) +
      (ch.φ x).2 * fderiv ℝ detP (vA ch b x) (vB ch (Wof ch w) b x) := by
    filter_upwards [ch.isOpen.mem_nhds hy] with x hx
    rw [vdot, Wof_apply hinj w hx]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hD : Differentiable ℝ (fderiv ℝ (detP (k := 𝔪))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact ((hw.differentiableAt (by norm_num)).snd.mul
    (((contDiff_detP (n := 1)).differentiable (by norm_num)).differentiableAt.comp y
      (differentiableAt_vA b hy))).add
    (hφ.snd.mul ((hD.differentiableAt.comp y (differentiableAt_vA b hy)).clm_apply
      (differentiableAt_vB_Wof b hinj hy hw)))

/-- **The tangential identity (volume)**: `v_{uw} + δv[Dw ξ] = div(δv[w] ξ)`. -/
theorem vmix_tangent (hinj : InjOn ch.φ ch.U) {y : E} (hy : y ∈ ch.U)
    {w : E → V × ℝ} {ξ : E → E} (hw : ContDiffAt ℝ 2 w y) (hξ : ContDiffAt ℝ 1 ξ y) :
    vmix ch b (Wof ch fun x => fderiv ℝ ch.φ x (ξ x)) (Wof ch w) y +
        vdot ch b (Wof ch fun x => fderiv ℝ w x (ξ x)) y =
      divB b (fun x => vdot ch b (Wof ch w) x • ξ x) y := by
  have hξd : DifferentiableAt ℝ ξ y := hξ.differentiableAt one_ne_zero
  have hφ2 : ContDiffAt ℝ 2 ch.φ y := ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)
  set d : ℝ → ℝ := fun r => LinearMap.det ((ContinuousLinearMap.id ℝ E + r • fderiv ℝ ξ y :
    E →L[ℝ] E) : E →ₗ[ℝ] E)
  have hd := hasDerivAt_det_id_add (fderiv ℝ ξ y)
  set Vd : ℝ → ℝ := fun r => (lineVal w ξ y r).2 * detP (zmat (lineCols b ch.φ ξ y r)) +
    (lineVal ch.φ ξ y r).2 * fderiv ℝ detP (zmat (lineCols b ch.φ ξ y r)) (zmat (lineCols b w ξ y r))
  have hI : ∀ᶠ r in 𝓝 (0 : ℝ), Vd r = d r * vdot ch b (Wof ch w) (y + r • ξ y) := by
    filter_upwards [eventually_line (ξ := ξ) hy hw] with r ⟨hxr, hwr⟩
    have hfun := funext fun s => reparam_vdens b hinj hξd hxr hwr s
    have h1 : HasDerivAt (fun s : ℝ => (lineVal ch.φ ξ y r + s • lineVal w ξ y r).2 *
        detP (zmat (lineCols b ch.φ ξ y r) + s • zmat (lineCols b w ξ y r))) (Vd r) 0 := by
      have ha : HasDerivAt (fun s : ℝ => (lineVal ch.φ ξ y r + s • lineVal w ξ y r).2)
          (lineVal w ξ y r).2 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).mul_const (lineVal w ξ y r).2).const_add
          (lineVal ch.φ ξ y r).2
        simpa using this
      have hlin : HasDerivAt (fun s : ℝ => zmat (lineCols b ch.φ ξ y r) +
          s • zmat (lineCols b w ξ y r)) (zmat (lineCols b w ξ y r)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (zmat (lineCols b w ξ y r))).const_add
          (zmat (lineCols b ch.φ ξ y r))
      have hdet := ((contDiff_detP (n := 1)).differentiable (by norm_num) _).hasFDerivAt
        |>.comp_hasDerivAt (0 : ℝ) hlin
      refine (ha.mul hdet).congr_deriv ?_
      simp [Vd]
    have h2 := (hasDerivAt_vdens (ch := ch) (U := Wof ch w) b 0 (y + r • ξ y)).const_mul (d r)
    rw [hfun] at h1
    have := h1.unique h2
    rw [this, vdensDeriv_zero_eq]
  -- the `r`-derivative of `Vd`
  have hPv := hasDerivAt_lineVal (ξ := ξ) (hφ2.differentiableAt (by norm_num))
  have hWv := hasDerivAt_lineVal (ξ := ξ) (hw.differentiableAt (by norm_num))
  have hPc := hasDerivAt_zmat (fun j => hasDerivAt_lineCols b hφ2 hξd j)
  have hWc := hasDerivAt_zmat (fun j => hasDerivAt_lineCols b hw hξd j)
  have hdet1 : Differentiable ℝ (detP (k := 𝔪)) :=
    (contDiff_detP (n := 1)).differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ (detP (k := 𝔪))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hVd := ((hasDerivAt_path_snd hWv).mul ((hdet1 _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hPc)).add
    ((hasDerivAt_path_snd hPv).mul
      (((hD _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hPc).clm_apply hWc))
  have hvd := differentiableAt_vdot_Wof b hinj hy hw
  have hR := hd.mul (hasDerivAt_line_value hvd (ξ y))
  have huniq := (hR.congr_of_eventuallyEq hI).unique hVd
  rw [divB_smul b hvd hξd, divB_eq_trace b]
  simp only [zero_smul, add_zero, one_mul, ContinuousLinearMap.coe_id, LinearMap.det_id] at huniq
  rw [mul_comm (vdot ch b (Wof ch w) y), huniq]
  -- identify the jets at `r = 0`
  have e1 : zmat (lineCols b ch.φ ξ y 0) = vA ch b y := by rw [lineCols_zero, vA_eq_zmat]; rfl
  have e2 : zmat (lineCols b w ξ y 0) = vB ch (Wof ch w) b y := by
    rw [lineCols_zero, vB_eq_zmat, fderiv_Wof_comp hinj w hy]
  have e3 : zmat (fun j => fderiv ℝ (fun x => fderiv ℝ ch.φ x (ξ x)) y (b j)) =
      vB ch (Wof ch fun x => fderiv ℝ ch.φ x (ξ x)) b y := by
    rw [vB_eq_zmat, fderiv_Wof_comp hinj _ hy]
  have e4 : zmat (fun j => fderiv ℝ (fun x => fderiv ℝ w x (ξ x)) y (b j)) =
      vB ch (Wof ch fun x => fderiv ℝ w x (ξ x)) b y := by
    rw [vB_eq_zmat, fderiv_Wof_comp hinj _ hy]
  simp only [lineVal_zero, e1, e2, e3, e4, Function.comp_apply]
  simp only [vmix, vdot, Wof_apply hinj _ hy]
  ring

end Tangent

end PansuC2
