/-
(V2) for two-parameter affine families: for `C²` fields `U`, `W` (`n ≥ 2`), the mixed second derivative
`∂_r∂_s|₀ 𝓕_h((Id + rU + sW)Ω)` exists and equals `Hess_h(U,W)` (`hessF`).

Abstract part: differentiation under the integral sign of `∫_K w |G_s|` (first derivative where the zero
set of `G_{s₀}` is null; Lipschitz form of dominated convergence) and of `∫_K w ⟨G_r, H_r⟩/|G_r|`
(at `r = 0`, given `|G_0|^{-1} ∈ L¹(K)` and the sublevel bound `|K ∩ {|G_0| < τ}| ≤ Cτⁿ`, `n ≥ 2`; the same
argument as `hasDerivAt_chart_Pc_deriv`, now with a second family `H`).
-/
module

public import PansuC2.CentreDifferential
public import PansuC2.ChartForms
public import PansuC2.ChartVariation

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace PansuC2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

/-! ### Abstract differentiation lemmas -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

lemma hasDerivAt_norm_of_ne {f : ℝ → V} {f' : V} {s : ℝ} (hf : HasDerivAt f f' s)
    (h0 : f s ≠ 0) : HasDerivAt (fun s => ‖f s‖) (rip (f s) f' / ‖f s‖) s := by
  have hsq : HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * rip (f s) f') s := by
    have := hf.norm_sq
    simpa [rip_eq_real_inner] using this
  have hpos : ‖f s‖ ^ 2 ≠ 0 := by positivity
  have := hsq.sqrt hpos
  have e : (fun s => Real.sqrt (‖f s‖ ^ 2)) = fun s => ‖f s‖ := by
    funext s; exact Real.sqrt_sq (norm_nonneg _)
  rw [e] at this
  convert this using 1
  rw [Real.sqrt_sq (norm_nonneg _)]
  field_simp

/-- The derivative density of `⟨G_r, H_r⟩/|G_r|`. -/
def ripDivDeriv (G G' H H' : V) : ℝ :=
  (rip G' H + rip G H') / ‖G‖ - rip G G' * rip G H / ‖G‖ ^ 3

lemma hasDerivAt_rip_div_norm {f g : ℝ → V} {f' g' : V} {s : ℝ} (hf : HasDerivAt f f' s)
    (hg : HasDerivAt g g' s) (h0 : f s ≠ 0) :
    HasDerivAt (fun s => rip (f s) (g s) / ‖f s‖) (ripDivDeriv (f s) f' (g s) g') s := by
  have hnum := hasDerivAt_rip hf hg
  have hden := hasDerivAt_norm_of_ne hf h0
  have hpos : ‖f s‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  refine (hnum.div hden hpos).congr_deriv ?_
  unfold ripDivDeriv
  field_simp
  ring

end Abstract

/-! ### The two-parameter family in one chart -/

section TwoParam

variable [FiniteDimensional ℂ V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set (V × ℝ)} (ch : C2Chart E S) (U W : V × ℝ → V × ℝ)
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

local notation "𝔪" => Module.finrank ℝ V

/-- The cofactor vector of `(Id + rU + sW)∘φ`. -/
def gdens2 (r s : ℝ) (y : E) : V :=
  ∑ a, (-detP (gA ch b a y + r • gB ch U b a y + s • gB ch W b a y)) • eV a

/-- Its `s`-derivative. -/
def gdens2s (r s : ℝ) (y : E) : V :=
  ∑ a, (-(fderiv ℝ detP (gA ch b a y + r • gB ch U b a y + s • gB ch W b a y)
    (gB ch W b a y))) • eV a

/-- The `r`-derivative of `gdens2s r 0`. -/
def gmixr (r : ℝ) (y : E) : V :=
  ∑ a, (-(fderiv ℝ (fderiv ℝ detP) (gA ch b a y + r • gB ch U b a y) (gB ch U b a y)
    (gB ch W b a y))) • eV a

/-- The volume density of `(Id + rU + sW)∘φ`. -/
def vdens2 (r s : ℝ) (y : E) : ℝ :=
  ((ch.φ y).2 + r * (U (ch.φ y)).2 + s * (W (ch.φ y)).2) *
    detP (vA ch b y + r • vB ch U b y + s • vB ch W b y)

/-- Its `s`-derivative. -/
def vdens2s (r s : ℝ) (y : E) : ℝ :=
  (W (ch.φ y)).2 * detP (vA ch b y + r • vB ch U b y + s • vB ch W b y) +
    ((ch.φ y).2 + r * (U (ch.φ y)).2 + s * (W (ch.φ y)).2) *
      fderiv ℝ detP (vA ch b y + r • vB ch U b y + s • vB ch W b y) (vB ch W b y)

/-- The `r`-derivative of `vdens2s r 0`. -/
def vmixr (r : ℝ) (y : E) : ℝ :=
  (U (ch.φ y)).2 * fderiv ℝ detP (vA ch b y + r • vB ch U b y) (vB ch W b y) +
    (W (ch.φ y)).2 * fderiv ℝ detP (vA ch b y + r • vB ch U b y) (vB ch U b y) +
    ((ch.φ y).2 + r * (U (ch.φ y)).2) *
      fderiv ℝ (fderiv ℝ detP) (vA ch b y + r • vB ch U b y) (vB ch U b y) (vB ch W b y)

variable {ch U W}

lemma affFam2_eq (r s : ℝ) : HPerimeterData.affFam2 U W r s = affFam (r • U + s • W) 1 := by
  funext p; simp [HPerimeterData.affFam2, affFam, add_assoc]

lemma cofG_affFam2 (hU : Differentiable ℝ U) (hW : Differentiable ℝ W) {y : E} (hy : y ∈ ch.U)
    (r s : ℝ) : cofG b (HPerimeterData.affFam2 U W r s ∘ ch.φ) y = gdens2 ch U W b r s y := by
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hUφ : DifferentiableAt ℝ (U ∘ ch.φ) y := (hU _).comp y hφ
  have hWφ : DifferentiableAt ℝ (W ∘ ch.φ) y := (hW _).comp y hφ
  have hd : Differentiable ℝ (r • U + s • W) := (hU.const_smul r).add (hW.const_smul s)
  rw [affFam2_eq, cofG_affFam b hd hy 1]
  have hrU : DifferentiableAt ℝ ((r • U) ∘ ch.φ) y := hUφ.const_smul r
  have hsW : DifferentiableAt ℝ ((s • W) ∘ ch.φ) y := hWφ.const_smul s
  simp only [gdens, gdens2, one_smul, gB_add hrU hsW, gB_smul hUφ, gB_smul hWφ, add_assoc]

lemma cofV_affFam2 (hU : Differentiable ℝ U) (hW : Differentiable ℝ W) {y : E} (hy : y ∈ ch.U)
    (r s : ℝ) : cofV b (HPerimeterData.affFam2 U W r s ∘ ch.φ) y = vdens2 ch U W b r s y := by
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hUφ : DifferentiableAt ℝ (U ∘ ch.φ) y := (hU _).comp y hφ
  have hWφ : DifferentiableAt ℝ (W ∘ ch.φ) y := (hW _).comp y hφ
  have hd : Differentiable ℝ (r • U + s • W) := (hU.const_smul r).add (hW.const_smul s)
  rw [affFam2_eq, cofV_affFam b hd hy 1]
  have hrU : DifferentiableAt ℝ ((r • U) ∘ ch.φ) y := hUφ.const_smul r
  have hsW : DifferentiableAt ℝ ((s • W) ∘ ch.φ) y := hWφ.const_smul s
  simp only [vdens, vdens2, one_smul, one_mul, vB_add hrU hsW, vB_smul hUφ, vB_smul hWφ,
    Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_assoc]

lemma hasDerivAt_gdens2 (r s : ℝ) (y : E) :
    HasDerivAt (fun s => gdens2 ch U W b r s y) (gdens2s ch U W b r s y) s := by
  unfold gdens2 gdens2s
  refine HasDerivAt.fun_sum fun a _ => ?_
  have hlin : HasDerivAt (fun s : ℝ => gA ch b a y + r • gB ch U b a y + s • gB ch W b a y)
      (gB ch W b a y) s := by
    simpa using ((hasDerivAt_id s).smul_const (gB ch W b a y)).const_add
      (gA ch b a y + r • gB ch U b a y)
  exact ((((contDiff_detP (n := 1)).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s
    hlin).neg).smul_const (eV a)

lemma hasDerivAt_gdens2s_zero (r : ℝ) (y : E) :
    HasDerivAt (fun r => gdens2s ch U W b r 0 y) (gmixr ch U W b r y) r := by
  unfold gdens2s gmixr
  simp only [zero_smul, add_zero]
  refine HasDerivAt.fun_sum fun a _ => ?_
  have hlin : HasDerivAt (fun r : ℝ => gA ch b a y + r • gB ch U b a y) (gB ch U b a y) r := by
    simpa using ((hasDerivAt_id r).smul_const (gB ch U b a y)).const_add (gA ch b a y)
  have hD : Differentiable ℝ (fderiv ℝ (detP (k := 𝔪 + 1))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h2 := ((hD _).hasFDerivAt.comp_hasDerivAt r hlin).clm_apply
    (hasDerivAt_const r (gB ch W b a y))
  simp only [map_zero, add_zero] at h2
  exact h2.neg.smul_const (eV a)

lemma hasDerivAt_vdens2 (r s : ℝ) (y : E) :
    HasDerivAt (fun s => vdens2 ch U W b r s y) (vdens2s ch U W b r s y) s := by
  have h1 : HasDerivAt (fun s => (ch.φ y).2 + r * (U (ch.φ y)).2 + s * (W (ch.φ y)).2)
      (W (ch.φ y)).2 s := by
    simpa using ((hasDerivAt_id s).mul_const (W (ch.φ y)).2).const_add
      ((ch.φ y).2 + r * (U (ch.φ y)).2)
  have hlin : HasDerivAt (fun s : ℝ => vA ch b y + r • vB ch U b y + s • vB ch W b y)
      (vB ch W b y) s := by
    simpa using ((hasDerivAt_id s).smul_const (vB ch W b y)).const_add
      (vA ch b y + r • vB ch U b y)
  have h2 := ((contDiff_detP (n := 1)).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt
    s hlin
  exact (h1.mul h2).congr_deriv (by simp [vdens2s])

lemma hasDerivAt_vdens2s_zero (r : ℝ) (y : E) :
    HasDerivAt (fun r => vdens2s ch U W b r 0 y) (vmixr ch U W b r y) r := by
  unfold vdens2s vmixr
  simp only [zero_smul, add_zero, zero_mul]
  have h1 : HasDerivAt (fun r => (ch.φ y).2 + r * (U (ch.φ y)).2) (U (ch.φ y)).2 r := by
    simpa using ((hasDerivAt_id r).mul_const (U (ch.φ y)).2).const_add (ch.φ y).2
  have hlin : HasDerivAt (fun r : ℝ => vA ch b y + r • vB ch U b y) (vB ch U b y) r := by
    simpa using ((hasDerivAt_id r).smul_const (vB ch U b y)).const_add (vA ch b y)
  have hdet := ((contDiff_detP (n := 1)).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt
    r hlin
  have hD : Differentiable ℝ (fderiv ℝ (detP (k := 𝔪))) :=
    ((contDiff_detP (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDd := ((hD _).hasFDerivAt.comp_hasDerivAt r hlin).clm_apply
    (hasDerivAt_const r (vB ch W b y))
  simp only [map_zero, add_zero] at hDd
  have := (hdet.const_mul (W (ch.φ y)).2).add (h1.mul hDd)
  refine this.congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-! #### Continuity -/

end TwoParam

/-! ### The mixed second derivative in one chart and on `Σ` -/

section Mixed

variable [FiniteDimensional ℂ V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {T : Set (V × ℝ)} {ch : C2Chart E T} {U W : V × ℝ → V × ℝ}
  (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

local notation "𝔪" => Module.finrank ℝ V

end Mixed

namespace HPerimeterData

variable [FiniteDimensional ℂ V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S : Set (V × ℝ)} {ι : Type*}
  {c : ι → C2Chart E S} (σ : HPerimeterData S c)
  {b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E} {N : V × ℝ → V × ℝ} {U W : V × ℝ → V × ℝ}

end HPerimeterData

end PansuC2
