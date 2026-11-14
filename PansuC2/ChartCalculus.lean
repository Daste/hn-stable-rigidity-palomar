/-
Horizontal calculus along a chart: `horDer`, `gradPair`, the shape form `shapeForm`, `|𝔖|²`, the
normal speed `speedFn`, `α`, `Zα` and the Jacobi potential `qC`, with their chart independence.
-/
module

public import PansuC2.ChartPartition
public import PansuC2.RigidityStable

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

/-! ### Pointwise objects -/

section Pointwise

variable (ch : C2Chart E S) (N : V × ℝ → V × ℝ)

/-- `E f = D(f∘φ)_y[lift E]`: the derivative of the function `f` on `Σ` along the horizontal tangent
vector `E` at `φ(y)`. -/
def horDer (f : V × ℝ → ℝ) (y : E) (X : V) : ℝ := fderiv ℝ (fun z => f (ch.φ z)) y (lift ch y X)

/-- `⟨∇^H_Σ f, ∇^H_Σ g⟩ = Σ_a (E_a f)(E_a g)` at `φ(y)`. -/
def gradPair (f g : V × ℝ → ℝ) (y : E) : ℝ :=
  frameSum (N (ch.φ y)) fun X => horDer ch f y X * horDer ch g y X

/-- `⟨𝔖X, Y⟩ = ½(⟨∇^𝒟_X ν_H, Y⟩ + ⟨∇^𝒟_Y ν_H, X⟩)` (horizontal shape operator). -/
def shapeForm (y : E) (X Y : V) : ℝ :=
  (rip (fderiv ℝ (nuC ch N) y (lift ch y X)) Y + rip (fderiv ℝ (nuC ch N) y (lift ch y Y)) X) / 2

/-- `|𝔖|² = Σ_{a,b} ⟨𝔖E_a, E_b⟩²`. -/
def shapeSqC (y : E) : ℝ :=
  frameSum (N (ch.φ y)) fun X => frameSum (N (ch.φ y)) fun Y => shapeForm ch N y X Y ^ 2

/-- `α = tan u` (Z = Jν_H, α = tan u). -/
def alphaC (y : E) : ℝ := Real.tan (tiltC ch N y)

/-- `Zα = sec²u Zu`. -/
def ZalphaC (y : E) : ℝ := ZuC ch N y / Real.cos (tiltC ch N y) ^ 2

/-- **The Jacobi potential** `q_Σ = |𝔖|² + 4Zα + 2(n+1)α²` (the Jacobi potential q = |𝔖|² + 4Zα + 2(n+1)α²), `n = dim_ℂ V`. -/
def qC (y : E) : ℝ :=
  shapeSqC ch N y + 4 * ZalphaC ch N y + 2 * ((Module.finrank ℂ V : ℝ) + 1) * alphaC ch N y ^ 2

end Pointwise

/-- The normalized speed `φ_W = g₁(N, W)/|N_H|` as a function on the ambient space (`speedC` along a chart). -/
def speedFn (N W : V × ℝ → V × ℝ) (p : V × ℝ) : ℝ :=
  g1pair (Heis.ofProd p) (N p) (W p) / ‖(N p).1‖

/-- `α = tan u = N_T/|N_H|` as a function on the ambient space. -/
def alphaFn (N : V × ℝ → V × ℝ) (p : V × ℝ) : ℝ := Real.tan (tiltOf (N p))

lemma speedFn_comp (ch : C2Chart E S) (N W : V × ℝ → V × ℝ) (y : E) :
    speedFn N W (ch.φ y) = speedC ch N W y := rfl

lemma alphaFn_comp (ch : C2Chart E S) (N : V × ℝ → V × ℝ) (y : E) :
    alphaFn N (ch.φ y) = alphaC ch N y := rfl

/-! ### Sanity checks and algebra -/

section Algebra

variable {ch : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- Sanity: `tr 𝔖 = H₀` (`H₀ = tr 𝔖`, the antisymmetric part has no trace). -/
lemma frameSum_shapeForm_self (y : E) :
    frameSum (N (ch.φ y)) (fun X => shapeForm ch N y X X) = H0C ch N y := by
  simp only [shapeForm, H0C]
  congr 1; ext X; ring

lemma shapeForm_comm (y : E) (X Y : V) : shapeForm ch N y X Y = shapeForm ch N y Y X := by
  simp only [shapeForm]; ring

lemma shapeSqC_nonneg (y : E) : 0 ≤ shapeSqC ch N y := by
  unfold shapeSqC frameSum
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma gradPair_comm (f g : V × ℝ → ℝ) (y : E) : gradPair ch N f g y = gradPair ch N g f y := by
  simp only [gradPair, mul_comm]

variable {f g h : V × ℝ → ℝ} {y : E}

/-- **Product rule** `E(fg) = f Eg + g Ef`. -/
lemma horDer_mul (hf : DifferentiableAt ℝ (fun z => f (ch.φ z)) y)
    (hg : DifferentiableAt ℝ (fun z => g (ch.φ z)) y) (X : V) :
    horDer ch (fun p => f p * g p) y X = f (ch.φ y) * horDer ch g y X + g (ch.φ y) * horDer ch f y X := by
  simp only [horDer]
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- **Chain rule** `E(F∘f) = F'(f) Ef`. -/
lemma horDer_comp {F : ℝ → ℝ} (hF : DifferentiableAt ℝ F (f (ch.φ y)))
    (hf : DifferentiableAt ℝ (fun z => f (ch.φ z)) y) (X : V) :
    horDer ch (fun p => F (f p)) y X = deriv F (f (ch.φ y)) * horDer ch f y X := by
  simp only [horDer]
  have : (fun z => F (f (ch.φ z))) = F ∘ fun z => f (ch.φ z) := rfl
  rw [this, fderiv_comp y hF hf, ContinuousLinearMap.comp_apply]
  set v := fderiv ℝ (fun z => f (ch.φ z)) y (lift ch y X)
  rw [show v = v • (1 : ℝ) by rw [smul_eq_mul, mul_one], map_smul, smul_eq_mul,
    fderiv_apply_one_eq_deriv, mul_comm, smul_eq_mul, mul_one]

/-- `⟨∇(fg), ∇h⟩ = f⟨∇g, ∇h⟩ + g⟨∇f, ∇h⟩`. -/
lemma gradPair_mul_left (hf : DifferentiableAt ℝ (fun z => f (ch.φ z)) y)
    (hg : DifferentiableAt ℝ (fun z => g (ch.φ z)) y) :
    gradPair ch N (fun p => f p * g p) h y =
      f (ch.φ y) * gradPair ch N g h y + g (ch.φ y) * gradPair ch N f h y := by
  simp only [gradPair, frameSum, horDer_mul hf hg, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => by ring

/-- `⟨∇(F∘f), ∇h⟩ = F'(f)⟨∇f, ∇h⟩`. -/
lemma gradPair_comp_left {F : ℝ → ℝ} (hF : DifferentiableAt ℝ F (f (ch.φ y)))
    (hf : DifferentiableAt ℝ (fun z => f (ch.φ z)) y) :
    gradPair ch N (fun p => F (f p)) h y = deriv F (f (ch.φ y)) * gradPair ch N f h y := by
  simp only [gradPair, frameSum, horDer_comp hF hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

end Algebra

/-! ### Chart independence -/

section Trans

variable [FiniteDimensional ℝ E] {ch ch' : C2Chart E S} {N : V × ℝ → V × ℝ}

/-- The derivative of a function on `Σ` along a horizontal tangent vector does not depend on the chart
(for any target space). -/
lemma fderiv_lift_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN' : ChartNormal ch' N) (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch')
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : V × ℝ → F}
    (hg : DifferentiableAt ℝ (fun z => g (ch'.φ z)) (trans ch ch' y))
    {X : V} (hX : X ∈ horSpace (N (ch.φ y))) :
    fderiv ℝ (fun z => g (ch.φ z)) y (lift ch y X) =
      fderiv ℝ (fun z => g (ch'.φ z)) (trans ch ch' y) (lift ch' (trans ch ch' y) X) := by
  set x := trans ch ch' y
  have hx : x ∈ ch'.U := trans_mem hy
  have hφx : ch'.φ x = ch.φ y := φ_trans hy
  have hτ := differentiableAt_trans hE hinj' hy
  have hev : (fun z => g (ch.φ z)) =ᶠ[𝓝 y] (fun z => g (ch'.φ z)) ∘ trans ch ch' := by
    filter_upwards [eventually_φ_trans hy] with z hz
    simp [hz]
  have hD : fderiv ℝ (fun z => g (ch.φ z)) y =
      (fderiv ℝ (fun z => g (ch'.φ z)) x).comp (fderiv ℝ (trans ch ch') y) := by
    rw [hev.fderiv_eq, fderiv_comp y hg hτ]
  have hX' : X ∈ horSpace (N (ch'.φ x)) := by rwa [hφx]
  have hlu : fderiv ℝ (trans ch ch') y (lift ch y X) = lift ch' x X := by
    have hsurj : Function.Surjective (fderiv ℝ (trans ch ch') y) := by
      have hi := injective_fderiv_trans hE hinj' hy
      exact (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ (trans ch ch') y : E →ₗ[ℝ] E))).mp hi
    obtain ⟨u, hu⟩ := hsurj (lift ch' x X)
    have : lift ch y X = u := by
      apply lift_eq_of_fderiv hy.1
      rw [fderiv_eq_comp_trans hE hinj' hy, ContinuousLinearMap.comp_apply, hu,
        fderiv_lift hE hN' hx hX', hφx]
    rw [this, hu]
  rw [hD, ContinuousLinearMap.comp_apply, hlu]

lemma horDer_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN' : ChartNormal ch' N) (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch')
    {f : V × ℝ → ℝ} (hf : DifferentiableAt ℝ (fun z => f (ch'.φ z)) (trans ch ch' y))
    {X : V} (hX : X ∈ horSpace (N (ch.φ y))) :
    horDer ch f y X = horDer ch' f (trans ch ch' y) X :=
  fderiv_lift_trans hE hN' hinj' hy hf hX

/-- `⟨∇^H_Σ f, ∇^H_Σ g⟩` does not depend on the chart. -/
lemma gradPair_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN' : ChartNormal ch' N) (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch')
    {f g : V × ℝ → ℝ} (hf : DifferentiableAt ℝ (fun z => f (ch'.φ z)) (trans ch ch' y))
    (hg : DifferentiableAt ℝ (fun z => g (ch'.φ z)) (trans ch ch' y)) :
    gradPair ch N f g y = gradPair ch' N f g (trans ch ch' y) := by
  have hφx : ch'.φ (trans ch ch' y) = ch.φ y := φ_trans hy
  simp only [gradPair]
  rw [hφx]
  unfold frameSum
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := (hframe (N (ch.φ y)) k).2
  dsimp only
  rw [horDer_trans hE hN' hinj' hy hf hk, horDer_trans hE hN' hinj' hy hg hk]

/-- `⟨𝔖X, Y⟩` does not depend on the chart. -/
lemma shapeForm_trans (hE : Module.finrank ℝ E = 2 * Module.finrank ℂ V)
    (hN' : ChartNormal ch' N) (hinj' : InjOn ch'.φ ch'.U) {y : E} (hy : y ∈ overlap ch ch')
    (hreg : (N (ch.φ y)).1 ≠ 0) {X Y : V} (hX : X ∈ horSpace (N (ch.φ y)))
    (hY : Y ∈ horSpace (N (ch.φ y))) :
    shapeForm ch N y X Y = shapeForm ch' N (trans ch ch' y) X Y := by
  have hφx : ch'.φ (trans ch ch' y) = ch.φ y := φ_trans hy
  have hreg' : (N (ch'.φ (trans ch ch' y))).1 ≠ 0 := by rwa [hφx]
  have hd : DifferentiableAt ℝ (fun z => nuOf (N (ch'.φ z))) (trans ch ch' y) :=
    (contDiffAt_nuC hN' (trans_mem hy) hreg').differentiableAt one_ne_zero
  have e : ∀ Z ∈ horSpace (N (ch.φ y)), fderiv ℝ (nuC ch N) y (lift ch y Z) =
      fderiv ℝ (nuC ch' N) (trans ch ch' y) (lift ch' (trans ch ch' y) Z) :=
    fun Z hZ => fderiv_lift_trans (g := fun p => nuOf (N p)) hE hN' hinj' hy hd hZ
  simp only [shapeForm, e X hX, e Y hY]
