/-
T2, step R5 (part 3): **the chart perimeter and volume along a nonlinear family.**

For a jointly smooth family `F : ℝ × (V × ℝ) → V × ℝ` with `F(0, ·) = Id` (`Φ_τ = F(τ, ·)`), the
cofactor vector of the deformed chart `Φ_τ ∘ φ` is `G_τ(y) = cofJ(jet F (τ, ξ(y)))`, where
`ξ(y) = (φ(y), (Dφ(y) b_j)_j)` is the chart data and `cofJ` the (polynomial) cofactor map
(`JetFamily.lean`). From the abstract differentiation lemmas of `ParamNorm.lean` and the rank bound
at characteristic points (`chart_rank_cofG`, `uniform_sublevel`):

* `τ ↦ P_c(Φ_τ)` is differentiable at every `τ` near `0` (any `n ≥ 1`);
* its derivative is differentiable at `0` (`n ≥ 2`), with
  `d²/dτ²|₀ P_c(Φ_τ) = d²/ds²|₀ P_c(Id + sW) + d/ds|₀ P_c(Id + sA)`,
  `W = ∂_τΦ|₀`, `A = ∂_τ²Φ|₀` (CKL-JS Proposition 2.6 for
  nonlinear families);
* the same for `V_c` (smooth densities, no singularity).
-/
module

public import PansuC2.ChartSecondVariation
public import PansuC2.Sublevel
public import PansuC2.SublevelChart
public import PansuC2.T2.JetFamily
public import PansuC2.T2.ParamNorm

@[expose] public section

open Complex Filter Topology Set MeasureTheory Function Module
open scoped ENNReal ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PansuC2

namespace NL

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝔪" => Module.finrank ℝ V

/-! ### The cofactor and volume maps on jets -/

/-- The cofactor map `(p, w) ↦ Σ_a −det[hor(p, e_a), w_1, …, w_{2n}] e_a` (so that
`cofG b f x = cofJ (f x, (Df(x) b_j)_j)`). -/
def cofJ (q : (V × ℝ) × (Fin 𝔪 → V × ℝ)) : V :=
  ∑ a, (-(coordMat (Matrix.vecCons (hor q.1 (eV a)) q.2)).det) • eV a

/-- The volume map `(p, w) ↦ t(p) det(⟨e_k, z(w_j)⟩)` (so that
`cofV b f x = volJ (f x, (Df(x) b_j)_j)`). -/
def volJ (q : (V × ℝ) × (Fin 𝔪 → V × ℝ)) : ℝ :=
  q.1.2 * (Matrix.of fun k j => rip (eV k) (q.2 j).1).det

lemma cofG_eq_cofJ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 𝔪) ℝ E) (f : E → V × ℝ) (x : E) :
    cofG b f x = cofJ (f x, fun j => fderiv ℝ f x (b j)) := rfl

lemma cofV_eq_volJ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 𝔪) ℝ E) (f : E → V × ℝ) (x : E) :
    cofV b f x = volJ (f x, fun j => fderiv ℝ f x (b j)) := rfl

lemma contDiff_coordMat_entry {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : X → Fin (𝔪 + 1) → V × ℝ} (hu : ∀ c, ContDiff ℝ ∞ (fun y => u y c)) :
    ContDiff ℝ ∞ (fun y => fun r c => coordMat (u y) r c) := by
  refine contDiff_pi.mpr fun r => contDiff_pi.mpr fun c => ?_
  cases r using Fin.cases with
  | zero => simpa [coordMat] using (hu c).snd
  | succ k =>
    have : (fun y => coordMat (u y) k.succ c) = fun y => inner ℝ (eV k) (u y c).1 := by
      funext y; simp [coordMat, rip_eq_real_inner]
    rw [this]
    exact contDiff_const.inner ℝ (hu c).fst

lemma contDiff_cofJ : ContDiff ℝ ∞ (cofJ (V := V)) := by
  have hdet : ∀ a : Fin 𝔪, ContDiff ℝ ∞ (fun q : (V × ℝ) × (Fin 𝔪 → V × ℝ) =>
      (coordMat (Matrix.vecCons (hor q.1 (eV a)) q.2)).det) := by
    intro a
    have hM : ContDiff ℝ ∞ (fun q : (V × ℝ) × (Fin 𝔪 → V × ℝ) =>
        fun r c => coordMat (Matrix.vecCons (hor q.1 (eV a)) q.2) r c) := by
      refine contDiff_coordMat_entry fun c => ?_
      cases c using Fin.cases with
      | zero =>
        simp only [Matrix.cons_val_zero, hor]
        have : (fun q : (V × ℝ) × (Fin 𝔪 → V × ℝ) => -rip (I • q.1.1) (eV a)) =
            fun q => -inner ℝ (I • q.1.1) (eV a) := by
          funext q; rw [rip_eq_real_inner]
        refine contDiff_const.prodMk ?_
        rw [this]
        exact ((contDiff_const.smul contDiff_fst.fst).inner ℝ contDiff_const).neg
      | succ j =>
        simp only [Matrix.cons_val_succ]
        exact (contDiff_apply ℝ (V × ℝ) j).comp contDiff_snd
    exact (contDiff_detP (k := 𝔪 + 1) (n := ∞)).comp hM
  unfold cofJ
  exact ContDiff.sum fun a _ => ((hdet a).neg).smul (contDiff_const (c := (eV a : V)))

lemma contDiff_volJ : ContDiff ℝ ∞ (volJ (V := V)) := by
  unfold volJ
  refine contDiff_fst.snd.mul ?_
  have hM : ContDiff ℝ ∞ (fun q : (V × ℝ) × (Fin 𝔪 → V × ℝ) =>
      fun k j => rip (eV k) (q.2 j).1) := by
    refine contDiff_pi.mpr fun k => contDiff_pi.mpr fun j => ?_
    have : (fun q : (V × ℝ) × (Fin 𝔪 → V × ℝ) => rip (eV k) (q.2 j).1) =
        fun q => inner ℝ (eV k) (q.2 j).1 := by
      funext q; rw [rip_eq_real_inner]
    rw [this]
    exact contDiff_const.inner ℝ ((contDiff_apply ℝ (V × ℝ) j).comp contDiff_snd).fst
  exact (contDiff_detP (k := 𝔪) (n := ∞)).comp hM

/-! ### Chart data -/

section ChartData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (V × ℝ)}

/-- The chart data `ξ(y) = (φ(y), (Dφ(y) b_j)_j)`. -/
def ξ (ch : C2Chart E S) (b : Module.Basis (Fin 𝔪) ℝ E) (y : E) : (V × ℝ) × (Fin 𝔪 → V × ℝ) :=
  (ch.φ y, fun j => fderiv ℝ ch.φ y (b j))

variable (ch : C2Chart E S) (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

lemma contDiffOn_ξ : ContDiffOn ℝ 1 (ξ ch b) ch.U := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ ch.φ) ch.U :=
    ch.contDiff.fderiv_of_isOpen ch.isOpen (by norm_num)
  refine (ch.contDiff.of_le (by norm_num)).prodMk ?_
  exact contDiffOn_pi.2 fun j => hD.clm_apply contDiffOn_const

lemma continuousOn_ξ : ContinuousOn (ξ ch b) ch.U := (contDiffOn_ξ ch b).continuousOn

variable {ch}

lemma contDiffAt_ξ {y : E} (hy : y ∈ ch.U) : ContDiffAt ℝ 1 (ξ ch b) y :=
  (contDiffOn_ξ ch b).contDiffAt (ch.isOpen.mem_nhds hy)

/-- The cofactor vector of `Φ_τ ∘ φ` is `𝒢(jet)`. -/
lemma cofG_family {F : ℝ × (V × ℝ) → V × ℝ} (hF : ContDiff ℝ ∞ F) (τ : ℝ) {y : E}
    (hy : y ∈ ch.U) :
    cofG b ((fun p => F (τ, p)) ∘ ch.φ) y = Jet.G0 cofJ F (τ, ξ ch b y) := by
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hFd : DifferentiableAt ℝ F (τ, ch.φ y) := (hF.differentiable (by simp)) _
  have hFτ : DifferentiableAt ℝ (fun p => F (τ, p)) (ch.φ y) :=
    hFd.comp (ch.φ y) ((differentiableAt_const τ).prodMk differentiableAt_id)
  rw [cofG_eq_cofJ, Jet.G0, Jet.jet]
  congr 2
  funext j
  rw [fderiv_comp y hFτ hφ, ContinuousLinearMap.comp_apply, Jet.fderiv_partial hFd]
  rfl

lemma cofV_family {F : ℝ × (V × ℝ) → V × ℝ} (hF : ContDiff ℝ ∞ F) (τ : ℝ) {y : E}
    (hy : y ∈ ch.U) :
    cofV b ((fun p => F (τ, p)) ∘ ch.φ) y = Jet.G0 volJ F (τ, ξ ch b y) := by
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hFd : DifferentiableAt ℝ F (τ, ch.φ y) := (hF.differentiable (by simp)) _
  have hFτ : DifferentiableAt ℝ (fun p => F (τ, p)) (ch.φ y) :=
    hFd.comp (ch.φ y) ((differentiableAt_const τ).prodMk differentiableAt_id)
  rw [cofV_eq_volJ, Jet.G0, Jet.jet]
  congr 2
  funext j
  rw [fderiv_comp y hFτ hφ, ContinuousLinearMap.comp_apply, Jet.fderiv_partial hFd]
  rfl

/-- The affine family in jet form: `G_{(Id+sW)∘φ} = cofJ(jetA W (s, ξ))`. -/
lemma cofG_affFam_jet {W : V × ℝ → V × ℝ} (hW : Differentiable ℝ W) (s : ℝ) {y : E}
    (hy : y ∈ ch.U) :
    cofG b (affFam W s ∘ ch.φ) y = cofJ (Jet.jetA W (s, ξ ch b y)) := by
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hA : HasFDerivAt (affFam W s) (ContinuousLinearMap.id ℝ _ + s • fderiv ℝ W (ch.φ y))
      (ch.φ y) := by
    have := (hasFDerivAt_id (ch.φ y)).add ((hW (ch.φ y)).hasFDerivAt.const_smul s)
    exact this
  rw [cofG_eq_cofJ, Jet.jetA]
  congr 2
  funext j
  rw [fderiv_comp y hA.differentiableAt hφ, ContinuousLinearMap.comp_apply, hA.fderiv]
  simp [ξ]

lemma cofV_affFam_jet {W : V × ℝ → V × ℝ} (hW : Differentiable ℝ W) (s : ℝ) {y : E}
    (hy : y ∈ ch.U) :
    cofV b (affFam W s ∘ ch.φ) y = volJ (Jet.jetA W (s, ξ ch b y)) := by
  have hφ : DifferentiableAt ℝ ch.φ y :=
    (ch.contDiff.contDiffAt (ch.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hA : HasFDerivAt (affFam W s) (ContinuousLinearMap.id ℝ _ + s • fderiv ℝ W (ch.φ y))
      (ch.φ y) := by
    have := (hasFDerivAt_id (ch.φ y)).add ((hW (ch.φ y)).hasFDerivAt.const_smul s)
    exact this
  rw [cofV_eq_volJ, Jet.jetA]
  congr 2
  funext j
  rw [fderiv_comp y hA.differentiableAt hφ, ContinuousLinearMap.comp_apply, hA.fderiv]
  simp [ξ]

end ChartData

/-! ### The perimeter densities along the family, in one chart -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {S : Set (V × ℝ)}

/-- The cofactor vector `G_τ = G_{Φ_τ∘φ}` of the deformed chart, `Φ_τ = F(τ, ·)`. -/
def gF (F : ℝ × (V × ℝ) → V × ℝ) (ch : C2Chart E S) (b : Module.Basis (Fin 𝔪) ℝ E)
    (τ : ℝ) (y : E) : V := Jet.G0 cofJ F (τ, ξ ch b y)

/-- `∂_τ G_τ`. -/
def gF1 (F : ℝ × (V × ℝ) → V × ℝ) (ch : C2Chart E S) (b : Module.Basis (Fin 𝔪) ℝ E)
    (τ : ℝ) (y : E) : V := Jet.G1 cofJ F (τ, ξ ch b y)

/-- `∂_τ² G_τ`. -/
def gF2 (F : ℝ × (V × ℝ) → V × ℝ) (ch : C2Chart E S) (b : Module.Basis (Fin 𝔪) ℝ E)
    (τ : ℝ) (y : E) : V := Jet.G2 cofJ F (τ, ξ ch b y)

variable {F : ℝ × (V × ℝ) → V × ℝ} {ch : C2Chart E S} (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ E)

/-- The velocity field `W = ∂_τΦ|₀` and the acceleration field `A = ∂_τ²Φ|₀`. -/
def velF (F : ℝ × (V × ℝ) → V × ℝ) (p : V × ℝ) : V × ℝ := Jet.dτ F (0, p)

def accF (F : ℝ × (V × ℝ) → V × ℝ) (p : V × ℝ) : V × ℝ := Jet.dτ (Jet.dτ F) (0, p)

lemma contDiff_velF (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (velF F) :=
  (Jet.contDiff_dτ hF).comp (contDiff_const.prodMk contDiff_id)

lemma contDiff_accF (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (accF F) :=
  (Jet.contDiff_dτ (Jet.contDiff_dτ hF)).comp (contDiff_const.prodMk contDiff_id)

lemma family_gF (hF : ContDiff ℝ ∞ F) {K : Set E} (hKU : K ⊆ ch.U) :
    ParamNorm.Family (gF F ch b) (gF1 F ch b) (gF2 F ch b) K where
  hasDerivAt τ y _ :=
    Jet.hasDerivAt_G0 contDiff_cofJ hF τ (ξ ch b y).1 (ξ ch b y).2
  hasDerivAt' τ y _ :=
    Jet.hasDerivAt_G1 contDiff_cofJ hF τ (ξ ch b y).1 (ξ ch b y).2
  cont := by
    have h : ContinuousOn (fun q : ℝ × E => ((q.1, ξ ch b q.2) : ℝ × _)) (univ ×ˢ K) :=
      continuousOn_fst.prodMk ((continuousOn_ξ ch b).comp continuousOn_snd fun q hq => hKU hq.2)
    exact (Jet.contDiff_G0 contDiff_cofJ hF).continuous.comp_continuousOn h
  cont' := by
    have h : ContinuousOn (fun q : ℝ × E => ((q.1, ξ ch b q.2) : ℝ × _)) (univ ×ˢ K) :=
      continuousOn_fst.prodMk ((continuousOn_ξ ch b).comp continuousOn_snd fun q hq => hKU hq.2)
    exact (Jet.contDiff_G1 contDiff_cofJ hF).continuous.comp_continuousOn h
  cont'' := by
    have h : ContinuousOn (fun q : ℝ × E => ((q.1, ξ ch b q.2) : ℝ × _)) (univ ×ˢ K) :=
      continuousOn_fst.prodMk ((continuousOn_ξ ch b).comp continuousOn_snd fun q hq => hKU hq.2)
    exact (Jet.contDiff_G2 contDiff_cofJ hF).continuous.comp_continuousOn h

/-- At `τ = 0` the deformed cofactor vector is the cofactor vector of the chart. -/
lemma gF_zero (hF : ContDiff ℝ ∞ F) (hF0 : ∀ p, F (0, p) = p) (y : E) :
    gF F ch b 0 y = cofG b ch.φ y :=
  (Jet.G_zero (𝒢 := cofJ) hF hF0 (ξ ch b y).1 (ξ ch b y).2).1

lemma gdens_eq_cofJ {W : V × ℝ → V × ℝ} (hW : Differentiable ℝ W) (s : ℝ) {y : E}
    (hy : y ∈ ch.U) : gdens ch W b s y = cofJ (Jet.jetA W (s, ξ ch b y)) := by
  rw [← cofG_affFam b hW hy, cofG_affFam_jet b hW s hy]

lemma gdensDeriv_eq {W : V × ℝ → V × ℝ} (hW : Differentiable ℝ W) (s : ℝ) {y : E}
    (hy : y ∈ ch.U) :
    gdensDeriv ch W b s y =
      fderiv ℝ cofJ (Jet.jetA W (s, ξ ch b y)) (Jet.dir W (ξ ch b y).1 (ξ ch b y).2) := by
  have h1 := hasDerivAt_gdens (ch := ch) (W := W) b s y
  have h2 := Jet.hasDerivAt_jetA_density contDiff_cofJ W s (ξ ch b y).1 (ξ ch b y).2
  have e : (fun s => gdens ch W b s y) = fun s => cofJ (Jet.jetA W (s, ξ ch b y)) :=
    funext fun s => gdens_eq_cofJ b hW s hy
  rw [e] at h1
  exact h1.unique h2

lemma gdensDeriv2_eq {W : V × ℝ → V × ℝ} (hW : Differentiable ℝ W) (s : ℝ) {y : E}
    (hy : y ∈ ch.U) :
    gdensDeriv2 ch W b s y =
      fderiv ℝ (fderiv ℝ cofJ) (Jet.jetA W (s, ξ ch b y)) (Jet.dir W (ξ ch b y).1 (ξ ch b y).2)
        (Jet.dir W (ξ ch b y).1 (ξ ch b y).2) := by
  have h1 := hasDerivAt_gdensDeriv (ch := ch) (W := W) b s y
  have h2 := Jet.hasDerivAt_jetA_density' contDiff_cofJ W s (ξ ch b y).1 (ξ ch b y).2
  have e : (fun s => gdensDeriv ch W b s y) = fun s =>
      fderiv ℝ cofJ (Jet.jetA W (s, ξ ch b y)) (Jet.dir W (ξ ch b y).1 (ξ ch b y).2) :=
    funext fun s => gdensDeriv_eq b hW s hy
  rw [e] at h1
  exact h1.unique h2

/-- **At `τ = 0`**: `G₀ = G_{(Id+sW)∘φ}|₀`, `∂_τG|₀ = ∂_sG_{(Id+sW)∘φ}|₀`,
`∂_τ²G|₀ = ∂_s²G_{(Id+sW)∘φ}|₀ + ∂_sG_{(Id+sA)∘φ}|₀`. -/
lemma gF_zero_eq (hF : ContDiff ℝ ∞ F) (hF0 : ∀ p, F (0, p) = p) {y : E} (hy : y ∈ ch.U) :
    gF F ch b 0 y = gdens ch (velF F) b 0 y ∧
    gF1 F ch b 0 y = gdensDeriv ch (velF F) b 0 y ∧
    gF2 F ch b 0 y = gdensDeriv2 ch (velF F) b 0 y + gdensDeriv ch (accF F) b 0 y := by
  have hW : Differentiable ℝ (velF F) := (contDiff_velF hF).differentiable (by simp)
  have hA : Differentiable ℝ (accF F) := (contDiff_accF hF).differentiable (by simp)
  obtain ⟨e0, e1, e2⟩ := Jet.G_zero (𝒢 := cofJ) hF hF0 (ξ ch b y).1 (ξ ch b y).2
  refine ⟨?_, ?_, ?_⟩
  · rw [gF, e0, gdens_eq_cofJ b hW 0 hy, Jet.jetA_zero]
  · rw [gF1, e1, gdensDeriv_eq b hW 0 hy, Jet.jetA_zero]; rfl
  · rw [gF2, e2, gdensDeriv2_eq b hW 0 hy, gdensDeriv_eq b hA 0 hy, Jet.jetA_zero, Jet.jetA_zero]; rfl

/-- The hypotheses of the uniform sublevel bound for `G_τ`: joint `C¹` regularity near `τ = 0` and
the rank bound at the zeros of `G₀ = G_φ` (`chart_rank_cofG`). -/
lemma sublevel_hyps_gF (hF : ContDiff ℝ ∞ F) (hF0 : ∀ p, F (0, p) = p) {N : V × ℝ → V × ℝ}
    (hN : ChartNormal ch N) {K : Set E} (hKU : K ⊆ ch.U) :
    (∀ y ∈ K, ContDiffAt ℝ 1 (fun q : ℝ × E => gF F ch b q.1 q.2) (0, y)) ∧
    (∀ y ∈ K, gF F ch b 0 y = 0 → finrank ℂ V ≤ finrank ℝ (LinearMap.range
      (fderivSnd (fun q : ℝ × E => gF F ch b q.1 q.2) (0, y) : E →ₗ[ℝ] V))) := by
  set G : ℝ × E → V := fun q => gF F ch b q.1 q.2
  have hGc : ∀ y ∈ K, ContDiffAt ℝ 1 G (0, y) := by
    intro y hy
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × E => ((q.1, ξ ch b q.2) : ℝ × _)) (0, y) :=
      contDiffAt_fst.prodMk ((contDiffAt_ξ b (hKU hy)).comp (0, y) contDiffAt_snd)
    exact ((Jet.contDiff_G0 contDiff_cofJ hF).of_le (by simp)).contDiffAt.comp (0, y) h1
  refine ⟨hGc, ?_⟩
  intro y hy h0
  have hyU := hKU hy
  have hd : fderivSnd G (0, y) = fderiv ℝ (cofG b ch.φ) y := by
    have h0' : HasFDerivAt G (fderiv ℝ G (0, y)) ((0 : ℝ), y) :=
      ((hGc y hy).differentiableAt (by norm_num)).hasFDerivAt
    have h1 : HasFDerivAt (fun y' => G (0, y')) (fderivSnd G (0, y)) y := by
      have := h0'.comp y ((hasFDerivAt_const (0 : ℝ) y).prodMk (hasFDerivAt_id y))
      convert this using 1
      · ext v; simp
      · ext v; simp [fderivSnd]
    have e : (fun y' => G (0, y')) = cofG b ch.φ := funext fun y' => gF_zero b hF hF0 y'
    rw [e] at h1
    exact h1.fderiv.symm
  rw [hd]
  have hc : (N (ch.φ y)).1 = 0 := by
    have h0'' : cofG b ch.φ y = 0 := by rw [← gF_zero b hF hF0 y]; exact h0
    rw [cofG_chart hN b hyU, neg_smul, neg_eq_zero] at h0''
    exact (smul_eq_zero.mp h0'').resolve_left (chartDet_ne_zero hN b hyU)
  exact chart_rank_cofG hN b hyU hc

lemma pd_zero_eq (hF : ContDiff ℝ ∞ F) (hF0 : ∀ p, F (0, p) = p) {y : E} (hy : y ∈ ch.U) :
    ParamNorm.pd (gF F ch b) (gF1 F ch b) 0 y = pdensDeriv ch (velF F) b 0 y := by
  obtain ⟨e0, e1, -⟩ := gF_zero_eq b hF hF0 hy
  simp only [ParamNorm.pd, pdensDeriv, e0, e1, rip_eq_real_inner]

lemma p2_zero_eq (hF : ContDiff ℝ ∞ F) (hF0 : ∀ p, F (0, p) = p) {y : E} (hy : y ∈ ch.U) :
    ParamNorm.p2 (gF F ch b) (gF1 F ch b) (gF2 F ch b) 0 y =
      pdens2 ch (velF F) b 0 y + pdensDeriv ch (accF F) b 0 y := by
  have hW : Differentiable ℝ (velF F) := (contDiff_velF hF).differentiable (by simp)
  have hA : Differentiable ℝ (accF F) := (contDiff_accF hF).differentiable (by simp)
  obtain ⟨e0, e1, e2⟩ := gF_zero_eq b hF hF0 hy
  have hA0 : gdens ch (accF F) b 0 y = gdens ch (velF F) b 0 y := by
    rw [gdens_eq_cofJ b hA 0 hy, gdens_eq_cofJ b hW 0 hy, Jet.jetA_zero, Jet.jetA_zero]
  simp only [ParamNorm.p2, pdens2, pdensDeriv, e0, e1, e2, hA0, rip_eq_real_inner,
    inner_add_right]
  ring

/-- The affine family `Id + sW` satisfies the standing hypotheses of `ParamNorm`. -/
lemma family_gdens {W : V × ℝ → V × ℝ} (hW : ContDiff ℝ 1 W) {K : Set E} (hKU : K ⊆ ch.U) :
    ParamNorm.Family (gdens ch W b) (gdensDeriv ch W b) (gdensDeriv2 ch W b) K where
  hasDerivAt τ y _ := hasDerivAt_gdens b τ y
  hasDerivAt' τ y _ := hasDerivAt_gdensDeriv b τ y
  cont := (continuousOn_gdens_gdensDeriv (ch := ch) b hW).1.mono (prod_mono subset_rfl hKU)
  cont' := (continuousOn_gdens_gdensDeriv (ch := ch) b hW).2.mono (prod_mono subset_rfl hKU)
  cont'' := (continuousOn_gdensDeriv2 (ch := ch) (W := W) b hW).mono (prod_mono subset_rfl hKU)

lemma gdens_zero_eq {W : V × ℝ → V × ℝ} (hW : Differentiable ℝ W) {y : E} (hy : y ∈ ch.U) :
    gdens ch W b 0 y = cofG b ch.φ y := by
  rw [← cofG_affFam b hW hy 0, affFam_zero, Function.id_comp]

/-- **One chart, first derivative near `0`** (any `n ≥ 1`). -/
theorem chart_eventually_hasDerivAt (hV : 0 < finrank ℂ V) (hF : ContDiff ℝ ∞ F)
    (hF0 : ∀ p, F (0, p) = p) {N : V × ℝ → V × ℝ} (hN : ChartNormal ch N) {χ : V × ℝ → ℝ}
    (hχ : Continuous χ) (hχ0 : ∀ p, 0 ≤ χ p) {K : Set E} (hKc : IsCompact K) (hKU : K ⊆ ch.U)
    (hK0 : ∀ y ∈ ch.U, y ∉ K → χ (ch.φ y) = 0) :
    ∀ᶠ τ₀ in 𝓝 (0 : ℝ), HasDerivAt
      (fun τ => ∫ y in ch.U, χ (ch.φ y) * ‖cofG b ((fun p => F (τ, p)) ∘ ch.φ) y‖ ∂b.addHaar)
      (∫ y in ch.U, χ (ch.φ y) * ParamNorm.pd (gF F ch b) (gF1 F ch b) τ₀ y ∂b.addHaar) τ₀ := by
  set μ := b.addHaar
  have hU : MeasurableSet ch.U := ch.isOpen.measurableSet
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hred : ∀ G : E → ℝ, (∀ y ∈ ch.U, y ∉ K → G y = 0) →
      ∫ y in ch.U, G y ∂μ = ∫ y in K, G y ∂μ := fun G hG =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hKU fun y hy => hG y hy.1 hy.2
  have hfun : (fun τ => ∫ y in ch.U, χ (ch.φ y) * ‖cofG b ((fun p => F (τ, p)) ∘ ch.φ) y‖ ∂μ) =
      fun τ => ∫ y in K, χ (ch.φ y) * ‖gF F ch b τ y‖ ∂μ := by
    funext τ
    rw [hred _ fun y hy hyK => by rw [hK0 y hy hyK, zero_mul]]
    refine setIntegral_congr_fun hKm fun y hy => ?_
    show χ (ch.φ y) * ‖cofG b ((fun p => F (τ, p)) ∘ ch.φ) y‖ = χ (ch.φ y) * ‖gF F ch b τ y‖
    rw [cofG_family b hF τ (hKU hy)]
    rfl
  obtain ⟨hGc, hrank⟩ := sublevel_hyps_gF b hF hF0 hN hKU
  obtain ⟨δ, hδ, hnull⟩ := uniform_sublevel_null μ hKc hGc hV hrank
  have hw : ContinuousOn (fun y => χ (ch.φ y)) K :=
    (hχ.comp_continuousOn ch.contDiff.continuousOn).mono hKU
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with τ₀ hτ₀
  rw [hfun, hred _ fun y hy hyK => by rw [hK0 y hy hyK, zero_mul]]
  have hτ : ‖τ₀‖ < δ := by simpa [Real.dist_eq] using hτ₀
  exact (family_gF b hF hKU).hasDerivAt_integral_norm hKc hw (fun y _ => hχ0 _) (hnull τ₀ hτ)

/-- **One chart, second derivative at `0`** (`n ≥ 2`): the derivative density of the nonlinear
family is differentiable at `0`, with derivative density
`pdens2 (W) + pdensDeriv (A)` (the second variation density along `Id + sW` plus the first
variation density along `Id + sA`). -/
theorem chart_hasDerivAt_deriv (hn : 2 ≤ finrank ℂ V) (hF : ContDiff ℝ ∞ F)
    (hF0 : ∀ p, F (0, p) = p) {N : V × ℝ → V × ℝ} (hN : ChartNormal ch N) {χ : V × ℝ → ℝ}
    (hχ : Continuous χ) {K : Set E} (hKc : IsCompact K) (hKU : K ⊆ ch.U)
    (hK0 : ∀ y ∈ ch.U, y ∉ K → χ (ch.φ y) = 0) :
    HasDerivAt (fun τ => ∫ y in ch.U, χ (ch.φ y) * ParamNorm.pd (gF F ch b) (gF1 F ch b) τ y
        ∂b.addHaar)
      (∫ y in ch.U, χ (ch.φ y) * (pdens2 ch (velF F) b 0 y + pdensDeriv ch (accF F) b 0 y)
        ∂b.addHaar) 0 := by
  set μ := b.addHaar
  have hU : MeasurableSet ch.U := ch.isOpen.measurableSet
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hred : ∀ G : E → ℝ, (∀ y ∈ ch.U, y ∉ K → G y = 0) →
      ∫ y in ch.U, G y ∂μ = ∫ y in K, G y ∂μ := fun G hG =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hKU fun y hy => hG y hy.1 hy.2
  have hfun : (fun τ => ∫ y in ch.U, χ (ch.φ y) * ParamNorm.pd (gF F ch b) (gF1 F ch b) τ y ∂μ) =
      fun τ => ∫ y in K, χ (ch.φ y) * ParamNorm.pd (gF F ch b) (gF1 F ch b) τ y ∂μ := by
    funext τ
    exact hred _ fun y hy hyK => by rw [hK0 y hy hyK, zero_mul]
  rw [hfun, hred _ fun y hy hyK => by rw [hK0 y hy hyK, zero_mul]]
  have hrhs : ∫ y in K, χ (ch.φ y) * (pdens2 ch (velF F) b 0 y + pdensDeriv ch (accF F) b 0 y) ∂μ =
      ∫ y in K, χ (ch.φ y) * ParamNorm.p2 (gF F ch b) (gF1 F ch b) (gF2 F ch b) 0 y ∂μ :=
    setIntegral_congr_fun hKm fun y hy => by rw [p2_zero_eq b hF hF0 (hKU hy)]
  rw [hrhs]
  obtain ⟨hGc, hrank⟩ := sublevel_hyps_gF b hF hF0 hN hKU
  obtain ⟨δ, hδ, hnull⟩ := uniform_sublevel_null μ hKc hGc (by omega) hrank
  obtain ⟨δ', hδ', r₀, hr₀, C, hC, hb⟩ := uniform_sublevel μ hKc hGc hrank
  have hb0 : ∀ r, 0 < r → r < r₀ →
      μ (K ∩ {y | ‖gF F ch b 0 y‖ < r}) ≤ C * ENNReal.ofReal (r ^ finrank ℂ V) :=
    fun r hr hrr => hb 0 (by simpa using hδ') r hr hrr
  have hinv : IntegrableOn (fun y => ‖gF F ch b 0 y‖⁻¹) K μ := by
    have h := integrableOn_inv_norm_gdens hn hN b (W := 0) contDiff_const hKc hKU
    refine h.congr_fun (fun y hy => ?_) hKm
    show ‖gdens ch 0 b 0 y‖⁻¹ = ‖gF F ch b 0 y‖⁻¹
    rw [gdens_zero_eq (W := (0 : V × ℝ → V × ℝ)) b
      (show Differentiable ℝ (0 : V × ℝ → V × ℝ) from differentiable_const _) (hKU hy),
      gF_zero b hF hF0 y]
  have hw : ContinuousOn (fun y => χ (ch.φ y)) K :=
    (hχ.comp_continuousOn ch.contDiff.continuousOn).mono hKU
  exact (family_gF b hF hKU).hasDerivAt_integral_pd hKc hw (hnull 0 (by simpa using hδ)) hn hr₀ hC
    hb0 hinv

end Chart

end NL

end PansuC2
