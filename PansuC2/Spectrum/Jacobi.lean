/-
T6 step S4 of `PLAN.md`, part a: **the Jacobi operator on test functions and the form identity**.

* `testSub n`: the test functions (`JacobiSpectrum.IsTest`) form a submodule; `Tst n` is the type.
* `Lop n φ = −∂_u²φ + 2n tan u ∂_uφ + sec²u (−Δ_b φ − (2n−2) φ)`, the classical Jacobi expression
  `−cos^{−2n}(cos^{2n}φ_u)_u + cos^{−2}u (−Δ_b φ − (2n−2)φ)` (CKL-JS (3.6)), with the sub-Laplacian of
  the slices written through rotation derivatives of `φ` on `ℝ × ℂⁿ` (`AopR`, `Aop_slice`);
  `continuous_Lop`: it is continuous (it vanishes near `|u| = π/2`).
* `jT n`, `AT n : Tst n →ₗ[ℝ] X n`: `j φ = [φ]`, `A φ = [L φ]`.
* `inner_jT_AT`: `⟪j ψ, A φ⟫ = Q(ψ, φ)` (`Qbil`: `∫_I ∫_S cos^{2n} ψ_u φ_u + cos^{2n−2}(ψ (−Δ_b φ)
  − (2n−2) ψ φ)`; integration by parts in `u`, Fubini on `Xmeas`); `Qbil_comm`: `Q` is symmetric
  (`integral_Aop_symm`).
* `gradbNorm_eq`: `JacobiSpectrum.gradbNorm φ (u, ζ) = |CR.horGrad φ(u, ·)(ζ)|` on the sphere, and
  `sint_horGrad_sq`: `∫_S |∇_bφ|² = ∫_S φ (−Δ_b φ)` (`integral_crE_eq`, `crE_real_eq`);
  `jacobiForm_eq_inner`: **`JacobiSpectrum.jacobiForm n φ = ⟪j φ, A φ⟫`**.
-/
module

public import PansuC2.Spectrum.Product
public import PansuC2.T2.Slice

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped InnerProductSpace ContDiff

noncomputable section

namespace PansuC2.Spectrum

/-! ### Test functions -/

/-- Lebesgue measure on `ℂⁿ` (the one underlying `JacobiSpectrum.sphereMeasure`). -/
def volV (n : ℕ) : Measure (JacobiSpectrum.V n) := volume

instance (n : ℕ) : (volV n).IsAddHaarMeasure := by unfold volV; infer_instance

theorem IsTest.zero_of_lt {n : ℕ} {φ : ℝ × JacobiSpectrum.V n → ℝ} {a : ℝ}
    (h : ∀ u ζ, a ≤ |u| → φ (u, ζ) = 0) {p : ℝ × JacobiSpectrum.V n} (hp : a < |p.1|) :
    φ p = 0 := h p.1 p.2 hp.le

/-- The test functions form a submodule. -/
def testSub (n : ℕ) : Submodule ℝ (ℝ × JacobiSpectrum.V n → ℝ) where
  carrier := {φ | JacobiSpectrum.IsTest φ}
  add_mem' := by
    rintro φ ψ ⟨hφ, a, ha, hφa⟩ ⟨hψ, b, hb, hψb⟩
    refine ⟨hφ.add hψ, max a b, max_lt ha hb, fun u ζ h => ?_⟩
    simp [hφa u ζ (le_trans (le_max_left _ _) h), hψb u ζ (le_trans (le_max_right _ _) h)]
  zero_mem' := ⟨contDiff_const, 0, by positivity, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro c φ ⟨hφ, a, ha, hφa⟩
    exact ⟨contDiff_const.smul hφ, a, ha, fun u ζ h => by simp [hφa u ζ h]⟩

/-- The test-function type `T`. -/
abbrev Tst (n : ℕ) : Type := testSub n

end PansuC2.Spectrum

namespace PansuC2.Spectrum

open PansuC2.CR PansuC2.Sphere

attribute [local instance] InnerProductSpace.complexToReal

variable {n : ℕ}

lemma sphereMeasure_eq (n : ℕ) : JacobiSpectrum.sphereMeasure n = (volV n).toSphere := rfl

/-! ### Rotation derivatives of functions of `(u, x)` -/

/-- `R_M g (u, x) = ∂_x g (u, x) (M x)`. -/
def Rj (M : JacobiSpectrum.V n →L[ℝ] JacobiSpectrum.V n) (g : ℝ × JacobiSpectrum.V n → ℝ)
    (p : ℝ × JacobiSpectrum.V n) : ℝ :=
  fderiv ℝ g p (0, M p.2)

lemma contDiff_Rj (M : JacobiSpectrum.V n →L[ℝ] JacobiSpectrum.V n)
    {g : ℝ × JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (Rj M g) := by
  unfold Rj
  exact (hg.fderiv_right (by simp)).clm_apply (contDiff_const.prodMk (M.contDiff.comp contDiff_snd))

lemma hasFDerivAt_slice' {g : ℝ × JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g) (u : ℝ)
    (x : JacobiSpectrum.V n) :
    HasFDerivAt (fun y => g (u, y))
      ((fderiv ℝ g (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ (JacobiSpectrum.V n))) x := by
  have h1 : HasFDerivAt g (fderiv ℝ g (u, x)) ((fun w : JacobiSpectrum.V n => (u, w)) x) :=
    (hg.differentiable (by simp) _).hasFDerivAt
  exact h1.comp x ((hasFDerivAt_const u x).prodMk (hasFDerivAt_id x))

/-- `L_M (g(u, ·)) = (R_M g)(u, ·)`. -/
lemma rot_slice (M : JacobiSpectrum.V n →L[ℝ] JacobiSpectrum.V n)
    {g : ℝ × JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g) (u : ℝ) :
    rot M (fun y => (g (u, y) : ℂ)) = fun y => ((Rj M g (u, y) : ℝ) : ℂ) := by
  funext x
  rw [rot_ofReal ((hasFDerivAt_slice' hg u x).differentiableAt) M,
    (hasFDerivAt_slice' hg u x).fderiv]
  rfl

/-- The real sub-Laplacian on `(u, x)`: `−½ Σ R_{ab}² g + R_J² g`. -/
def AopR (g : ℝ × JacobiSpectrum.V n → ℝ) (p : ℝ × JacobiSpectrum.V n) : ℝ :=
  -((1 / 2 : ℝ) * ∑ a, ∑ b, Rj (Mab a b) (Rj (Mab a b) g) p) + Rj Jr (Rj Jr g) p

lemma contDiff_AopR {g : ℝ × JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (AopR g) := by
  unfold AopR
  exact (contDiff_const.mul (ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
    contDiff_Rj _ (contDiff_Rj _ hg))).neg.add (contDiff_Rj _ (contDiff_Rj _ hg))

/-- `−Δ_b (g(u, ·)) = (AopR g)(u, ·)`. -/
theorem Aop_slice {g : ℝ × JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g) (u : ℝ)
    (x : JacobiSpectrum.V n) :
    Aop (fun y => (g (u, y) : ℂ)) x = ((AopR g (u, x) : ℝ) : ℂ) := by
  simp only [Aop, RC, rot_slice _ hg u, rot_slice _ (contDiff_Rj _ hg) u, AopR]
  push_cast
  ring


/-! ### The classical Jacobi operator -/

lemma contDiff_du {g : ℝ × JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (JacobiSpectrum.du g) := by
  unfold JacobiSpectrum.du
  exact (hg.fderiv_right (by simp)).clm_apply contDiff_const

/-- The Jacobi operator `L φ = −cos^{−2n}(cos^{2n} φ_u)_u + cos^{−2}(−Δ_b φ − (2n−2) φ)`
(`= −φ_uu + 2n tan u φ_u + sec²u (−Δ_b φ − (2n−2) φ)`). -/
def Lop (n : ℕ) (φ : ℝ × JacobiSpectrum.V n → ℝ) (p : ℝ × JacobiSpectrum.V n) : ℝ :=
  -JacobiSpectrum.du (JacobiSpectrum.du φ) p + 2 * n * (sin p.1 / cos p.1) * JacobiSpectrum.du φ p +
    (AopR φ p - (2 * n - 2) * φ p) / cos p.1 ^ 2

/-- Functions vanishing for `|u| > a`. -/
def VanOut (a : ℝ) (g : ℝ × JacobiSpectrum.V n → ℝ) : Prop := ∀ p, a < |p.1| → g p = 0

lemma VanOut.eventually {a : ℝ} {g : ℝ × JacobiSpectrum.V n → ℝ} (hg : VanOut a g)
    {p : ℝ × JacobiSpectrum.V n} (hp : a < |p.1|) : g =ᶠ[𝓝 p] 0 := by
  have hopen : IsOpen {q : ℝ × JacobiSpectrum.V n | a < |q.1|} :=
    isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
  filter_upwards [hopen.mem_nhds hp] with q hq using hg q hq

lemma VanOut.fderivAp {a : ℝ} {g : ℝ × JacobiSpectrum.V n → ℝ} (hg : VanOut a g)
    (v : ℝ × JacobiSpectrum.V n) : VanOut a (fun p => fderiv ℝ g p v) := by
  intro p hp
  show fderiv ℝ g p v = 0
  rw [(hg.eventually hp).fderiv_eq]
  simp

lemma VanOut.duF {a : ℝ} {g : ℝ × JacobiSpectrum.V n → ℝ} (hg : VanOut a g) :
    VanOut a (JacobiSpectrum.du g) := hg.fderivAp (1, 0)

lemma VanOut.RjF {a : ℝ} {g : ℝ × JacobiSpectrum.V n → ℝ} (hg : VanOut a g)
    (M : JacobiSpectrum.V n →L[ℝ] JacobiSpectrum.V n) : VanOut a (Rj M g) := by
  intro p hp
  unfold Rj
  rw [(hg.eventually hp).fderiv_eq]
  simp

lemma VanOut.AopRF {a : ℝ} {g : ℝ × JacobiSpectrum.V n → ℝ} (hg : VanOut a g) :
    VanOut a (AopR g) := by
  intro p hp
  simp [AopR, (hg.RjF _).RjF _ p hp]

lemma VanOut.LopF {a : ℝ} {g : ℝ × JacobiSpectrum.V n → ℝ} (hg : VanOut a g) :
    VanOut a (Lop n g) := by
  intro p hp
  simp [Lop, hg.duF.duF p hp, hg.duF p hp, hg.AopRF p hp, hg p hp]

lemma _root_.JacobiSpectrum.IsTest.vanOut {φ : ℝ × JacobiSpectrum.V n → ℝ} (hφ : JacobiSpectrum.IsTest φ) :
    ∃ a < π / 2, VanOut a φ := by
  obtain ⟨-, a, ha, h⟩ := hφ
  exact ⟨a, ha, fun p hp => h p.1 p.2 hp.le⟩

/-- `L φ` is continuous for test functions (it vanishes near `|u| = π/2`). -/
theorem continuous_Lop {φ : ℝ × JacobiSpectrum.V n → ℝ} (hφ : JacobiSpectrum.IsTest φ) :
    Continuous (Lop n φ) := by
  obtain ⟨a, ha, hva⟩ := hφ.vanOut
  rw [continuous_iff_continuousAt]
  intro p
  rcases lt_or_ge a |p.1| with h | h
  · exact (continuousAt_const (y := (0 : ℝ))).congr (hva.LopF.eventually h).symm
  · have hc : cos p.1 ≠ 0 := (cos_pos_of_mem_Ioo ⟨by
      have := neg_abs_le p.1; linarith, by have := le_abs_self p.1; linarith⟩).ne'
    have hs := hφ.1
    unfold Lop
    refine ((((contDiff_du (contDiff_du hs)).continuous.continuousAt).neg).add ?_).add ?_
    · exact (continuousAt_const.mul ((continuous_sin.comp continuous_fst).continuousAt.div
        (continuous_cos.comp continuous_fst).continuousAt hc)).mul
        (contDiff_du hs).continuous.continuousAt
    · exact (((contDiff_AopR hs).continuous.continuousAt).sub
        (continuousAt_const.mul hs.continuous.continuousAt)).div
        ((continuous_cos.comp continuous_fst).continuousAt.pow 2) (pow_ne_zero 2 hc)


/-! ### Linearity -/

lemma fderivAp_add {g h : ℝ × JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (v : ℝ × JacobiSpectrum.V n) :
    (fun p => fderiv ℝ (g + h) p v) = (fun p => fderiv ℝ g p v) + (fun p => fderiv ℝ h p v) := by
  funext p
  rw [fderiv_add (hg.differentiable (by simp) p) (hh.differentiable (by simp) p)]
  rfl

lemma fderivAp_smul (c : ℝ) {g : ℝ × JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g)
    (v : ℝ × JacobiSpectrum.V n) :
    (fun p => fderiv ℝ (c • g) p v) = c • (fun p => fderiv ℝ g p v) := by
  funext p
  rw [fderiv_const_smul (hg.differentiable (by simp) p)]
  rfl

lemma du_add {g h : ℝ × JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    JacobiSpectrum.du (g + h) = JacobiSpectrum.du g + JacobiSpectrum.du h :=
  fderivAp_add hg hh (1, 0)

lemma du_smul (c : ℝ) {g : ℝ × JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g) :
    JacobiSpectrum.du (c • g) = c • JacobiSpectrum.du g :=
  fderivAp_smul c hg (1, 0)

lemma Rj_add (M : JacobiSpectrum.V n →L[ℝ] JacobiSpectrum.V n) {g h : ℝ × JacobiSpectrum.V n → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) : Rj M (g + h) = Rj M g + Rj M h := by
  funext p
  simp only [Rj, Pi.add_apply]
  rw [fderiv_add (hg.differentiable (by simp) p) (hh.differentiable (by simp) p)]
  rfl

lemma Rj_smul (M : JacobiSpectrum.V n →L[ℝ] JacobiSpectrum.V n) (c : ℝ)
    {g : ℝ × JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g) : Rj M (c • g) = c • Rj M g := by
  funext p
  simp only [Rj, Pi.smul_apply]
  rw [fderiv_const_smul (hg.differentiable (by simp) p)]
  rfl

lemma AopR_add {g h : ℝ × JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    AopR (g + h) = AopR g + AopR h := by
  funext p
  simp only [AopR, Rj_add _ hg hh, Rj_add _ (contDiff_Rj _ hg) (contDiff_Rj _ hh), Pi.add_apply,
    Finset.sum_add_distrib]
  ring

lemma AopR_smul (c : ℝ) {g : ℝ × JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g) :
    AopR (c • g) = c • AopR g := by
  funext p
  simp only [AopR, Rj_smul _ c hg, Rj_smul _ c (contDiff_Rj _ hg), Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  ring

lemma Lop_add {g h : ℝ × JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    Lop n (g + h) = Lop n g + Lop n h := by
  funext p
  simp only [Lop, du_add hg hh, du_add (contDiff_du hg) (contDiff_du hh), AopR_add hg hh,
    Pi.add_apply]
  ring

lemma Lop_smul (c : ℝ) {g : ℝ × JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g) :
    Lop n (c • g) = c • Lop n g := by
  funext p
  simp only [Lop, du_smul c hg, du_smul c (contDiff_du hg), AopR_smul c hg, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma jX_congr {f g : ℝ × JacobiSpectrum.V n → ℝ} (h : f = g) (hf : Continuous f)
    (hg : Continuous g) : jX f hf = jX g hg := by
  subst h; rfl

lemma jX_add {f g : ℝ × JacobiSpectrum.V n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    jX (f + g) (hf.add hg) = jX f hf + jX g hg := by
  refine Lp.ext ?_
  filter_upwards [coeFn_jX (f + g) (hf.add hg), Lp.coeFn_add (jX f hf) (jX g hg), coeFn_jX f hf,
    coeFn_jX g hg] with p h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]

lemma jX_smul (c : ℝ) {f : ℝ × JacobiSpectrum.V n → ℝ} (hf : Continuous f) :
    jX (c • f) (hf.const_smul c) = c • jX f hf := by
  refine Lp.ext ?_
  filter_upwards [coeFn_jX (c • f) (hf.const_smul c), Lp.coeFn_smul c (jX f hf),
    coeFn_jX f hf] with p h1 h2 h3
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3]

lemma Tst.contDiff (φ : Tst n) : ContDiff ℝ ∞ (φ : ℝ × JacobiSpectrum.V n → ℝ) := φ.2.1

/-- The embedding `j : T → X`. -/
def jT (n : ℕ) : Tst n →ₗ[ℝ] X n where
  toFun φ := jX φ.1 φ.2.1.continuous
  map_add' _ _ := jX_add _ _
  map_smul' c _ := jX_smul c _

/-- The Jacobi operator `A : T → X`, `A φ = [L φ]`. -/
def AT (n : ℕ) : Tst n →ₗ[ℝ] X n where
  toFun φ := jX (Lop n φ.1) (continuous_Lop φ.2)
  map_add' φ ψ := by
    rw [← jX_add]
    exact jX_congr (Lop_add φ.2.1 ψ.2.1) _ _
  map_smul' c φ := by
    rw [RingHom.id_apply, ← jX_smul]
    exact jX_congr (Lop_smul c φ.2.1) _ _

lemma jT_apply (φ : Tst n) : jT n φ = jX φ.1 φ.2.1.continuous := rfl
lemma AT_apply (φ : Tst n) : AT n φ = jX (Lop n φ.1) (continuous_Lop φ.2) := rfl


/-! ### Integration on `I × S` -/

lemma exists_bound_of_van {G : ℝ × JacobiSpectrum.Sph n → ℝ} (hG : Continuous G) {a : ℝ}
    (hva : ∀ p : ℝ × JacobiSpectrum.Sph n, a < |p.1| → G p = 0) : ∃ C, ∀ p, ‖G p‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -a) (b := a)).prod
    (isCompact_univ (X := JacobiSpectrum.Sph n))).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨max C 0, fun p => ?_⟩
  rcases le_or_gt |p.1| a with h | h
  · exact (hC p ⟨abs_le.1 h, mem_univ _⟩).trans (le_max_left _ _)
  · rw [hva p h, norm_zero]; exact le_max_right _ _

/-- Fubini on `X`: `∫ G dX = ∫_I cos^{2n}u ∫_S G(u, ·) dω du`. -/
theorem integral_Xmeas {G : ℝ × JacobiSpectrum.Sph n → ℝ} (hG : Continuous G) {a : ℝ}
    (hva : ∀ p : ℝ × JacobiSpectrum.Sph n, a < |p.1| → G p = 0) :
    ∫ p, G p ∂Xmeas n = ∫ u in Ioo (-(π / 2)) (π / 2),
      cos u ^ (2 * n) * ∫ ζ, G (u, ζ) ∂JacobiSpectrum.sphereMeasure n := by
  obtain ⟨C, hC⟩ := exists_bound_of_van hG hva
  have hint : Integrable G (Xmeas n) :=
    Integrable.of_bound hG.aestronglyMeasurable C (Eventually.of_forall hC)
  rw [Xmeas, integral_prod _ hint, radMeasure,
    show (fun u : ℝ => ENNReal.ofReal (cos u ^ (2 * n))) =
      fun u => (((cos u ^ (2 * n)).toNNReal : NNReal) : ENNReal) from rfl,
    integral_withDensity_eq_integral_smul (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (cos_pow_two_mul_nonneg n u), smul_eq_mul]

/-- Fubini on `JacobiSpectrum.μ n`. -/
theorem integral_μ {G : ℝ × JacobiSpectrum.Sph n → ℝ} (hG : Continuous G) {a : ℝ}
    (hva : ∀ p : ℝ × JacobiSpectrum.Sph n, a < |p.1| → G p = 0) :
    ∫ p, G p ∂JacobiSpectrum.μ n = ∫ u in Ioo (-(π / 2)) (π / 2),
      ∫ ζ, G (u, ζ) ∂JacobiSpectrum.sphereMeasure n := by
  obtain ⟨C, hC⟩ := exists_bound_of_van hG hva
  have : IsFiniteMeasure (JacobiSpectrum.μ n) := by
    unfold JacobiSpectrum.μ JacobiSpectrum.I
    infer_instance
  have hint : Integrable G (JacobiSpectrum.μ n) :=
    Integrable.of_bound hG.aestronglyMeasurable C (Eventually.of_forall hC)
  rw [JacobiSpectrum.μ, integral_prod _ hint]
  rfl

lemma setIntegral_I_eq {G : ℝ → ℝ} {a b : ℝ} (hva : ∀ u, a < |u| → G u = 0) (ha : 0 ≤ a)
    (hab : a < b) (hb : b < π / 2) : ∫ u in Ioo (-(π / 2)) (π / 2), G u = ∫ u in (-b)..b, G u := by
  rw [intervalIntegral.integral_of_le (by linarith), setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · intro u hu
    refine hva u ?_
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hu
    rcases hu with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  · intro u hu
    refine hva u ?_
    simp only [mem_Ioo, not_and_or, not_lt] at hu
    rcases hu with h | h
    · rw [abs_of_nonpos (by linarith [pi_pos])]; linarith
    · rw [abs_of_pos (by linarith [pi_pos])]; linarith

lemma integral_deriv_eq_zero {H D : ℝ → ℝ} {b : ℝ}
    (hH : ∀ u, HasDerivAt H (D u) u) (hD : Continuous D) (h1 : H b = 0) (h2 : H (-b) = 0) :
    ∫ u in (-b)..b, D u = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hH u)
    (hD.intervalIntegrable _ _), h1, h2, sub_zero]

lemma integrableOn_I {G : ℝ → ℝ} (hG : Continuous G) :
    IntegrableOn G (Ioo (-(π / 2)) (π / 2)) :=
  (hG.integrableOn_Icc (a := -(π / 2)) (b := π / 2)).mono_set Ioo_subset_Icc_self

/-! ### Sphere integrals -/

lemma integrable_sint {G : ℝ × JacobiSpectrum.V n → ℝ} (hG : Continuous G) (u : ℝ) :
    Integrable (fun ζ : JacobiSpectrum.Sph n => G (u, ζ)) (JacobiSpectrum.sphereMeasure n) := by
  rw [sphereMeasure_eq]
  exact Slice.integrable_sphere (volV n) (hG.comp (continuous_const.prodMk continuous_subtype_val))

lemma continuous_sint {G : ℝ × JacobiSpectrum.V n → ℝ} (hG : Continuous G) :
    Continuous fun u => ∫ ζ, G (u, ζ) ∂JacobiSpectrum.sphereMeasure n := by
  rw [sphereMeasure_eq]
  exact Slice.continuous_sphere_integral (volV n) (F := fun u x => G (u, x)) hG

lemma hasDerivAt_sint {G : ℝ × JacobiSpectrum.V n → ℝ} (hG : ContDiff ℝ ∞ G) (u : ℝ) :
    HasDerivAt (fun u => ∫ ζ, G (u, ζ) ∂JacobiSpectrum.sphereMeasure n)
      (∫ ζ, JacobiSpectrum.du G (u, ζ) ∂JacobiSpectrum.sphereMeasure n) u := by
  rw [sphereMeasure_eq]
  have h1 : ContDiff ℝ 1 (Function.uncurry fun u x => G (u, x)) := hG.of_le (by simp)
  have h := Slice.hasDerivAt_sphere_integral (volV n) h1 u
  convert h using 2
  funext ζ
  rw [Slice.dU_eq h1]
  rfl

lemma du_mul {g h : ℝ × JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (p : ℝ × JacobiSpectrum.V n) :
    JacobiSpectrum.du (fun q => g q * h q) p =
      JacobiSpectrum.du g p * h p + g p * JacobiSpectrum.du h p := by
  unfold JacobiSpectrum.du
  rw [fderiv_fun_mul (hg.differentiable (by simp) p) (hh.differentiable (by simp) p)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring


/-! ### The bilinear Jacobi form and `⟪j ψ, A φ⟫` -/

/-- The sphere integral of the polarized Jacobi density at `u`:
`∫_S cos^{2n}u ψ_u φ_u + cos^{2n−2}u (ψ (−Δ_b φ) − (2n−2) ψ φ) dω`. -/
def Qdens (n : ℕ) (ψ φ : ℝ × JacobiSpectrum.V n → ℝ) (u : ℝ) : ℝ :=
  ∫ ζ, (cos u ^ (2 * n) * (JacobiSpectrum.du ψ (u, ζ) * JacobiSpectrum.du φ (u, ζ)) +
    cos u ^ (2 * n - 2) * (ψ (u, ζ) * AopR φ (u, ζ) - (2 * n - 2) * (ψ (u, ζ) * φ (u, ζ))))
    ∂JacobiSpectrum.sphereMeasure n

/-- **The polarized Jacobi form** `Q(ψ, φ) = ∫_I ∫_S cos^{2n} ψ_u φ_u + cos^{2n−2}(ψ (−Δ_b φ)
− (2n−2) ψ φ) dω du`. -/
def Qbil (n : ℕ) (ψ φ : ℝ × JacobiSpectrum.V n → ℝ) : ℝ :=
  ∫ u in Ioo (-(π / 2)) (π / 2), Qdens n ψ φ u

lemma continuous_Qdens {ψ φ : ℝ × JacobiSpectrum.V n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hφ : ContDiff ℝ ∞ φ) : Continuous (Qdens n ψ φ) := by
  unfold Qdens
  refine continuous_sint (G := fun p => cos p.1 ^ (2 * n) * (JacobiSpectrum.du ψ p *
    JacobiSpectrum.du φ p) + cos p.1 ^ (2 * n - 2) * (ψ p * AopR φ p - (2 * n - 2) * (ψ p * φ p)))
    ?_
  have hc : Continuous fun p : ℝ × JacobiSpectrum.V n => cos p.1 := continuous_cos.comp continuous_fst
  exact ((hc.pow _).mul ((contDiff_du hψ).continuous.mul (contDiff_du hφ).continuous)).add
    ((hc.pow _).mul ((hψ.continuous.mul (contDiff_AopR hφ).continuous).sub
      (continuous_const.mul (hψ.continuous.mul hφ.continuous))))

/-- **`⟪j ψ, A φ⟫ = Q(ψ, φ)`** for test functions (`n ≥ 1`): integration by parts in `u`. -/
theorem inner_jT_AT (hn : 1 ≤ n) (ψ φ : Tst n) :
    ⟪jT n ψ, AT n φ⟫_ℝ = Qbil n ψ φ := by
  obtain ⟨aψ, haψ, hvψ⟩ := ψ.2.vanOut
  obtain ⟨aφ, haφ, hvφ⟩ := φ.2.vanOut
  set a := max (max aψ aφ) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have haπ : a < π / 2 := max_lt (max_lt haψ haφ) (by positivity)
  have hvψ' : VanOut a (ψ : ℝ × JacobiSpectrum.V n → ℝ) := fun p hp =>
    hvψ p (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hp)
  have hvφ' : VanOut a (φ : ℝ × JacobiSpectrum.V n → ℝ) := fun p hp =>
    hvφ p (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hp)
  set b := (a + π / 2) / 2
  have hab : a < b := by simp only [b]; linarith
  have hbπ : b < π / 2 := by simp only [b]; linarith
  have hsψ := ψ.2.1
  have hsφ := φ.2.1
  set f : ℝ × JacobiSpectrum.V n → ℝ := (ψ : ℝ × JacobiSpectrum.V n → ℝ) with hf
  set g : ℝ × JacobiSpectrum.V n → ℝ := (φ : ℝ × JacobiSpectrum.V n → ℝ) with hg
  -- the integrand of `⟪j ψ, A φ⟫`
  have hL := continuous_Lop (n := n) φ.2
  have hcont1 : Continuous fun p : ℝ × JacobiSpectrum.V n => f p * Lop n g p :=
    hsψ.continuous.mul hL
  set S1 : ℝ → ℝ := fun u => ∫ ζ, f (u, ζ) * Lop n g (u, ζ) ∂JacobiSpectrum.sphereMeasure n
  have hinner : ⟪jT n ψ, AT n φ⟫_ℝ =
      ∫ u in Ioo (-(π / 2)) (π / 2), cos u ^ (2 * n) * S1 u := by
    rw [jT_apply, AT_apply, L2.inner_def]
    rw [← integral_Xmeas (G := fun p : ℝ × JacobiSpectrum.Sph n => f (p.1, p.2) *
      Lop n g (p.1, p.2)) (hcont1.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))) (a := a)
      (fun p hp => by simp [hvψ' (p.1, p.2) hp])]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_jX _ hsψ.continuous, coeFn_jX _ (continuous_Lop φ.2)] with p h1 h2
    rw [h1, h2, real_inner_apply]
  -- `K(u) = ∫_S ψ ∂_uφ` and its derivative
  have hfdg : ContDiff ℝ ∞ fun p => f p * JacobiSpectrum.du g p := hsψ.mul (contDiff_du hsφ)
  set K : ℝ → ℝ := fun u => ∫ ζ, f (u, ζ) * JacobiSpectrum.du g (u, ζ)
    ∂JacobiSpectrum.sphereMeasure n
  set K' : ℝ → ℝ := fun u => ∫ ζ, JacobiSpectrum.du (fun p => f p * JacobiSpectrum.du g p) (u, ζ)
    ∂JacobiSpectrum.sphereMeasure n
  have hK : ∀ u, HasDerivAt K (K' u) u := fun u => hasDerivAt_sint hfdg u
  set D : ℝ → ℝ := fun u => (↑(2 * n) * cos u ^ (2 * n - 1) * -sin u) * K u +
    cos u ^ (2 * n) * K' u
  have hD : ∀ u, HasDerivAt (fun u => cos u ^ (2 * n) * K u) (D u) u := fun u =>
    ((hasDerivAt_cos u).pow (2 * n)).mul (hK u)
  have hDc : Continuous D := by
    have h1 := continuous_sint hfdg.continuous
    have h2 := continuous_sint (contDiff_du hfdg).continuous
    exact ((continuous_const.mul (continuous_cos.pow _)).mul continuous_sin.neg).mul h1 |>.add
      ((continuous_cos.pow _).mul h2)
  have hKb : ∀ u, a < |u| → K u = 0 := fun u hu => by
    simp only [K]
    rw [integral_eq_zero_of_ae (Eventually.of_forall fun ζ => ?_)]
    simp [hvψ' (u, (ζ : JacobiSpectrum.V n)) hu]
  have hK'b : ∀ u, a < |u| → K' u = 0 := fun u hu => by
    simp only [K']
    rw [integral_eq_zero_of_ae (Eventually.of_forall fun ζ => ?_)]
    have : VanOut a fun p => f p * JacobiSpectrum.du g p := fun p hp => by simp [hvψ' p hp]
    simpa using this.duF (u, (ζ : JacobiSpectrum.V n)) hu
  have hDvan : ∀ u, a < |u| → D u = 0 := fun u hu => by simp [D, hKb u hu, hK'b u hu]
  have hD0 : ∫ u in Ioo (-(π / 2)) (π / 2), D u = 0 := by
    rw [setIntegral_I_eq hDvan ha0 hab hbπ]
    refine integral_deriv_eq_zero hD hDc ?_ ?_
    · simp [hKb b (by rw [abs_of_pos (by linarith)]; exact hab)]
    · simp [hKb (-b) (by rw [abs_neg, abs_of_pos (by linarith)]; exact hab)]
  -- the pointwise identity
  have hpt : ∀ u ∈ Ioo (-(π / 2)) (π / 2), cos u ^ (2 * n) * S1 u = Qdens n f g u - D u := by
    intro u hu
    have hc : cos u ≠ 0 := (cos_pos_of_mem_Ioo hu).ne'
    have i1 := integrable_sint hcont1 u
    have i2 := integrable_sint hfdg.continuous u
    have i3 := integrable_sint (contDiff_du hfdg).continuous u
    have e : cos u ^ (2 * n) * S1 u + D u = ∫ ζ, (cos u ^ (2 * n) * (f (u, ζ) * Lop n g (u, ζ)) +
        (↑(2 * n) * cos u ^ (2 * n - 1) * -sin u) * (f (u, ζ) * JacobiSpectrum.du g (u, ζ)) +
        cos u ^ (2 * n) * JacobiSpectrum.du (fun p => f p * JacobiSpectrum.du g p) (u, ζ))
        ∂JacobiSpectrum.sphereMeasure n := by
      rw [integral_add (f := fun ζ : JacobiSpectrum.Sph n =>
          cos u ^ (2 * n) * (f (u, ζ) * Lop n g (u, ζ)) +
          (↑(2 * n) * cos u ^ (2 * n - 1) * -sin u) * (f (u, ζ) * JacobiSpectrum.du g (u, ζ)))
          ((i1.const_mul _).add (i2.const_mul _)) (i3.const_mul _),
        integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
        integral_const_mul]
      simp only [S1, D, K, K']
      ring
    have e2 : ∫ ζ, (cos u ^ (2 * n) * (f (u, ζ) * Lop n g (u, ζ)) +
        (↑(2 * n) * cos u ^ (2 * n - 1) * -sin u) * (f (u, ζ) * JacobiSpectrum.du g (u, ζ)) +
        cos u ^ (2 * n) * JacobiSpectrum.du (fun p => f p * JacobiSpectrum.du g p) (u, ζ))
        ∂JacobiSpectrum.sphereMeasure n = Qdens n f g u := by
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      simp only [du_mul hsψ (contDiff_du hsφ), Lop]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) - 2 = 2 * m by omega]
      push_cast
      field_simp
      ring
    linarith
  rw [hinner, setIntegral_congr_fun measurableSet_Ioo hpt,
    integral_sub (integrableOn_I (continuous_Qdens hsψ hsφ)) (integrableOn_I hDc), hD0, sub_zero]
  rfl


/-! ### The bridge `|∇_bφ| = |CR.horGrad|` -/

lemma mem_ξ_iff {ζ Y : JacobiSpectrum.V n} : Y ∈ JacobiSpectrum.ξ ζ ↔ Y ∈ CR.xi ζ := by
  rw [JacobiSpectrum.ξ, Submodule.restrictScalars_mem,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  constructor
  · intro h
    have h' : inner ℂ Y ζ = 0 := by rw [← inner_conj_symm, h, map_zero]
    constructor
    · rw [real_inner_eq_re_inner ℂ, h']; simp
    · rw [real_inner_eq_re_inner ℂ, inner_smul_right, h']; simp
  · rintro ⟨h1, h2⟩
    rw [real_inner_eq_re_inner ℂ] at h1 h2
    rw [inner_smul_right] at h2
    have : inner ℂ Y ζ = 0 := by
      apply Complex.ext
      · simpa using h1
      · simpa [Complex.mul_re] using h2
    rw [← inner_conj_symm, this, map_zero]

/-- `|∇_bφ|(u, ζ) = |CR.horGrad φ(u, ·)|(ζ)` on the unit sphere. -/
theorem gradbNorm_eq {φ : ℝ × JacobiSpectrum.V n → ℝ} (hφ : ContDiff ℝ ∞ φ) (u : ℝ)
    {ζ : JacobiSpectrum.V n} (hζ : ‖ζ‖ = 1) :
    JacobiSpectrum.gradbNorm φ (u, ζ) = ‖horGrad (fun x => φ (u, x)) ζ‖ := by
  set h := horGrad (fun x => φ (u, x)) ζ
  have hmem : h ∈ JacobiSpectrum.ξ ζ := mem_ξ_iff.2 (horGrad_mem_xi _ hζ)
  have hval : ∀ Y : JacobiSpectrum.ξ ζ,
      ((fderiv ℝ φ (u, ζ)).comp ((ContinuousLinearMap.inr ℝ ℝ (JacobiSpectrum.V n)).comp
        (JacobiSpectrum.ξ ζ).subtypeL)) Y = ⟪h, (Y : JacobiSpectrum.V n)⟫_ℝ := by
    intro Y
    rw [inner_horGrad (mem_ξ_iff.1 Y.2), (hasFDerivAt_slice' hφ u ζ).fderiv]
    rfl
  unfold JacobiSpectrum.gradbNorm
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun Y => ?_
    rw [hval, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (le_of_eq rfl)
  · have := ContinuousLinearMap.le_opNorm ((fderiv ℝ φ (u, ζ)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (JacobiSpectrum.V n)).comp
          (JacobiSpectrum.ξ ζ).subtypeL)) ⟨h, hmem⟩
    have hn : ‖(⟨h, hmem⟩ : JacobiSpectrum.ξ ζ)‖ = ‖h‖ := rfl
    rw [hval, Real.norm_eq_abs, real_inner_self_eq_norm_sq, hn,
      abs_of_nonneg (sq_nonneg _)] at this
    nlinarith [norm_nonneg h, norm_nonneg ((fderiv ℝ φ (u, ζ)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (JacobiSpectrum.V n)).comp
          (JacobiSpectrum.ξ ζ).subtypeL))]

/-! ### Sphere identities -/

/-- `∫_S ψ (−Δ_b φ) = ∫_S (−Δ_b ψ) φ` on each slice. -/
theorem sint_AopR_symm {ψ φ : ℝ × JacobiSpectrum.V n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hφ : ContDiff ℝ ∞ φ) (u : ℝ) :
    ∫ ζ, ψ (u, ζ) * AopR φ (u, ζ) ∂JacobiSpectrum.sphereMeasure n =
      ∫ ζ, φ (u, ζ) * AopR ψ (u, ζ) ∂JacobiSpectrum.sphereMeasure n := by
  have hn : Nontrivial (JacobiSpectrum.V n) ∨ ¬ Nontrivial (JacobiSpectrum.V n) := em _
  rcases hn with hn | hn
  · have hψu : ContDiff ℝ 2 (fun y => (ψ (u, y) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (hψ.comp (contDiff_const.prodMk contDiff_id))).of_le
        (by simp)
    have hφu : ContDiff ℝ 2 (fun y => (φ (u, y) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (hφ.comp (contDiff_const.prodMk contDiff_id))).of_le
        (by simp)
    have h := integral_Aop_symm (volV n) hψu hφu
    simp only [Aop_slice hψ, Aop_slice hφ, Complex.star_def, Complex.conj_ofReal] at h
    rw [sphereMeasure_eq]
    have e1 : ∫ ζ : JacobiSpectrum.Sph n, ψ (u, ζ) * AopR φ (u, ζ) ∂(volV n).toSphere =
        (∫ ζ : JacobiSpectrum.Sph n, ((ψ (u, ζ) * AopR φ (u, ζ) : ℝ) : ℂ) ∂(volV n).toSphere).re := by
      rw [integral_complex_ofReal, Complex.ofReal_re]
    have e2 : ∫ ζ : JacobiSpectrum.Sph n, φ (u, ζ) * AopR ψ (u, ζ) ∂(volV n).toSphere =
        (∫ ζ : JacobiSpectrum.Sph n, ((AopR ψ (u, ζ) * φ (u, ζ) : ℝ) : ℂ) ∂(volV n).toSphere).re := by
      rw [integral_complex_ofReal, Complex.ofReal_re]; congr 1; funext ζ; ring
    rw [e1, e2]
    push_cast
    rw [h]
  · have : Subsingleton (JacobiSpectrum.V n) := not_nontrivial_iff_subsingleton.1 hn
    have hS : IsEmpty (JacobiSpectrum.Sph n) := by
      constructor
      rintro ⟨x, hx⟩
      rw [mem_sphere_zero_iff_norm, Subsingleton.elim x 0, norm_zero] at hx
      exact zero_ne_one hx
    simp [integral_of_isEmpty]


lemma sint_split {A B C : ℝ × JacobiSpectrum.V n → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) (c₁ c₂ c₃ : ℝ) (u : ℝ) :
    ∫ ζ, (c₁ * A (u, ζ) + c₂ * (B (u, ζ) - c₃ * C (u, ζ))) ∂JacobiSpectrum.sphereMeasure n =
      c₁ * (∫ ζ, A (u, ζ) ∂JacobiSpectrum.sphereMeasure n) +
        c₂ * ((∫ ζ, B (u, ζ) ∂JacobiSpectrum.sphereMeasure n) -
          c₃ * ∫ ζ, C (u, ζ) ∂JacobiSpectrum.sphereMeasure n) := by
  have iA := integrable_sint hA u
  have iB := integrable_sint hB u
  have iC := integrable_sint hC u
  rw [integral_add (f := fun ζ : JacobiSpectrum.Sph n => c₁ * A (u, ζ))
      (g := fun ζ => c₂ * (B (u, ζ) - c₃ * C (u, ζ))) (iA.const_mul _)
      ((iB.sub (iC.const_mul _)).const_mul _), integral_const_mul, integral_const_mul,
    integral_sub (f := fun ζ : JacobiSpectrum.Sph n => B (u, ζ))
      (g := fun ζ => c₃ * C (u, ζ)) iB (iC.const_mul _), integral_const_mul]

theorem Qdens_split {ψ φ : ℝ × JacobiSpectrum.V n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ)
    (u : ℝ) : Qdens n ψ φ u =
      cos u ^ (2 * n) * (∫ ζ, JacobiSpectrum.du ψ (u, ζ) * JacobiSpectrum.du φ (u, ζ)
        ∂JacobiSpectrum.sphereMeasure n) +
      cos u ^ (2 * n - 2) * ((∫ ζ, ψ (u, ζ) * AopR φ (u, ζ) ∂JacobiSpectrum.sphereMeasure n) -
        (2 * n - 2) * ∫ ζ, ψ (u, ζ) * φ (u, ζ) ∂JacobiSpectrum.sphereMeasure n) :=
  sint_split (A := fun p => JacobiSpectrum.du ψ p * JacobiSpectrum.du φ p)
    (B := fun p => ψ p * AopR φ p) (C := fun p => ψ p * φ p)
    ((contDiff_du hψ).continuous.mul (contDiff_du hφ).continuous)
    (hψ.continuous.mul (contDiff_AopR hφ).continuous) (hψ.continuous.mul hφ.continuous) _ _ _ u

/-- **`Q` is symmetric**. -/
theorem Qbil_comm {ψ φ : ℝ × JacobiSpectrum.V n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hφ : ContDiff ℝ ∞ φ) : Qbil n ψ φ = Qbil n φ ψ := by
  unfold Qbil
  congr 1
  funext u
  rw [Qdens_split hψ hφ, Qdens_split hφ hψ, sint_AopR_symm hψ hφ]
  simp only [mul_comm (JacobiSpectrum.du ψ _), mul_comm (ψ _) (φ _)]

/-- `∫_S |∇_bφ|² = ∫_S φ (−Δ_b φ)` on each slice (`integral_crE_eq`, `crE_real_eq`). -/
theorem sint_horGrad_sq {φ : ℝ × JacobiSpectrum.V n → ℝ} (hφ : ContDiff ℝ ∞ φ) (u : ℝ) :
    ∫ ζ : JacobiSpectrum.Sph n, ‖horGrad (fun x => φ (u, x)) ζ‖ ^ 2
        ∂JacobiSpectrum.sphereMeasure n =
      ∫ ζ, φ (u, ζ) * AopR φ (u, ζ) ∂JacobiSpectrum.sphereMeasure n := by
  rcases em (Nontrivial (JacobiSpectrum.V n)) with hn | hn
  · have hφu : ContDiff ℝ ∞ (fun y => φ (u, y)) := hφ.comp (contDiff_const.prodMk contDiff_id)
    have hφc : ContDiff ℝ ∞ (fun y => (φ (u, y) : ℂ)) := Complex.ofRealCLM.contDiff.comp hφu
    have h := integral_crE_eq (volV n) (hφc.of_le (by simp)) (hφc.of_le (by simp))
    rw [sphereMeasure_eq]
    have e1 : ∫ ζ : JacobiSpectrum.Sph n, crE (fun y => (φ (u, y) : ℂ)) (fun y => (φ (u, y) : ℂ)) ζ
        ∂(volV n).toSphere = ∫ ζ : JacobiSpectrum.Sph n,
          ((‖horGrad (fun x => φ (u, x)) ζ‖ ^ 2 : ℝ) : ℂ) ∂(volV n).toSphere := by
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      exact crE_real_eq (hφu.differentiable (by simp) _) (by simp)
    rw [e1, integral_complex_ofReal] at h
    simp only [Aop_slice hφ, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  · have : Subsingleton (JacobiSpectrum.V n) := not_nontrivial_iff_subsingleton.1 hn
    have hS : IsEmpty (JacobiSpectrum.Sph n) := by
      constructor
      rintro ⟨x, hx⟩
      rw [mem_sphere_zero_iff_norm, Subsingleton.elim x 0, norm_zero] at hx
      exact zero_ne_one hx
    simp [integral_of_isEmpty]

lemma horGrad_slice_zero {φ : ℝ × JacobiSpectrum.V n → ℝ} {u : ℝ} (h : ∀ x, φ (u, x) = 0)
    (ζ : JacobiSpectrum.V n) : horGrad (fun x => φ (u, x)) ζ = 0 := by
  have e : (fun x => φ (u, x)) = fun _ => 0 := funext h
  simp [e, horGrad, gradient]

/-- **S4a: the Jacobi form is `⟪j φ, A φ⟫`** (`n ≥ 1`). -/
theorem jacobiForm_eq_inner (hn : 1 ≤ n) (φ : Tst n) :
    JacobiSpectrum.jacobiForm n φ = ⟪jT n φ, AT n φ⟫_ℝ := by
  rw [inner_jT_AT hn]
  obtain ⟨a, ha, hva⟩ := φ.2.vanOut
  have hs := φ.2.1
  set f : ℝ × JacobiSpectrum.V n → ℝ := (φ : ℝ × JacobiSpectrum.V n → ℝ) with hf
  set Gf : ℝ × JacobiSpectrum.V n → ℝ := fun q => cos q.1 ^ (2 * n) * JacobiSpectrum.du f q ^ 2 +
    cos q.1 ^ (2 * n - 2) * (‖horGrad (fun x => f (q.1, x)) q.2‖ ^ 2 - (2 * n - 2) * f q ^ 2)
    with hGf
  have hhg : Continuous fun q : ℝ × JacobiSpectrum.V n => horGrad (fun x => f (q.1, x)) q.2 :=
    Slice.continuous_horGrad_slice (φ := fun u x => f (u, x)) (hs.of_le (by simp))
  have hcont : Continuous Gf := by
    have hc : Continuous fun p : ℝ × JacobiSpectrum.V n => cos p.1 := continuous_cos.comp continuous_fst
    exact ((hc.pow _).mul ((contDiff_du hs).continuous.pow 2)).add ((hc.pow _).mul
      ((hhg.norm.pow 2).sub (continuous_const.mul (hs.continuous.pow 2))))
  have hG : Continuous fun p : ℝ × JacobiSpectrum.Sph n => Gf (p.1, p.2) :=
    hcont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hJ : JacobiSpectrum.jacobiForm n f =
      ∫ p : ℝ × JacobiSpectrum.Sph n, Gf (p.1, p.2) ∂JacobiSpectrum.μ n := by
    unfold JacobiSpectrum.jacobiForm
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [hGf]
    rw [gradbNorm_eq hs p.1 (by simp)]
  have hvan : ∀ p : ℝ × JacobiSpectrum.Sph n, a < |p.1| → Gf (p.1, p.2) = 0 := by
    intro p hp
    have h0 : ∀ x, f (p.1, x) = 0 := fun x => hva (p.1, x) hp
    simp only [hGf, horGrad_slice_zero h0, hva.duF (p.1, ↑p.2) hp, hva (p.1, ↑p.2) hp]
    simp
  rw [hJ, integral_μ hG hvan]
  unfold Qbil
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  have e := sint_split (A := fun p => JacobiSpectrum.du f p ^ 2)
    (B := fun q : ℝ × JacobiSpectrum.V n => ‖horGrad (fun x => f (q.1, x)) q.2‖ ^ 2)
    (C := fun p => f p ^ 2) ((contDiff_du hs).continuous.pow 2) (hhg.norm.pow 2)
    (hs.continuous.pow 2) (cos u ^ (2 * n)) (cos u ^ (2 * n - 2)) (2 * n - 2) u
  simp only at e
  simp only [hGf]
  rw [e, Qdens_split hs hs, sint_horGrad_sq hs]
  simp only [sq]

end PansuC2.Spectrum
