/-
T6 step S4 of `PLAN.md`, part b: **the eigen-relation** `⟪b_{q,k}, A φ⟫ = µ_{q,k} ⟪b_{q,k}, j φ⟫`
for the product basis `b = prodBasis` and test functions `φ` (hypothesis `heig` of
`iSup_finrank_eq_encard`).

Proof: with a cut-off `χ` (`= 1` on the `u`-support of `φ`, `0` near `|u| = π/2`; smooth by
`contDiff_cutoff_mul`), `t = χ(u) f_k(u) Y_q(ζ)` is a test function with `⟪b, A φ⟫ = ⟪j t, A φ⟫`.
By `inner_jT_AT` and the symmetry `Qbil_comm`, `⟪j t, A φ⟫ = ⟪j φ, A t⟫`, and `L t = µ t` where
`χ = 1` (`Lop_sep`: `L(g Y) = Y (−g'' + 2n tan g' + (Λ − 2n + 2) sec² g)` on the sphere since
`−Δ_b Y = Λ Y` there, and the radial ODE `prodBasis_radial_ode`).
-/
module

public import PansuC2.Spectrum.Jacobi

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped InnerProductSpace ContDiff

noncomputable section

namespace PansuC2.Spectrum

open PansuC2.CR PansuC2.Sphere

attribute [local instance] InnerProductSpace.complexToReal

variable {n : ℕ}

/-! ### Cut-offs -/

/-- `χ f` is smooth on `ℝ` if `f` is smooth on `I` and `χ` is smooth and vanishes for
`|u| ≥ c`, `c < π/2`. -/
theorem contDiff_cutoff_mul {χ f : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {c : ℝ} (hc : c < π / 2)
    (hχ0 : ∀ u, c ≤ |u| → χ u = 0) (hf : ContDiffOn ℝ ∞ f (Ioo (-(π / 2)) (π / 2))) :
    ContDiff ℝ ∞ (fun u => χ u * f u) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  rcases lt_or_ge |u| (π / 2) with h | h
  · have hu : u ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
    exact hχ.contDiffAt.mul (hf.contDiffAt (isOpen_Ioo.mem_nhds hu))
  · have hopen : IsOpen {v : ℝ | c < |v|} := isOpen_lt continuous_const continuous_abs
    have hev : (fun u => χ u * f u) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds (show c < |u| by linarith)] with v hv
      rw [hχ0 v hv.le, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-! ### Separable functions `g(u) Y(x)` -/

lemma du_sep {g : ℝ → ℝ} {Y : JacobiSpectrum.V n → ℝ} (hg : Differentiable ℝ g)
    (hY : Differentiable ℝ Y) : JacobiSpectrum.du (fun q => g q.1 * Y q.2) =
      fun q => deriv g q.1 * Y q.2 := by
  funext p
  have h1 : HasFDerivAt (fun q : ℝ × JacobiSpectrum.V n => g q.1)
      (deriv g p.1 • ContinuousLinearMap.fst ℝ ℝ (JacobiSpectrum.V n)) p :=
    (hg p.1).hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_fst)
  have h2 : HasFDerivAt (fun q : ℝ × JacobiSpectrum.V n => Y q.2)
      ((fderiv ℝ Y p.2).comp (ContinuousLinearMap.snd ℝ ℝ (JacobiSpectrum.V n))) p :=
    (hY p.2).hasFDerivAt.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : ℝ × JacobiSpectrum.V n => g q.1 * Y q.2) _ p := h1.mul h2
  unfold JacobiSpectrum.du
  rw [h3.fderiv]
  simp [mul_comm]


/-- On the sphere, `−Δ_b (g(u) Y) = g(u) Λ Y` if `−Δ_b Y = Λ Y` there. -/
lemma AopR_sep {g : ℝ → ℝ} {Y : JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g)
    (hY : ContDiff ℝ ∞ Y) {Λ : ℝ} {u : ℝ} {ζ : JacobiSpectrum.V n}
    (hΛ : Aop (fun x => (Y x : ℂ)) ζ = (Λ : ℂ) * Y ζ) :
    AopR (fun q => g q.1 * Y q.2) (u, ζ) = g u * (Λ * Y ζ) := by
  have hs : ContDiff ℝ ∞ (fun q : ℝ × JacobiSpectrum.V n => g q.1 * Y q.2) :=
    (hg.comp contDiff_fst).mul (hY.comp contDiff_snd)
  have h := Aop_slice hs u ζ
  have hYc : ContDiff ℝ 2 (fun x => (Y x : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp hY).of_le (by simp)
  have e : (fun y => ((g (u, y).1 * Y (u, y).2 : ℝ) : ℂ)) = fun y => (g u : ℂ) * (Y y : ℂ) := by
    funext y; push_cast; rfl
  rw [e, Aop_const_mul _ hYc, hΛ] at h
  exact_mod_cast h.symm

/-- `L (g(u) Y) = Y · (−g'' + 2n tan g' + (Λ − 2n + 2) sec² g)` on the sphere. -/
lemma Lop_sep {g : ℝ → ℝ} {Y : JacobiSpectrum.V n → ℝ} (hg : ContDiff ℝ ∞ g)
    (hY : ContDiff ℝ ∞ Y) {Λ : ℝ} {u : ℝ} {ζ : JacobiSpectrum.V n}
    (hΛ : Aop (fun x => (Y x : ℂ)) ζ = (Λ : ℂ) * Y ζ) :
    Lop n (fun q => g q.1 * Y q.2) (u, ζ) = Y ζ * (-deriv (deriv g) u +
      2 * n * (sin u / cos u) * deriv g u + (Λ - (2 * n - 2)) * g u / cos u ^ 2) := by
  have hg1 := (contDiff_infty_iff_deriv.1 hg)
  have hg2 := (contDiff_infty_iff_deriv.1 hg1.2)
  have hYd : Differentiable ℝ Y := hY.differentiable (by simp)
  unfold Lop
  rw [du_sep hg1.1 hYd, du_sep hg2.1 hYd, AopR_sep hg hY hΛ]
  ring


/-! ### The eigen-relation -/

lemma inner_X_eq {F G : X n} {F₀ G₀ : ℝ × JacobiSpectrum.Sph n → ℝ} (hF : F =ᵐ[Xmeas n] F₀)
    (hG : G =ᵐ[Xmeas n] G₀) : ⟪F, G⟫_ℝ = ∫ p, F₀ p * G₀ p ∂Xmeas n := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF, hG] with p h1 h2
  rw [h1, h2, real_inner_apply]

/-- **S4b: the eigen-relation** `⟪b_{q,k}, A φ⟫ = µ_{q,k} ⟪b_{q,k}, j φ⟫` for every basis vector
and every test function (`n ≥ 2`). -/
theorem inner_prodBasis_AT (hn : 2 ≤ n) (qk : AngIndex n × ℕ) (φ : Tst n) :
    ⟪prodBasis hn qk, AT n φ⟫_ℝ = prodEig qk * ⟪prodBasis hn qk, jT n φ⟫_ℝ := by
  obtain ⟨a, ha, hvφ⟩ := φ.2.vanOut
  set a0 := max a 0
  have ha0 : 0 ≤ a0 := le_max_right _ _
  have haa0 : a ≤ a0 := le_max_left _ _
  have ha0π : a0 < π / 2 := max_lt ha (by positivity)
  set r1 := a0 + (π / 2 - a0) / 3
  set r2 := a0 + 2 * (π / 2 - a0) / 3
  have hr1 : 0 < r1 := by simp only [r1]; linarith
  have h01 : a0 < r1 := by simp only [r1]; linarith
  have h12 : r1 < r2 := by simp only [r1, r2]; linarith
  have h2π : r2 < π / 2 := by simp only [r2]; linarith
  let χ : ContDiffBump (0 : ℝ) := ⟨r1, r2, hr1, h12⟩
  have hχ0 : ∀ u, r2 ≤ |u| → χ u = 0 := fun u hu => by
    refine Function.notMem_support.1 ?_
    rw [χ.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
    exact hu
  have hχ1 : ∀ u, |u| ≤ r1 → χ u = 1 := fun u hu => χ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hu)
  set f := radFun n (ϱq qk.1) qk.2
  set Y := angY qk.1
  set g : ℝ → ℝ := fun u => χ u * f u
  have hg : ContDiff ℝ ∞ g := contDiff_cutoff_mul χ.contDiff h2π hχ0 (contDiffOn_radFun _ _ _)
  have hY : ContDiff ℝ ∞ Y := contDiff_angY qk.1
  set t : ℝ × JacobiSpectrum.V n → ℝ := fun q => g q.1 * Y q.2
  have ht : JacobiSpectrum.IsTest t :=
    ⟨(hg.comp contDiff_fst).mul (hY.comp contDiff_snd), r2, h2π, fun u ζ h => by
      simp [t, g, hχ0 u h]⟩
  set tT : Tst n := ⟨t, ht⟩
  set Λ := JacobiSpectrum.bigΛ n qk.1.1.1 qk.1.1.2.1
  -- `L t = µ t` where `χ = 1`
  have hLt : ∀ u (ζ : JacobiSpectrum.V n), |u| < r1 → ‖ζ‖ = 1 →
      Lop n t (u, ζ) = prodEig qk * t (u, ζ) := by
    intro u ζ hu hζ
    have hΛY := Aop_angY (by omega : 1 ≤ n) qk.1 ζ hζ
    rw [Lop_sep hg hY hΛY]
    have huI : u ∈ Ioo (-(π / 2)) (π / 2) :=
      ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
    have hc : cos u ≠ 0 := (cos_pos_of_mem_Ioo huI).ne'
    have hev : g =ᶠ[𝓝 u] f := by
      have hopen : IsOpen {v : ℝ | |v| < r1} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hu] with v hv
      simp only [g, hχ1 v hv.le, one_mul]
    have hd1 : deriv g u = deriv f u := hev.deriv_eq
    have hdev : deriv g =ᶠ[𝓝 u] deriv f := hev.deriv
    have hd2 : deriv (deriv g) u = deriv (deriv f) u := hdev.deriv_eq
    have hg0 : g u = f u := hev.self_of_nhds
    have hg2 := (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hg).2).1
    have hdf : HasDerivAt (deriv f) (deriv (deriv g) u) u :=
      (hg2 u).hasDerivAt.congr_of_eventuallyEq hdev.symm
    have hprod : HasDerivAt (fun v => cos v ^ (2 * n) * deriv f v) _ u :=
      ((hasDerivAt_cos u).pow (2 * n)).mul hdf
    have hode : -deriv (fun v => cos v ^ (2 * n) * deriv f v) u +
        (Λ - 2 * n + 2) * cos u ^ (2 * n - 2) * f u = prodEig qk * cos u ^ (2 * n) * f u :=
      prodBasis_radial_ode hn qk huI
    rw [hprod.deriv] at hode
    rw [hd1, hd2, hg0]
    rw [hd2] at hode
    simp only [t, hg0]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) - 2 = 2 * m by omega] at hode
    push_cast at hode ⊢
    simp only [Pi.pow_apply] at hode
    have key : cos u ^ (2 * m) * (-(cos u ^ 2 * deriv (deriv f) u) +
        (2 * m + 2) * sin u * cos u * deriv f u + (Λ - 2 * (m + 1) + 2) * f u -
        prodEig qk * cos u ^ 2 * f u) = 0 := by
      linear_combination hode
    have hk := (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ hc)
    field_simp
    linear_combination Y ζ * hk
  -- the integrals
  have hb := coeFn_prodBasis hn qk
  have hφL := coeFn_jX _ (continuous_Lop (n := n) φ.2)
  have hφj := coeFn_jX _ φ.2.1.continuous
  have htL := coeFn_jX _ (continuous_Lop (n := n) ht)
  have htj := coeFn_jX _ ht.1.continuous
  have e1 : ⟪prodBasis hn qk, AT n φ⟫_ℝ = ⟪jT n tT, AT n φ⟫_ℝ := by
    rw [AT_apply, jT_apply, inner_X_eq hb hφL, inner_X_eq htj hφL]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    rcases le_or_gt |p.1| a0 with h | h
    · simp only [t, g, f, Y, hχ1 p.1 (h.trans h01.le), one_mul]
    · simp [hvφ.LopF (p.1, (p.2 : JacobiSpectrum.V n)) (lt_of_le_of_lt haa0 h)]
  have e2 : ⟪jT n φ, AT n tT⟫_ℝ = prodEig qk * ⟪prodBasis hn qk, jT n φ⟫_ℝ := by
    rw [jT_apply, AT_apply, inner_X_eq hφj htL, inner_X_eq hb hφj, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    rcases le_or_gt |p.1| a0 with h | h
    · dsimp only
      rw [hLt p.1 p.2 (lt_of_le_of_lt h h01) (by simp)]
      simp only [t, g, f, Y, hχ1 p.1 (h.trans h01.le), one_mul]
      ring
    · simp [hvφ (p.1, (p.2 : JacobiSpectrum.V n)) (lt_of_le_of_lt haa0 h)]
  rw [e1, inner_jT_AT (by omega), Qbil_comm ht.1 φ.2.1, ← inner_jT_AT (by omega) φ tT, e2]

end PansuC2.Spectrum
