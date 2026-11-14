module

public import PansuC2.SurfaceBridge
public import PansuC2.Spectrum.Kernel
public import PansuC2.Spectrum.KernelSurface
public import PansuC2.Spectrum.Main
public import PansuC2.Surface
public import PansuC2.T1.Main
public import PansuC2.T2.PansuStable
public import PansuC2.T2.Separation

public section

/-!
# Proved solution

Comparator checks that the declarations below have exactly the statements of their counterparts in
`Challenge.lean`. The definitions of the statement surface come from `PansuC2.Surface` (a verbatim
copy of those of `Challenge.lean`).
-/

namespace StableRigidity

theorem stable_rigidity {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hC2 : HasC2Boundary Ω)
    (hst : IsVolumePreservingStable Ω) :
    ∃ a : Heis n, ∃ r : ℝ, 0 < r ∧
      frontier Ω = (fun q => heisMul a (heisDil r q)) '' pansuSphere n :=
  PansuC2.stable_rigidity_surface hn hΩ hb hne hC2 hst

theorem pansu_stable {n : ℕ} (hn : 2 ≤ n) (a : Heis n) {r : ℝ} (hr : 0 < r) :
    IsOpen ((fun q => heisMul a (heisDil r q)) '' pansuBall n) ∧
      Bornology.IsBounded ((fun q => heisMul a (heisDil r q)) '' pansuBall n) ∧
      ((fun q => heisMul a (heisDil r q)) '' pansuBall n).Nonempty ∧
      HasC2Boundary ((fun q => heisMul a (heisDil r q)) '' pansuBall n) ∧
      IsVolumePreservingStable ((fun q => heisMul a (heisDil r q)) '' pansuBall n) :=
  PansuC2.MB.pansu_stable_hyps hn a hr

theorem stable_iff_pansu {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hC2 : HasC2Boundary Ω) :
    IsVolumePreservingStable Ω ↔ ∃ a : Heis n, ∃ r : ℝ, 0 < r ∧
      frontier Ω = (fun q => heisMul a (heisDil r q)) '' pansuSphere n :=
  PansuC2.Sep.stable_iff_pansu hn hΩ hb hne hC2

theorem stable_rigidity_radius {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hC2 : HasC2Boundary Ω)
    (hst : IsVolumePreservingStable Ω) :
    ∃ a : Heis n, ∃ r : ℝ, 0 < r ∧
      frontier Ω = (fun q => heisMul a (heisDil r q)) '' pansuSphere n ∧
      r = 2 * n * (2 * n + 2) * (MeasureTheory.volume Ω).toReal /
        ((2 * n + 1) * (horizontalPerimeter Ω).toReal) :=
  PansuC2.stable_rigidity_surface_radius hn hΩ hb hne hC2 hst

theorem isVolumePreservingStable_iff {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC2 : HasC2Boundary Ω) :
    IsVolumePreservingStable Ω ↔ ∀ Ψ, IsVolumePreservingVariation Ω Ψ →
      deriv (perimeterAlong Ω Ψ) 0 = 0 ∧ 0 ≤ deriv (deriv (perimeterAlong Ω Ψ)) 0 :=
  PansuC2.MB.isVolumePreservingStable_iff hn hΩ hb hC2

theorem eq_transDil_pansuBall_of_frontier {n : ℕ} {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (a : Heis n) {r : ℝ} (hr : 0 < r)
    (hfr : frontier Ω = (fun q => heisMul a (heisDil r q)) '' pansuSphere n) :
    Ω = (fun q => heisMul a (heisDil r q)) '' pansuBall n :=
  PansuC2.Sep.eq_transDil_pansuBall_of_frontier hΩ hb hne a hr hfr

theorem pansuSphere_eq (n : ℕ) :
    pansuSphere n = {p : Heis n | ‖p.1‖ ≤ 1 ∧ |p.2| = pansuProfile ‖p.1‖} :=
  PansuC2.pansuSphere_eq_surfP n

end StableRigidity

namespace JacobiSpectrum

theorem countBelow_eq {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    countBelow n s = {q : ℕ × ℕ × ℕ × ℕ | IsIndex n q ∧ eig n q.1 q.2.1 q.2.2.1 < s}.encard :=
  PansuC2.Spectrum.countBelow_eq hn s

theorem countBelow_zero {n : ℕ} (hn : 2 ≤ n) : countBelow n 0 = 1 :=
  PansuC2.Spectrum.countBelow_zero hn

theorem exists_countBelow_pos {n : ℕ} (hn : 2 ≤ n) :
    ∃ ε > 0, ∀ δ ∈ Set.Ioc 0 ε, countBelow n δ = 2 * n + 2 :=
  PansuC2.Spectrum.exists_countBelow_pos hn

open MeasureTheory in
theorem isJacobiField_iff {n : ℕ} (hn : 2 ≤ n) (φ : ℝ × V n → ℝ) :
    IsJacobiField n φ ↔ ∃ (c : ℝ) (v : V n),
      ∀ᵐ p ∂μ n, φ (p.1, p.2) = transSpeed n c v (p.1, p.2) :=
  PansuC2.Spectrum.isJacobiField_iff hn φ

end JacobiSpectrum
