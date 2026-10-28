module

public import PansuC2

public section

/-!
# Proved solution

Comparator checks that the declarations below have exactly the statements of their counterparts in
`Challenge.lean`. The definitions of the statement surface come from `PansuC2.Surface` (a verbatim
copy of those of `Challenge.lean`).
-/

namespace StableRigidity

theorem pansuSphere_eq (n : ℕ) :
    pansuSphere n = {p : Heis n | ‖p.1‖ ≤ 1 ∧ |p.2| = pansuProfile ‖p.1‖} :=
  PansuC2.pansuSphere_eq_surfP n

theorem stable_rigidity {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hC2 : HasC2Boundary Ω)
    (hst : IsVolumePreservingStable Ω) :
    ∃ a : Heis n, ∃ r : ℝ, 0 < r ∧
      frontier Ω = (fun q => heisMul a (heisDil r q)) '' pansuSphere n :=
  PansuC2.stable_rigidity_surface hn hΩ hb hne hC2 hst

theorem stable_rigidity_radius {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hC2 : HasC2Boundary Ω)
    (hst : IsVolumePreservingStable Ω) :
    ∃ a : Heis n, ∃ r : ℝ, 0 < r ∧
      frontier Ω = (fun q => heisMul a (heisDil r q)) '' pansuSphere n ∧
      r = 2 * n * (2 * n + 2) * (MeasureTheory.volume Ω).toReal /
        ((2 * n + 1) * (horizontalPerimeter Ω).toReal) :=
  PansuC2.stable_rigidity_surface_radius hn hΩ hb hne hC2 hst

theorem pansu_stable {n : ℕ} (hn : 2 ≤ n) (a : Heis n) {r : ℝ} (hr : 0 < r) :
    IsOpen ((fun q => heisMul a (heisDil r q)) '' pansuBall n) ∧
      Bornology.IsBounded ((fun q => heisMul a (heisDil r q)) '' pansuBall n) ∧
      ((fun q => heisMul a (heisDil r q)) '' pansuBall n).Nonempty ∧
      HasC2Boundary ((fun q => heisMul a (heisDil r q)) '' pansuBall n) ∧
      IsVolumePreservingStable ((fun q => heisMul a (heisDil r q)) '' pansuBall n) :=
  PansuC2.MB.pansu_stable_hyps hn a hr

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

theorem stable_iff_pansu {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Heis n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hC2 : HasC2Boundary Ω) :
    IsVolumePreservingStable Ω ↔ ∃ a : Heis n, ∃ r : ℝ, 0 < r ∧
      frontier Ω = (fun q => heisMul a (heisDil r q)) '' pansuSphere n :=
  PansuC2.Sep.stable_iff_pansu hn hΩ hb hne hC2

end StableRigidity
