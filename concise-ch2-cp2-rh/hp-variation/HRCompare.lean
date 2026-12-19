import HRField
import HRPairing
import HRScalar

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (α → X) → (α → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {U V χ θ : α → X} {ν : α}
variable {l w' d' z' s' v' c' y' j' r' t' x' h' q' u' a' b' g' m' n' k'₀ : X}

variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}

variable {Φ Ρ Ψ Ω Δ Λ Ξ Γ : ((X → X → X) × α × α) → X}

/-- The driven equation tested against the original trial and the
    original equation tested against the driven trial have the same
    first two terms after reversal. Keep both right boundary terms. -/
theorem hr_compare (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (star : am_star Q e o z z)
    (base : HRField Q e o F ν A z (fun _ => o) c y j φ ρ)
    (zero : SameRow Q y o)
    (change : HRField Q e o F ν A z U c' y' j' ψ σ)
    (mass : HRPair Q e o F U φ m) :
    ∃ l r t u, ap_value Q e o c' (φ ν) l ∧ ap_value Q e o (ψ ν) c r ∧
      ap_value Q e o y' j t ∧ IntrinsicSum Q r t u ∧ IntrinsicSum Q u m l := by
  obtain ⟨l,⟨a,b,g,n,s,pa,pb,zg,pn,ag,sn⟩,cl⟩ := hr_closed w change base.1 zero
  obtain ⟨v,d,h,value,cd,jh,dh⟩ := base.2 y' ψ σ change.1
  obtain ⟨a',b',g',pa',pb',zg',ag'⟩ := hr_strip w idx value
  obtain ⟨k,u,zk,ak,vu⟩ := hr_reverse w idx (am_star_axis w star) star pa pa' pb pb' zg' ag'
  have su := (an_group w).single
    ((ag_rows w am_refl (am_congr w zg zk am_refl am_refl) am_refl).mp ag) ak
  obtain ⟨r,pr,_⟩ := ap_total w (ψ ν) c
  obtain ⟨t,pt,_⟩ := ap_total w y' j
  obtain ⟨u',rt⟩ := (an_group w).reversible.toProbeSum.total r t
  have eq := am_star_congr w (ap_star_add w (aq_star w cd pr) (aq_star w jh pt) dh rt) vu am_refl
  exact ⟨l,r,t,u,cl,pr,pt,(ag_rows w am_refl am_refl eq).mp rt,
    (ag_rows w su (hr_pair_same w idx pn mass) am_refl).mp sn⟩

/-- At a trace zero, the mass fixes exactly when the changed
    position returns. No condition on the changed outgoing flux. -/
theorem hr_stop (w : rw_marked Q e o f M D P) (idx : IndexSum Q o J H)
    (head : HKHead Q ι A) (split : HKSplit Q ι ι F F H)
    (nq : ¬ SameRow Q q o) (star : am_star Q e o z z)
    (fixed : HRFixed Q e o I F ι A z q o x Φ Ρ)
    (mass : HRPair Q e o H Δ Φ m)
    (run : HRRun Q e o I F ι A z Δ o c' x' y' j' Ψ Ω) :
    SameRow Q y' o ↔ ap_value Q e o c' x m := by
  obtain ⟨y,j,base,ending⟩ := fixed
  obtain ⟨l,r,t,u,cl,pr,pt,rt,um⟩ := hr_compare w idx star (hr_field w head split base)
    ending.1 (hr_field w head split run) mass
  have ro := ap_unique w pr (weak_zero w _)
  have tu := (rc_add_zero w ro).mp (an_swap w rt)
  have cx := ap_compat w cl am_refl (hr_mid head base) am_refl
  have rj := (hr_aligned w base).2.2.2
  have test := hr_right_blank w (hr_aligned w run).2.2.1 rj (hr_end_live w nq rj ending) pt
  constructor
  · intro yo
    have uo := am_trans (am_rev tu) (test.mpr yo)
    exact ap_compat w cx am_refl am_refl (am_rev ((rc_add_zero w uo).mp (an_swap w um)))
  intro cm
  have mu := (ag_rows w am_refl am_refl (ap_unique w cx cm)).mp (an_swap w um)
  have mo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) m).2
  exact test.mp (am_trans tu ((an_group w).cancel mu mo am_refl))

#print axioms hr_compare
#print axioms hr_stop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
