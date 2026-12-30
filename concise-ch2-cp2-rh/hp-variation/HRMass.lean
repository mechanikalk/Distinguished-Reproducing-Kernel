import HRSide

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f j m q x z : X}
variable {α : Type} {I : α → Prop} {ι : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {φ ψ ρ : α → X}

theorem hr_pair_blank (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (blank : ∀ j, I j → SameRow Q (φ j) o) (val : HRPair Q e o F φ ψ m) :
    SameRow Q m o :=
  ht_blank (a:=e) (B:=(e,ψ)) w idx blank (ht_unit_read (φ:=φ) (ψ:=ψ) val w am_one_left)

/-- With blank outer positions a blank input would leave only the
    response in the self-test. Its zero mass would make the initial
    boundary reading vanish against a test starting at the unit. -/
theorem hr_side_live (w : rw_marked Q e o f M D P) (ready : HKReady Q e o I F ι A)
    (nq : ¬ SameRow Q q o) (side : HRSide Q e o I F A z (fun _ => o) o q x j φ ρ)
    (xo : SameRow Q x o) : ¬ ∀ i, I i → SameRow Q (φ i) o := by
  intro blank
  obtain ⟨idx,_,_,fill,_⟩ := ready
  obtain ⟨_,rq,_,_,trial,_,test⟩ := side
  have response : ∀ ξ η ψ σ, A ξ η ψ σ → ∃ a l r, HRPair Q e o F ρ σ a ∧
      ap_value Q e o q ξ l ∧ ap_value Q e o j η r ∧ IntrinsicSum Q l a r := by
    intro ξ η ψ σ entry
    obtain ⟨s,l,r,⟨a,m,b,n,t,pair,base,zm,source,ab,tn⟩,left,right,add⟩ :=
      test ξ η ψ σ entry
    have bo := (am_zero w zm).mpr (.inr (hr_pair_blank w idx blank base))
    have no := hr_pair_blank (φ:=fun _ => o) w idx (fun _ _ => am_refl) source
    have same := am_trans ((rc_add_zero w bo).mp ab) ((rc_add_zero w no).mp tn)
    exact ⟨a,l,r,pair,left,right,(ag_rows w am_refl same am_refl).mpr add⟩
  obtain ⟨a,_,_,mass,lo,rx,add⟩ := response o x φ ρ trial
  have ar := (rc_add_zero w (ap_unique w lo (weak_zero w q))).mp (an_swap w add)
  have ro := ap_unique w (ap_compat w rx am_refl xo am_refl) (weak_zero w j)
  have silent := (ht_mass (φ:=ρ) w idx mass).2.mp (am_trans ar ro)
  obtain ⟨ψ,σ,entry,_⟩ := fill (fun _ => e) e e o am_unit am_one_left
  obtain ⟨_,_,_,pair,left,right,sum⟩ := response e o ψ σ entry
  have lr := (rc_add_zero w (hr_pair_blank w idx silent pair)).mp sum
  exact nq (am_trans (ap_unique w (ap_scalar w rq) left) (am_trans lr (ap_unique w right (weak_zero w j))))

#print axioms hr_pair_blank
#print axioms hr_side_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
