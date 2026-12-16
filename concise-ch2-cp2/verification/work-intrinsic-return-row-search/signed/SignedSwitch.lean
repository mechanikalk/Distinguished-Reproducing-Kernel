import SignedTrial
import SignedFlipReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}


/-- Switching the readout lets the negative response return exactly
    the old contacts. Thus the orientation test matters even when
    the entire contact predicate is reproduced. -/
theorem hs_switched_read (w : rw_marked Q e o f M D P) :
    ∃ Z K, rpb_test Q o Z ∧ Equivalent Q (Links K) ∧ ¬ rax_admits Q e Z ∧
      ((Q e e ∧ (∀ x y z, K x y z ↔ rf_value Q Z e x y z)) ∨
       (¬ Q e e ∧ (∀ x y z, K x y z ↔ rf_partner Q Z e x y z))) := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨Z,_,p,_,move,_,fail⟩ := hs_negative_trial w en
  have g := hs_flip_marked w
  obtain ⟨loop,back,sums,_⟩ := an_flip w
  obtain ⟨Y,K,q,h,other,d,_⟩ := hs_negative_trial g ((sums e n o).mpr en)
  refine ⟨Z,K,p,fun x y => (back x y).symm.trans (d x y),fail,?_⟩
  rcases (hs_channel_raw g q).mp h with ⟨off,k⟩|⟨on,l⟩
  · have hit := (rt_decide w).resolve_right (fun absent => off (loop.mpr absent))
    refine .inl ⟨hit,?_⟩
    intro x y z
    obtain ⟨u,nx,_⟩ := am_total w (an_axis w en).1 x
    refine (k x y z).trans ((hs_scaled_value g q other (hs_flip_product w nx)).trans ?_)
    exact Iff.trans ⟨fun t => au_compact back (hs_flip_compact g t),hs_flip_compact w⟩
      (hs_scaled_value w p move nx).symm
  refine .inr ⟨loop.mp on,?_⟩
  intro x y z
  obtain ⟨u,nx,_⟩ := am_total w (an_axis w en).1 x
  refine (l x y z).trans ((hs_scaled_partner g q other (hs_flip_product w nx)).trans ?_)
  exact Iff.trans ⟨fun t => au_partner back (hs_flip_partner g t),hs_flip_partner w⟩
    (hs_scaled_partner w p move nx).symm

#print axioms hs_switched_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
