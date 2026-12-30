import BQCell

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a m n s : X} {H : X → Prop}

/-- A positive hit in the interval tested by the read. -/
def BQSeen (Q : X → X → Prop) (e o : X) (H : X → Prop) (m t : X) : Prop :=
  rc_count Q e o t ∧ ¬ SameRow Q t o ∧ Within Q e o t m ∧ H t

/-- Keep witnesses for each of the first two hits. Any further
    hit supplies a third row distinct from both previous ones. -/
theorem bq_few (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e n)
    (read : CountRead Q e o H m a s)
    (atMost : ∀ x y z, BQSeen Q e o H m x → BQSeen Q e o H m y → BQSeen Q e o H m z →
      ¬ SameRow Q x y → ¬ SameRow Q x z → ¬ SameRow Q y z → False) :
    Within Q e o a n ∧
      ((∀ x y, BQSeen Q e o H m x → BQSeen Q e o H m y → SameRow Q x y) →
        Smaller Q e o a n) := by
  let seen := BQSeen Q e o H
  let cases' : X → X → X → Prop := fun t j _ =>
    SameRow Q j o ∨
    (∃ x, seen t x ∧ SameRow Q j e) ∨
    (∃ x y, seen t x ∧ seen t y ∧ ¬ SameRow Q x y ∧ SameRow Q j n) ∨
    ∃ x y z, seen t x ∧ seen t y ∧ seen t z ∧
      ¬ SameRow Q x y ∧ ¬ SameRow Q x z ∧ ¬ SameRow Q y z
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have all : cases' m a s := by
    refine read cases' (fun _ _ _ _ jo _ => .inl jo) ?_
    intro p t j u k v hp prev pt step
    have up : ∀ x, seen p x → seen t x :=
      fun _ h => ⟨h.1,h.2.1,within_trans w h.2.2.1 ⟨e,count_one w,pt⟩,h.2.2.2⟩
    have here : H t → seen t t :=
      fun hit => ⟨rc_succ hp pt,roc_live w hp pt,⟨o,rc_null am_refl,(zero t).2⟩,hit⟩
    have fresh : ∀ x, seen p x → ¬ SameRow Q x t := by
      rintro _ ⟨_,_,⟨d,hd,xd⟩,_⟩ xt
      exact read_no_back w ⟨e,count_one w,am_one_live w,pt⟩
        ⟨d,hd,(ag_rows w xt am_refl am_refl).mp xd⟩
    rcases prev with jo|⟨x,hx,je⟩|⟨x,y,hx,hy,xy,jn⟩|⟨x,y,z,hx,hy,hz,xy,xz,yz⟩
    · rcases step with ⟨hit,jk,_⟩|⟨_,jk,_⟩
      · exact .inr (.inl ⟨t,here hit,am_rev ((rc_add_zero w jo).mp (an_swap w jk))⟩)
      exact .inl (am_trans (am_rev jk) jo)
    · rcases step with ⟨hit,jk,_⟩|⟨_,jk,_⟩
      · exact .inr (.inr (.inl ⟨x,t,up x hx,here hit,fresh x hx,
          (an_group w).single ((ag_rows w je am_refl am_refl).mp jk) two⟩))
      exact .inr (.inl ⟨x,up x hx,am_trans (am_rev jk) je⟩)
    · rcases step with ⟨hit,_,_⟩|⟨_,jk,_⟩
      · exact .inr (.inr (.inr ⟨x,y,t,up x hx,up y hy,here hit,
          xy,fresh x hx,fresh y hy⟩))
      exact .inr (.inr (.inl ⟨x,y,up x hx,up y hy,xy,am_trans (am_rev jk) jn⟩))
    exact .inr (.inr (.inr ⟨x,y,z,up x hx,up y hy,up z hz,xy,xz,yz⟩))
  rcases all with ao|⟨_,_,ae⟩|⟨x,y,hx,hy,xy,an⟩|⟨x,y,z,hx,hy,hz,xy,xz,yz⟩
  · have hn := count_add w (count_one w) (count_one w) two
    have add := (ag_rows w (am_rev ao) am_refl am_refl).mp (zero n).1
    exact ⟨⟨n,hn,add⟩,fun _ => ⟨n,hn,ri_two_live w two,add⟩⟩
  · have add := (ag_rows w (am_rev ae) am_refl am_refl).mp two
    exact ⟨⟨e,count_one w,add⟩,fun _ => ⟨e,count_one w,am_one_live w,add⟩⟩
  · exact ⟨⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr an⟩,
      fun one => (xy (one x y hx hy)).elim⟩
  exact (atMost x y z hx hy hz xy xz yz).elim

#print axioms BQSeen
#print axioms bq_few
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
