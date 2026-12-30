import BOClaim

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X}

/-- Is there a chain at this depth whose two tests still miss an
    attained position? Only the current tests are consulted. -/
def BOAdvance (Q : X → X → Prop) (e o q a d c A J s : X) : Prop :=
  ∃ L R, BOChain Q e o q a d c A J s L R ∧ BOChoice Q e o d c A J L R

theorem bo_advance (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (st : IntrinsicSum Q s e t) :
    BOIndependent Q e o q a d c A J t ↔ BOAdvance Q e o q a d c A J s := by
  constructor
  · rintro ⟨L,R,path⟩
    refine (path (fun j F G => BOChain Q e o q a d c A J j F G ∧
      (IntrinsicSum Q s e j → BOAdvance Q e o q a d c A J s)) ?_ ?_ ?_).2 st
    · exact fun _ jo => ⟨bo_chain_start jo,fun sj => (roc_live w hs sj jo).elim⟩
    · intro i j F G r old ij pt miss
      exact ⟨bo_left old.1 ij pt miss,fun sj =>
        ⟨F,G,bo_move w old.1 (rc_injective w ij sj am_refl),.inl ⟨r,pt,miss⟩⟩⟩
    intro i j F G r old ij pt miss
    exact ⟨bo_right old.1 ij pt miss,fun sj =>
      ⟨F,G,bo_move w old.1 (rc_injective w ij sj am_refl),.inr ⟨r,pt,miss⟩⟩⟩
  rintro ⟨L,R,path,⟨r,hit,miss⟩|⟨r,hit,miss⟩⟩
  · exact ⟨_,_,bo_left path st hit miss⟩
  exact ⟨_,_,bo_right path st hit miss⟩

/-- Start with the unmodified totals. After any number of passes
    compare one more divisor sum with the possibility of a new choice. -/
def BOStepClaim (Q : X → X → Prop) (e o q a d c A J : X) : Prop :=
  BOThin Q e o (BXProduct Q e o c) ∧
  ∀ s G, BORepeat Q e o (BXProduct Q e o c) s G →
    (BOThin Q e o (BODiv Q e o G) ↔ BOAdvance Q e o q a d c A J s)

theorem bo_step (w : rw_marked Q e o f M D P)
    (src : BXCoefficients Q e o c n q) (law : BOReading Q e o n q d c) :
    BOClaim Q e o q a d c A J ↔ BOStepClaim Q e o q a d c A J := by
  have convert := law.2.2.2.2 _ law.1 src.1
  constructor
  · intro eq
    refine ⟨(convert o o _ am_refl (bo_begin am_refl)).mp
      ((eq o (rc_null am_refl)).mp bo_zero),?_⟩
    intro s G path
    have hs := (bo_layer w law.1 path).1
    obtain ⟨t,st⟩ := (an_group w).reversible.toProbeSum.total s e
    exact (convert t t _ am_refl (bo_more path st)).symm.trans
      ((eq t (rc_succ hs st)).symm.trans (bo_advance w hs st))
  rintro ⟨start,more⟩ t ht
  rcases rc_cases ht with to'|⟨s,hs,st⟩
  · exact ⟨fun _ => (convert t o _ to' (bo_begin am_refl)).mpr start,
      fun _ => ⟨_,_,bo_chain_start to'⟩⟩
  obtain ⟨G,path⟩ := law.2.1 s hs
  exact (bo_advance w hs st).trans
    ((more s G path).symm.trans (convert t t _ am_refl (bo_more path st)).symm)

#print axioms BOAdvance
#print axioms bo_advance
#print axioms BOStepClaim
#print axioms bo_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
