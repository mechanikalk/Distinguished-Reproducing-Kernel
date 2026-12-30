import BROutside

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
variable {g h A B E F G H J N R S T U V W Y Z : X}


def BROdd (Q : X → X → Prop) (e o n x : X) : Prop :=
  ∃ b a, Whole Q e o b ∧ ¬ SameRow Q b o ∧ am_mul Q e o b x a ∧
    Whole Q e o a ∧ ¬ BPEven Q e o n a

/-- Every finite list of rational rows misses an abscissa
    reached just by repeated contact from the given point. -/
def BRRun (Q : X → X → Prop) (e o x y c : X) : Prop :=
  ∀ (I : X → Prop) (H : (X → X → Prop) → X → Prop), IndexSum Q o I H →
    (∀ u, I u → ZRational Q e o u) →
    ∃ z Z, BJPoint Q e o c z Z ∧ ¬ SameRow Q Z o ∧ BRVisit Q e o x y c z Z ∧
      BHReach Q e o x y c z Z ∧ ∀ u, I u → ¬ SameRow Q z u

theorem br_run (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (en : IntrinsicSum Q e n q) (nn : am_mul Q e o n n j) (hc : Whole Q e o c)
    (pt : BJPoint Q e o c x y) (ny : ¬ SameRow Q y o) (odd : BROdd Q e o n x) :
    BRRun Q e o x y c := by
  obtain ⟨b,a,hb,nb,bx,ha,oa⟩ := odd
  intro I H sum rat
  obtain ⟨d,hd,nd,clear⟩ := bp_list w sum rat
  obtain ⟨D',db,_⟩ := am_total w (cd_axis w hd) b
  obtain ⟨z,Z,visit,out,live,miss⟩ :=
    br_outside (R:=x) (S:=y) w two prime en nn hc hd nd x y b a D' (fun _ start _ => start)
      pt ny bx ha hb oa nb db
  refine ⟨z,Z,out,live,visit,?_,?_⟩
  · intro S closed start
    exact visit S start (fun _ _ _ _ left right third prev =>
      closed _ _ _ _ _ _ left left right third prev prev)
  intro u hu eq
  obtain ⟨v,du,hv⟩ := clear u hu
  obtain ⟨t,bv,_⟩ := am_total w (ad_axis w bx) v
  have dz := am_move w du am_refl (am_rev eq) am_refl
  exact miss t (am_compose w (aq_comm w db (ad_axis w bx)) dz bv) (whole_mul w hb hv bv)

#print axioms BROdd
#print axioms BRRun
#print axioms br_run
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
