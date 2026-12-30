import AbcOutputLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i j s t u v x y T V W : X}

/-- Use the tag as quotient and the code as remainder. For T equal
    to three, the three tags occupy consecutive intervals of width W. -/
theorem abc_slice_tag (w : rw_marked Q e o f M D P)
    (hW : rc_count Q e o W)
    (hi : rc_count Q e o i) (iW : Smaller Q e o i W)
    (hu : rc_count Q e o u) (uT : Smaller Q e o u T) (WT : am_mul Q e o W T V) :
    ∃ v t, rc_count Q e o v ∧ Smaller Q e o v V ∧
      am_mul Q e o W u t ∧ IntrinsicSum Q t i v := by
  obtain ⟨v,hv,⟨_,_,_,t,Wu,ti⟩,vV⟩ := abc_append w hW hu hi uT iW WT
  exact ⟨v,t,hv,vV,Wu,ti⟩

/-- Division by the common width recovers both rows, even when
    the two names for the packed value differ. -/
theorem abc_slice_untag (w : rw_marked Q e o f M D P)
    (hW : rc_count Q e o W)
    (hi : rc_count Q e o i) (iW : Smaller Q e o i W) (hu : rc_count Q e o u)
    (hj : rc_count Q e o j) (jW : Smaller Q e o j W) (hx : rc_count Q e o x)
    (Wu : am_mul Q e o W u t) (ti : IntrinsicSum Q t i v)
    (Wx : am_mul Q e o W x s) (sj : IntrinsicSum Q s j y) (vy : SameRow Q v y) :
    SameRow Q u x ∧ SameRow Q i j :=
  abc_decode w hW ⟨hu,hi,iW,t,Wu,ti⟩ ⟨hx,hj,jW,s,Wx,sj⟩ vy

#print axioms abc_slice_tag
#print axioms abc_slice_untag
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
