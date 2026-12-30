import BYtPosition

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B x y z a b c : X} {F : X → X → Prop}

/-- The paired weight retains the abscissa. The exclusion separating
    the two rational positions already separates all their readings. -/
theorem byt_separate (w : rw_marked Q e o f M D P)
    (pt : BUPoint Q e o A B x y) (pt' : BUPoint Q e o A B a b)
    (ne : ¬ SameRow Q x a) :
    BVOutside Q e o (fun p => ∀ v u, BYtCell Q e o A B p F x y z v →
      BYtCell Q e o A B p F a b c u → ¬ SameRow Q v u) := by
  refine bv_map (bv_separate w pt.1 pt'.1 ne) ?_
  intro p hp apart v u left right vu
  obtain ⟨i,_,_,_,_,xi,ii,je,kk⟩ := byt_area w hp left
  obtain ⟨r,_,_,_,_,ar,rr,se,tt⟩ := byt_area w hp right
  have js := rc_injective w je se (ri_half_unique w kk tt vu)
  have ir := ri_half_unique w ii rr js
  exact apart r (bv_at_move w xi am_refl ir) ar

#print axioms byt_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
