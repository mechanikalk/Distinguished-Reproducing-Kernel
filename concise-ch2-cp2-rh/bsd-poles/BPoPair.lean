import BPoMask
import BPoPairTest

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n A B h r j k x y u v g : X}

/-- If both third positions can be cleared, the observed horizontal
    coincidence forces r to divide the fixed mask after clearing. -/
theorem bpo_pair (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hr : rc_count Q e o r)
    (pt : BUPoint Q e o A B x y) (other : BUPoint Q e o A B u v)
    (ne : ¬ SameRow Q x u) (cx : BPoClear Q e o n x) (cu : BPoClear Q e o n u)
    (xg : IntrinsicSum Q x g u) (mg : BPoMultiple Q e o n r g) :
    (∃ z, BULine Q e o A B x u z ∧ BPoAt Q e o n n z) ∨ BPoMultiple Q e o n r h := by
  have rx := zr_axis w pt.1
  obtain ⟨t,form⟩ := bcu_quot w rx rx A
  obtain ⟨s,yy⟩ := (an_group w).reversible.toProbeSum.total y y
  rcases bpo_pair_test w prime hA hB hr pt other ne cx cu xg mg form yy with pole|⟨mt,mu⟩
  · exact .inl pole
  obtain ⟨a,l,b,c,xx,xl,xb,ba,cA⟩ := form
  have aa := ag_distrib w xl xx xx xb
  have cy := bpo_pair_ordinate w prime hA hB pt cx
  exact .inr (bpo_mask w two prime hA hB mask pt cx cy xx aa ba cA mt yy mu hr)

#print axioms bpo_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
