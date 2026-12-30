import BPoPairSlope

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n A B r x y u v g t s : X}

/-- The two choices of sign measure v−y and v+y at the same
    horizontal gap. If neither line gives a pole, their difference
    and the repeated divided difference are both multiples of r. -/
theorem bpo_pair_test (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hr : rc_count Q e o r)
    (pt : BUPoint Q e o A B x y) (other : BUPoint Q e o A B u v)
    (ne : ¬ SameRow Q x u) (cx : BPoClear Q e o n x) (cu : BPoClear Q e o n u)
    (xg : IntrinsicSum Q x g u) (mg : BPoMultiple Q e o n r g)
    (old : BCuQuot Q e o A x x t) (yy : IntrinsicSum Q y y s) :
    (∃ z, BULine Q e o A B x u z ∧ BPoAt Q e o n n z) ∨
    (BPoMultiple Q e o n r t ∧ BPoMultiple Q e o n r s) := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨Y,yY⟩ := grp.reversible.onto y o
  rcases bpo_pair_slope w prime hA hB pt other ne cx cu with pole|⟨m,d,lx,lu,cm⟩
  · exact .inl pole
  rcases bpo_pair_slope w prime hA hB (bcu_reverse w pt yY) other ne cx cu with
    pole|⟨m',d',Lx,Lu,cM⟩
  · exact .inl pole
  obtain ⟨p,yp⟩ := grp.reversible.onto y v
  obtain ⟨q,yv⟩ := plus y v
  have rg := zr_axis w (zr_sub w other.1 pt.1 xg)
  have mp := bpo_multiple_mul w prime mg cm (aq_comm w (bp_line_gap w lx lu xg yp) rg)
  have Yq := an_swap w (ro_back w (an_swap w yv) yY)
  have mq := bpo_multiple_mul w prime mg cM (aq_comm w (bp_line_gap w Lx Lu xg Yq) rg)
  have sp := an_swap w (az_rotate w (an_swap w yp) yy (an_swap w yv))
  have ms := bpo_multiple_sub w prime hr mq mp sp
  obtain ⟨a,form⟩ := bcu_quot w (zr_axis w pt.1) (zr_axis w other.1) A
  have qa := (bcu_quot_test w hA hB pt other.1 other.2.1 lx lu form yv).1 ne other
  have ma := bpo_multiple_mul w prime mq cm
    (aq_comm w qa (zr_axis w (zr_add w pt.2.1 other.2.1 yv)))
  obtain ⟨l,xx⟩ := plus x x
  obtain ⟨b,lu'⟩ := plus l u
  obtain ⟨c,gb,_⟩ := am_total w rg b
  have cb := bpo_add w prime (bpo_add w prime cx cx xx) cu lu'
  have mc := bpo_multiple_mul w prime mg cb gb
  have tc := bcu_quot_step w old form xx lu' xg gb
  exact .inr ⟨bpo_multiple_sub w prime hr ma mc tc,ms⟩

#print axioms bpo_pair_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
