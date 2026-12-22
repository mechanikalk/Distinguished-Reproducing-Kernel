import OPIsolateHigh

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- After removing a with reading b, v times the remaining sum
    t fits under (B+1)m. Use a ≤ b before cancelling a. -/
theorem op_isolate_remainder {B C T : X} (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (be : IntrinsicSum Q B e C)
    (first : DivisorRead Q e o a i b) (hm : rc_count Q e o m)
    (ht : rc_count Q e o t) (am : am_mul Q e o a m n) (bt : am_mul Q e o b t s)
    (ub : Within Q e o u B) (hv : rc_count Q e o v)
    (un : am_mul Q e o u n r) (vs : am_mul Q e o v s z)
    (rg : IntrinsicSum Q r g z) (gn : Within Q e o g n)
    (vt : am_mul Q e o v t T) (cm : am_mul Q e o C m y) :
    Within Q e o T y := by
  obtain ⟨ha,_,hb⟩ := count_read_counts w first.2
  have hn := count_mul w ha hm am
  have hC := rc_succ hB be
  have hT := count_mul w hv ht vt
  have hy := count_mul w hC hm cm
  obtain ⟨x,_,bn⟩ := cd_mul w hB hn
  obtain ⟨l,_,cn⟩ := cd_mul w hC hn
  obtain ⟨j,_,at'⟩ := cd_mul w ha hT
  have rx := op_within_mul w hn ub (aq_comm w un (cd_axis w hn)) (aq_comm w bn (cd_axis w hn))
  have zl := op_limit_add w rx gn rg (ad_right w (an_group w) be bn am_one_left cn)
  have tb := am_compose w vt (aq_comm w bt (cd_axis w ht)) vs
  have ya := am_compose w cm (aq_comm w am (cd_axis w hm)) cn
  exact op_limit_cancel w ha first.1 hT hy at' (aq_comm w ya (cd_axis w ha))
    (op_target_bound w hT (op_sum_bound w first) at' (aq_comm w tb (cd_axis w hb)) zl)

#print axioms op_isolate_remainder
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
