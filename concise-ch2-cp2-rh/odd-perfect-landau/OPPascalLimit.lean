import OPFirstDiamond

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

/-- Sum the two gaps on the same comparison rows. -/
theorem op_limit_add (w : rw_marked Q e o f M D P)
    (ax : Within Q e o a x) (by' : Within Q e o b y)
    (ab : IntrinsicSum Q a b c) (xy : IntrinsicSum Q x y z) : Within Q e o c z := by
  obtain ⟨u,hu,au⟩ := ax
  obtain ⟨v,hv,bv⟩ := by'
  obtain ⟨t,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  exact ⟨t,count_add w hu hv uv,raq_medial w au bv ab uv xy⟩

theorem op_limit_cancel (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (ca : am_mul Q e o c a x) (cb : am_mul Q e o c b y)
    (xy : Within Q e o x y) : Within Q e o a b :=
  (op_bound w ha hb).resolve_right fun ba =>
    read_no_back w (op_growth_three_scale w hc nc ba cb ca) xy

theorem op_pascal_edge (w : rw_marked Q e o f M D P)
    (left : OPFact Q e o a x) (right : OPFact Q e o b y)
    (ab : IntrinsicSum Q a b c) (whole : OPFact Q e o c z)
    (xy : am_mul Q e o x y t) (ao : SameRow Q a o)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (tp : am_mul Q e o t p r) :
    Within Q e o z r := by
  have bc := (rc_add_zero w ao).mp (an_swap w ab)
  have ty := am_congr w xy am_one_left (op_fact_zero w left ao) am_refl
  have tz := am_trans ty (op_fact_unique w right whole bc)
  have zp := am_move w tp tz am_refl am_refl
  exact divisor_within w (op_row_counts w whole).2 (aq_live w zp (op_band_all w whole).1 np)
    ⟨p,hp,zp⟩

/-- Put back the removed endpoint on one side of a split. -/
theorem op_pascal_side (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (ax : am_mul Q e o a x u)
    (xy : am_mul Q e o x y i) (uy : am_mul Q e o u y t)
    (ip : am_mul Q e o i p r) (tp : am_mul Q e o t p s)
    (gr : Within Q e o g r) (ag : am_mul Q e o a g h) : Within Q e o h s :=
  op_within_mul w ha gr ag (op_reassociate w (op_reassociate w ax xy uy) ip tp)

#print axioms op_limit_add
#print axioms op_limit_cancel
#print axioms op_pascal_edge
#print axioms op_pascal_side
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
