import BPLine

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


variable {g h A B R S U V : X}

theorem bp_sum (w : rw_marked Q e o f M D P) (ab : IntrinsicSum Q a b x)
    (ac : IntrinsicSum Q a c y) (bc : IntrinsicSum Q b d c) : IntrinsicSum Q x d y :=
  defect_assoc w ab bc ac

/-- Interchange two successive comparisons at a common base. -/
theorem bp_swap (w : rw_marked Q e o f M D P) (ab : IntrinsicSum Q a b x)
    (xc : IntrinsicSum Q x c y) (ac : IntrinsicSum Q a c z) : IntrinsicSum Q z b y :=
  an_swap w (az_rotate w (an_swap w ab) ac xc)

/-- The square change is the original gap multiplied by the sum. -/
theorem bp_square_gap (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a x) (bb : am_mul Q e o b b y)
    (ab : IntrinsicSum Q a b s) (ad : IntrinsicSum Q a d b)
    (ds : am_mul Q e o d s t) : IntrinsicSum Q x t y := by
  have ra := ad_axis w aa
  have rd := ad_axis w ds
  obtain ⟨_,da,_⟩ := am_total w rd a
  obtain ⟨_,db,_⟩ := am_total w rd b
  obtain ⟨_,prod,_⟩ := am_total w ra b
  exact az_rotate w (ag_distrib w ad aa (aq_comm w da ra) prod)
    (ag_distrib w ab da db ds) (ad_right w (an_group w) ad prod db bb)

/-- The remainder after removing the slope and intercept terms from
    the trace. No condition on the ordinate or on the curve is imposed. -/
def BPColumn (Q : X → X → Prop) (e o q u j a r c : X) : Prop :=
  ∃ z t h b, IntrinsicSum Q q a r ∧ am_mul Q e o a a z ∧ IntrinsicSum Q q z t ∧
    am_mul Q e o u r h ∧ IntrinsicSum Q h j b ∧ IntrinsicSum Q b c t

theorem bp_column (w : rw_marked Q e o f M D P)
    (rq : Aligned Q e q) (ru : Aligned Q e u) (rj : Aligned Q e j)
    (ra : Aligned Q e a) (qa : IntrinsicSum Q q a r) :
    ∃ c, Aligned Q e c ∧ BPColumn Q e o q u j a r c := by
  obtain ⟨z,aa,_⟩ := am_total w ra a
  obtain ⟨t,rt,qt,_⟩ := ah_sum w rq (am_closed w aa ra)
  obtain ⟨h,ur,_⟩ := am_total w ru r
  obtain ⟨b,rb,hj,_⟩ := ah_sum w (am_closed w ur (an_sum_axis w rq ra qa)) rj
  obtain ⟨c,bc⟩ := (an_group w).reversible.onto b t
  exact ⟨c,az_diff_axis w rb rt bc,z,t,h,b,qa,aa,qt,ur,hj,bc⟩

/-- For a+b+t=u the remainder at a exceeds that at b by (b-a)t.
    The comparison includes coincident inputs. -/
theorem bp_gap (w : rw_marked Q e o f M D P)
    (left : BPColumn Q e o q u j a r A) (right : BPColumn Q e o q u j b s B)
    (ab : IntrinsicSum Q a b h) (ht : IntrinsicSum Q h t u)
    (ad : IntrinsicSum Q a d b) (dt : am_mul Q e o d t g) :
    IntrinsicSum Q B g A := by
  obtain ⟨_,_,_,_,qa,aa,qx,ur,hj,va⟩ := left
  obtain ⟨_,_,_,_,qb,bb,qy,us,ij,wb⟩ := right
  have rd := ad_axis w dt
  obtain ⟨delta,dh,_⟩ := am_total w rd h
  obtain ⟨_,du,_⟩ := am_total w rd u
  have gap := bp_square_gap w aa bb ab ad dh
  have step := ag_distrib w ht dh dt du
  have rs := bp_sum w qa qb ad
  have inc := ag_distrib w rs ur (aq_comm w du (ad_axis w ur)) us
  have base := bp_sum w (an_swap w hj) (an_swap w ij) inc
  obtain ⟨_,more⟩ := (an_group w).reversible.toProbeSum.total A delta
  have full := az_rotate w va more (bp_sum w qx qy gap)
  have mixed := az_difference w wb full base
  exact az_difference w (an_swap w mixed) (an_swap w more) step

#print axioms bp_sum
#print axioms bp_swap
#print axioms bp_square_gap
#print axioms BPColumn
#print axioms bp_column
#print axioms bp_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
