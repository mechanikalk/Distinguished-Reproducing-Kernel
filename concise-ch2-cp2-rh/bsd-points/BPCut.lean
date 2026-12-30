import BPRoot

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


variable {g h A B R S U V W : X}

/-- The anchor is the unique rational zero of the ordinate. Use its
    horizontal distance W+n. Incidence itself has no curve condition. -/
def BPLineAt (Q : X → X → Prop) (e o n m d W y : X) : Prop :=
  ∃ r x, IntrinsicSum Q W n r ∧ am_mul Q e o m r x ∧ IntrinsicSum Q x d y

def BPCut (Q : X → X → Prop) (e o n c m d W : X) : Prop :=
  ∃ y, BPLineAt Q e o n m d W y ∧ FibrePoint Q e o c W y

theorem bp_ordinate (w : rw_marked Q e o f M D P)
    (first : BPLineAt Q e o n m d W x) (second : BPLineAt Q e o n m d W y) :
    SameRow Q x y := by
  obtain ⟨_,_,wr,mr,xd⟩ := first
  obtain ⟨_,_,ws,ms,yd⟩ := second
  have eq := am_congr w mr ms am_refl ((an_group w).single wr ws)
  exact (an_group w).single ((ag_rows w eq am_refl am_refl).mp xd) yd

theorem bp_transfer (w : rw_marked Q e o f M D P)
    (line : BPLineAt Q e o n m d W y) :
    BPCut Q e o n c m d W ↔ FibrePoint Q e o c W y := by
  refine ⟨?_,fun pt => ⟨y,line,pt⟩⟩
  rintro ⟨_,other,pt⟩
  exact (bsd_vertical w pt).mpr (.inl (bp_ordinate w other line))

/-- The same measured trace is used before and after the line reading.
    The identity of squares is valid even on the anchor vertical. -/
theorem bp_cut (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (mm : am_mul Q e o m m u) (md : am_mul Q e o m d v) (vv : IntrinsicSum Q v v j)
    (dd : am_mul Q e o d d k) (ea : IntrinsicSum Q e a W)
    (col : BPColumn Q e o q u j a r A) :
    BPCut Q e o n c m d W ↔ am_mul Q e o r A k := by
  obtain ⟨z,t,h,b,qa,aa,qt,ur,hj,bt⟩ := col
  have ra := ad_axis w aa
  have rn := an_sum_axis w am_unit am_unit two
  have rr := an_sum_axis w (an_sum_axis w am_unit rn en) ra qa
  have wr := an_swap w (az_rotate w (an_swap w en) ea qa)
  obtain ⟨_,s,_,_,trace,rs,_,points,_⟩ := curve.2 a e a W r (ap_scalar w ra) ea wr
  have eq := (an_group w).single ((hj_trace w kc lc hi hp pn aa en).mp trace) qt
  have rt := am_move w rs am_refl eq am_refl
  obtain ⟨x,mr,_⟩ := am_total w (ad_axis w mm) r
  obtain ⟨y,xd⟩ := (an_group w).reversible.toProbeSum.total x d
  have line : BPLineAt Q e o n m d W y := ⟨r,x,wr,mr,xd⟩
  exact (bp_transfer w line).trans ((points y).trans
    (bp_line w mr xd (ad_axis w dd) mm md vv dd ur hj bt rt rr))

/-- The field of the unit is closed under measured quotients. -/
theorem bp_div (w : rw_marked Q e o f M D P)
    (ra : ZRational Q e o a) (rb : ZRational Q e o b) (na : ¬ SameRow Q a o)
    (ax : am_mul Q e o a x b) : ZRational Q e o x := by
  obtain ⟨v,rv,av,_⟩ := field_inverse w ((field_rational w).mpr ra) na
  have rat := (field_rational w).mp rv
  obtain ⟨_,vb,_⟩ := am_total w (zr_axis w rat) b
  have eq := am_assoc w (am_reverse w av) ax am_one_left vb
  exact zr_mul w rat rb (am_move w vb am_refl am_refl (am_rev eq))

theorem bp_rational_line (w : rw_marked Q e o f M D P)
    (rn : ZRational Q e o n) (rm : ZRational Q e o m) (rd : ZRational Q e o d)
    (rw : ZRational Q e o W) (line : BPLineAt Q e o n m d W y) : ZRational Q e o y := by
  obtain ⟨_,_,wr,mr,xd⟩ := line
  exact zr_add w (zr_mul w rm (zr_add w rw rn wr) mr) rd xd

#print axioms BPLineAt
#print axioms BPCut
#print axioms bp_ordinate
#print axioms bp_transfer
#print axioms bp_cut
#print axioms bp_div
#print axioms bp_rational_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
