import BPDouble
import BPSquare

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


variable {g h A B R S U V W Z : X}

/-- At the vertical zero the remainder of every line through that
    point is the very same trace. It is three times the square of two. -/
theorem bp_anchor_column (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (qa : IntrinsicSum Q q a o) (ru : Aligned Q e u) :
    BPColumn Q e o q u o a o k := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have rq := ad_axis w qj
  have ra := az_diff_axis w rq (am_null w) qa
  obtain ⟨d,qd⟩ := grp.reversible.onto q a
  obtain ⟨g,qq,_⟩ := am_total w rq q
  obtain ⟨_,aa,_⟩ := am_total w ra a
  have sq := bp_square_gap w qq aa qa qd (am_zero_right w (az_diff_axis w rq ra qd))
  have eq := (rc_add_zero w am_refl).mp sq
  have ej := az_rotate w two en ((ri_double w two).mp nn)
  exact ⟨g,k,o,o,qa,am_move w aa am_refl am_refl (am_rev eq),
    ag_distrib w ej (am_one_right w rq) qq qj,am_zero_right w ru,(zero o).1,(zero k).1⟩

/-- At any nonvertical rational point the line to the anchor gives
    a second rational intersection away from the anchor. The two
    distances multiply to the anchor trace, before invoking descent. -/
theorem bp_anchor (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o) (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (pt : FibrePoint Q e o c x y) (xs : IntrinsicSum Q x n s) (ns : ¬ SameRow Q s o) :
    ∃ m z t, ZRational Q e o m ∧ ZRational Q e o z ∧ BPLineAt Q e o n m o x y ∧
      BPThird Q e o n c m o W x z ∧ IntrinsicSum Q z n t ∧ am_mul Q e o s t k := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have one := zr_whole w (.inl (count_one w))
  have rn := zr_add w one one two
  have rW := zr_neg w rn (an_swap w Wn)
  have rq := ad_axis w qj
  have rs := zr_add w rx rn xs
  obtain ⟨m,ms⟩ := ap_divide w (zr_axis w rs) (zr_axis w ry) ns
  have rm := bp_div w rs ry ns (aq_comm w ms (zr_axis w rs))
  have line : BPLineAt Q e o n m o x y := ⟨s,y,xs,ms,(zero y).2⟩
  obtain ⟨u,mm,_⟩ := am_total w (zr_axis w rm) m
  have ru := am_closed w mm (zr_axis w rm)
  obtain ⟨a,ea⟩ := grp.reversible.onto e W
  obtain ⟨b,eb⟩ := grp.reversible.onto e x
  have qa := defect_assoc w (an_swap w en) ea (an_swap w Wn)
  have qb := defect_assoc w (an_swap w en) eb (an_swap w xs)
  have left := bp_anchor_column w two en nn qj qa ru
  obtain ⟨B,_,right⟩ := bp_column w rq ru (am_null w) (zr_axis w (zr_sub w rx one eb)) qb
  have mo := am_zero_right w (zr_axis w rm)
  have hit := (bp_cut w kc lc hi hp pn two en curve mm mo (zero o).1 am_zero_left eb right).mp
    ⟨y,line,pt⟩
  obtain ⟨h,ab⟩ := grp.reversible.toProbeSum.total a b
  obtain ⟨t,ht⟩ := grp.reversible.onto h u
  have ne : ¬ SameRow Q a b := fun eq =>
    ns (grp.single qb ((ag_rows w am_refl eq am_refl).mp qa))
  have st := ((bp_root w left right ab ht (zr_axis w rs) am_zero_left).mp hit).resolve_left ne
  obtain ⟨z,rz,third⟩ := bp_third w kc lc hi hp pn two en curve rm
    (zr_whole w (.inl (rc_null am_refl))) rW rx mm mo (zero o).1 am_zero_left
    ea eb left qb ab ht am_zero_left st
  obtain ⟨_,_,wx,lz,mm'⟩ := third.1
  obtain ⟨T,zT⟩ := grp.reversible.toProbeSum.total z n
  obtain ⟨U,hT⟩ := grp.reversible.toProbeSum.total h T
  obtain ⟨_,wx',lz'⟩ := bp_total w two ea eb zT ab hT
  have eq := am_trans (grp.single ((ag_rows w (grp.single wx' wx) am_refl am_refl).mp lz') lz)
    (am_congr w mm' mm am_refl am_refl)
  exact ⟨m,z,t,rm,rz,line,third,(ag_rows w am_refl am_refl (grp.cancel hT ht eq)).mp zT,st⟩

#print axioms bp_anchor_column
#print axioms bp_anchor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
