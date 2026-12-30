import BRPull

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

theorem br_blank (w : rw_marked Q e o f M D P) (ch : BRScale Q e o n c d k r h b)
    (gen : BHOne Q e o n j c W) (hw : am_mul Q e o h W V)
    (pt : BJPoint Q e o k a A) : SameRow Q A o ↔ SameRow Q a V := by
  obtain ⟨hh,nh,hb,nb⟩ := br_units w ch
  obtain ⟨x,hx⟩ := by_div w (zr_axis w hh) nh a
  obtain ⟨U,bu⟩ := by_div w (zr_axis w hb) nb A
  have old := (br_incidence w ch hx bu).1.mpr pt
  have eq := am_cancel w nb bu (am_zero_right w (zr_axis w hb))
  exact eq.symm.trans ((gen.2.2.1 x U old).trans (am_cancel w nh hx hw))

/-- A blank ordinate has no finite tangent. For any other point,
    return through the tangent lets a separating family include all
    representatives of the chosen point. -/
theorem br_minimum (w : rw_marked Q e o f M D P) (ch : BRScale Q e o n c d k r h b)
    (loop : BRLoop Q e o n c) (gen : BHOne Q e o n j c W)
    (smooth : ¬ FibreSingular Q e o k) (hw : am_mul Q e o h W V)
    (nj : ¬ SameRow Q j o) (bj : am_mul Q e o b j Y)
    (pt : BJPoint Q e o k a A) :
    ∃ S, BHClosed Q e o d k S ∧ S a A ∧ (¬ S V o ∨ ¬ S d Y) := by
  obtain ⟨hh,nh,hb,nb⟩ := br_units w ch
  have hn := ch.2.2.2.2.1
  rcases hs_row_cases w A o with blank|live
  · refine ⟨fun _ U => SameRow Q U o,?_,blank,.inr (aq_live w bj nb nj)⟩
    intro x U y T z Z left right _ line uo to'
    have xV := (br_blank w ch gen hw left).mp uo
    have yV := (br_blank w ch gen hw right).mp to'
    obtain ⟨_,_,_,_,_,_,hit⟩ := line
    have tan := (hit.resolve_left (fun sec => sec.1 (am_trans xV (am_rev yV)))).2
    exact False.elim (bp_contact_live w smooth left.2.2 tan uo)
  obtain ⟨x,hx⟩ := by_div w (zr_axis w hh) nh a
  obtain ⟨U,bu⟩ := by_div w (zr_axis w hb) nb A
  have old := (br_incidence w ch hx bu).1.mpr pt
  obtain ⟨S,closed,start,miss⟩ := gen.2.2.2.2.1 x U old
  obtain ⟨s,t,u,inv,horiz,vert⟩ := br_inverse w ch
  have nu : ¬ SameRow Q U o := fun uo => live ((am_zero w bu).mpr (.inr uo))
  have seed := br_start w inv loop pt ((horiz x a).mp hx) ((vert U A).mp bu) nu closed start
  refine ⟨_,br_pull w inv closed,seed,?_⟩
  rcases miss with no|no
  · exact .inl (fun yes => no (yes W o ((horiz W V).mp hw)
      ((vert o o).mp (am_zero_right w (zr_axis w hb)))))
  exact .inr (fun yes => no (yes n j ((horiz n d).mp hn) ((vert j Y).mp bj)))

#print axioms br_blank
#print axioms br_minimum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
