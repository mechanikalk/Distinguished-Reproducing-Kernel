import BSDChord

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


/-- The entire vertical fibre consists of the row of a given ordinate
    and its opposite. Both directions include the blank row. -/
theorem bsd_vertical (w : rw_marked Q e o f M D P)
    (point : FibrePoint Q e o c u y) :
    FibrePoint Q e o c u v ↔ SameRow Q y v ∨ IntrinsicSum Q y v o := by
  obtain ⟨k,j,uk,yy,kc⟩ := point
  constructor
  · rintro ⟨_,_,uc,vv,add⟩
    obtain ⟨_,uu,up⟩ := uc
    obtain ⟨_,sq,mul⟩ := id uk
    have eq := am_congr w up mul am_refl (am_congr w uu sq am_refl am_refl)
    have jj := (an_group w).single ((ag_rows w eq am_refl am_refl).mp add) kc
    exact rr_square_split w yy (am_move w vv am_refl am_refl jj)
  rintro (yv|yv)
  · exact ⟨k,j,uk,am_move w yy yv yv am_refl,kc⟩
  have ry := ad_axis w yy
  have rv := az_diff_axis w ry (am_null w) yv
  obtain ⟨_,prod,_⟩ := am_total w ry v
  obtain ⟨_,vv,_⟩ := am_total w rv v
  have left := ag_distrib w (an_swap w yv) prod yy (am_zero_right w ry)
  have right := ag_distrib w yv (aq_comm w prod rv) vv (am_zero_right w rv)
  exact ⟨k,j,uk,am_move w vv am_refl am_refl (an_unique w right left),kc⟩

/-- The common compact entry determines the ordinate-zero member.
    On that member the unit field separates the unsplit case. -/
theorem bsd_label (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (curve : BSDCubic Q e o K L i p n c)
    (xy : ap_value Q e o x y a) (eu : IntrinsicSum Q e a u) (xk : K x y k) :
    (BSDHidden Q K L x y ↔ IntrinsicSum Q k c o ∧ ¬ UnitField Q e o u) ∧
    (BSDHidden Q K L x y → ∀ b, FibrePoint Q e o b u o ↔ SameRow Q b c) := by
  obtain ⟨r,un⟩ := (an_group w).reversible.toProbeSum.total u n
  obtain ⟨j,_,_,xj,_,_,add,points,zero,rat,neg⟩ := curve.2 x y a u r xy eu un
  obtain ⟨_,_,uniq⟩ := (ac_total w x y).1
  have jk := am_trans (uniq j ((kc _ _ _).mp xj)) (am_rev (uniq k ((kc _ _ _).mp xk)))
  have sum := (ag_rows w jk am_refl am_refl).mp add
  have hit := fun (h : BSDHidden Q K L x y) => zero.mpr (.inr h)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h
    have oo := (points o).mp (hit h)
    exact ⟨(ag_rows w am_refl am_refl ((am_zero w oo).mpr (.inl am_refl))).mp sum,neg h⟩
  · rintro ⟨ko,nr⟩
    have pt := (points o).mpr (am_move w am_zero_left am_refl am_refl
      ((an_group w).single ko sum))
    exact (zero.mp pt).resolve_left (fun ro => nr ((rat pt).mpr ro))
  intro h b
  refine ⟨fun pt => fibre_unique w pt (hit h) am_refl am_refl,?_⟩
  intro bc
  obtain ⟨_,_,cu,oo,ac⟩ := hit h
  exact ⟨_,_,cu,oo,(ag_rows w am_refl (am_rev bc) am_refl).mp ac⟩

/-- The two measured ordinates at the unit miss its opposite even
    though it lies on the very same vertical and is rational. -/
theorem bsd_missed (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (en : IntrinsicSum Q e n q) (chord : BSDChord Q e o K L i p n q c) :
    ∃ v, UnitField Q e o v ∧ IntrinsicSum Q q v o ∧ FibrePoint Q e o c e v ∧
      ¬ IntrinsicSum Q e n v ∧ ¬ ProbeTrace Q e o K L i o p v := by
  obtain ⟨_,_,_,_,_,_,rq,_,_,_,point,_,_,live,_⟩ := chord
  obtain ⟨v,qv⟩ := (an_group w).reversible.onto q o
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ne : ¬ SameRow Q q v := fun eq =>
    live (ri_half_unique w ((ag_rows w am_refl (am_rev eq) am_refl).mp qv) (zero o).1 am_refl)
  refine ⟨v,(field_rational w).mpr (zr_neg w ((field_rational w).mp rq) qv),qv,
    (bsd_vertical w point).mpr (.inr qv),fun ev => ne ((an_group w).single en ev),?_⟩
  intro trace
  have qz := (hj_trace (d:=o) w kc lc hi hp pn am_zero_left en).mp trace
  exact ne ((an_group w).single (zero q).2 qz)

#print axioms bsd_vertical
#print axioms bsd_label
#print axioms bsd_missed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
