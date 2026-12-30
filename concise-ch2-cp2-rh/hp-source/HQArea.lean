import HNReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b g i j m q u v y z : X}
variable {K L : X → X → X → Prop}

/-- Each cover multiplies the area and the endpoint norm by the
    same positive reading. Keep one representative for both. -/
theorem hq_area (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (col : Columns Q e o (Gaussian Q e o i) K L z q u a v g) :
    ∃ m, NormAt Q e o q m ∧ ro_positive Q e o m ∧ Area Q e o u a v g m := by
  have eq : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  suffices Gaussian Q e o i q ∧ Aligned Q e u ∧ Aligned Q e a ∧ Aligned Q e v ∧
      Aligned Q e g ∧ ∃ m, NormAt Q e o q m ∧ ro_positive Q e o m ∧ Area Q e o u a v g m
      from this.2.2.2.2.2
  refine col (fun q u a v g => Gaussian Q e o i q ∧ Aligned Q e u ∧ Aligned Q e a ∧
    Aligned Q e v ∧ Aligned Q e g ∧
    ∃ m, NormAt Q e o q m ∧ ro_positive Q e o m ∧ Area Q e o u a v g m) ?_ ?_
  · exact ⟨(unit_one w hi).1,am_unit,am_unit,am_null w,am_unit,e,
      ⟨e,am_star_one,am_one_left⟩,ro_unit w,e,o,am_one_left,am_zero_left,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1⟩
  rintro q u a v g b n x j y k ⟨hq,ru,ra,rv,rg,m,qm,pm,area⟩ edge one two
  obtain ⟨pos,_,p,hp,pq,pn⟩ := gap_count w hi eq k' l' edge
  have hb := gaussian_mul w hi hp.1 hq pq
  obtain ⟨d,bd,_⟩ := gaussian_norm w hi hb
  have nm := norm_mul w pn qm pq bd
  obtain ⟨rx,rj⟩ := norm_step_axes w ru ra one
  obtain ⟨ry,rk⟩ := norm_step_axes w rv rg two
  exact ⟨hb,rx,rj,ry,rk,d,bd,⟨ro_product w pos.1 pm.1 nm,aq_live w nm pos.2 pm.2⟩,
    area_step w ru ra rv rg one two area nm⟩

/-- The two final readings test the same sum against v and g.
    A live area prevents both tests from having a blank multiplier. -/
theorem hq_double (w : rw_marked Q e o f M D P)
    (rv : Aligned Q e v) (rg : Aligned Q e g)
    (area : Area Q e o u a v g m) (live : ¬ SameRow Q m o)
    (cu : Combination Q e o v b u v y) (ch : Combination Q e o v b a g j) :
    (SameRow Q y o ∧ IntrinsicSum Q m j o) ↔ IntrinsicSum Q u b o := by
  refine ⟨?_,fun neg => double_column w rv neg area cu ch⟩
  rintro ⟨yo,mj⟩
  obtain ⟨_,_,vu,bv,first⟩ := cu
  obtain ⟨_,_,va,bg,second⟩ := ch
  obtain ⟨_,_,ug,va',old⟩ := area
  have join := (ag_rows w (am_congr w va va' am_refl am_refl) am_refl am_refl).mp second
  have gone := an_swap w (az_rotate w (an_swap w join) old (an_swap w mj))
  have grp := an_group w
  obtain ⟨t,ub⟩ := grp.reversible.toProbeSum.total u b
  obtain ⟨_,vt,_⟩ := am_total w rv t
  obtain ⟨_,gt,_⟩ := am_total w rg t
  have zero := ag_distrib w ub vu (aq_comm w bv rv) vt
  have other := ag_distrib w ub (aq_comm w ug rg) (aq_comm w bg rg) gt
  have blank : SameRow Q t o := by
    rcases (am_zero w vt).mp (am_trans (grp.single zero first) yo) with vo|to'
    · rcases (am_zero w gt).mp (grp.single other gone) with go|to'
      · have left := (am_zero w va').mpr (.inl vo)
        have right := (am_zero w ug).mpr (.inr go)
        exact (live (am_trans ((rc_add_zero w left).mp (an_swap w old)) right)).elim
      exact to'
    exact to'
  exact (ag_rows w am_refl am_refl blank).mp ub

#print axioms hq_area
#print axioms hq_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
