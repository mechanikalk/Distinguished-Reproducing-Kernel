import RHReciprocalReturn
import RHOperatorReturn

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- With reference coefficient one, a zero deleted coefficient would
    force the corresponding first root to be the unit. -/
theorem deleted_live (w : rw_marked Q e o f M D P) (ne : ¬ SameRow Q u e)
    (data : ∃ d, IntrinsicSum Q b d e ∧ am_mul Q e o u d e) :
    ¬ SameRow Q b o := by
  rintro bo
  obtain ⟨d,bd,ud⟩ := data
  have de := (an_group w).single ((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1
    ((ag_rows w bo am_refl am_refl).mp bd)
  exact ne (am_congr w (am_one_right w (ad_axis w ud)) ud am_refl (am_rev de))

/-- Taking first root −1 forces second root −n. Both one-sided deletions
    and their product are live. The shift is self-adjoint even though the
    two roots cannot be adjoints of one another when n differs from one. -/
theorem negative_split (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (neg : IntrinsicSum Q e l o) (pn : ro_positive Q e o n) (ne : ¬ SameRow Q n e)
    (data : SplitDeletion Q e o n e e x l v b h y z) :
    IntrinsicSum Q v n o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q h o ∧ ¬ SameRow Q y o ∧
      ¬ SameRow Q z o ∧ am_star Q e o z z ∧ ¬ am_star Q e o l v := by
  obtain ⟨rv,split,bd,hg,bh,r,t,ny,zx,rt⟩ := data
  have vn := ad_right w (an_group w) neg am_one_left split.1 am_zero_left
  have nn := ro_self w pn.1
  have ll := ro_difference w am_star_one am_star_zero neg
  have vv := ro_difference w nn am_star_zero (an_swap w vn)
  have real := (split_real w pin nn rv split).mpr (.inl ⟨ll,vv⟩)
  have le : ¬ SameRow Q l e := fun eq => am_one_live w
    (ro_proper w (ro_unit w).1 (ro_unit w).1 ((ag_rows w am_refl eq am_refl).mp neg)).1
  have ve : ¬ SameRow Q v e := fun eq => am_one_live w
    (ro_proper w (ro_unit w).1 pn.1 ((ag_rows w eq am_refl am_refl).mp vn)).1
  have nb := deleted_live w le bd
  have nh := deleted_live w ve hg
  have non := aq_live w bh nb nh
  have nz : ¬ SameRow Q z o := fun zero => aq_live w ny pn.2 non
    ((rc_add_zero w ((am_zero w zx).mpr (.inl zero))).mp rt)
  refine ⟨vn,nb,nh,non,nz,real,?_⟩
  intro star
  have vl := am_star_congr w star ll am_refl
  exact ne (an_unique w ((ag_rows w vl am_refl am_refl).mp vn) (an_swap w neg))

theorem oblique_unit_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (live : ¬ hs_form Q e o true (e,x) (e,y) o) :
    let R := Oblique Q e o true (e,x) (e,y)
    (∃ q t, hs_read Q e o true e x e y q t ∧ ObliqueReading Q e o f (e,x) (e,y) q t) ∧
    (FormAdjoint Q e o true R R ↔ ProjectorsCommute Q e o true (e,x) (e,y)) ∧
    (Contractive Q e o R ↔ ProjectorsCommute Q e o true (e,x) (e,y)) := by
  obtain ⟨q,t,read⟩ := hs_affine_compact w x y
  have laws := oblique_reading (A:=(e,x)) (B:=(e,y)) w pin read live
  obtain ⟨_,_,_,_,_,test,_,adj,_⟩ := id laws
  obtain ⟨comm,alt⟩ := compact_commute (A:=(e,x)) (B:=(e,y)) w pin read
  have iff : ProjectorsCommute Q e o true (e,x) (e,y) ↔ q = o :=
    (comm.trans alt).trans ⟨fun h => h.resolve_left live,fun h => .inr h⟩
  exact ⟨⟨q,t,read,laws⟩,adj.trans iff.symm,test.trans (adj.trans iff.symm)⟩

#print axioms deleted_live
#print axioms negative_split
#print axioms oblique_unit_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
