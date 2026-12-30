import BXReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n q x y z U V : X}

/-- The horizontal tangent over the blank abscissa returns that row.
    Every representative of it is a possible third abscissa. -/
theorem by_finite_third (w : rw_marked Q e o f M D P)
    (pt : BJPoint Q e o e x U) (xo : SameRow Q x o) (yo : SameRow Q y o) :
    BJThird Q e o e x U y V z ↔ SameRow Q z o := by
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  have xy := (ag_rows w (am_rev xo) (am_rev yo) am_refl).mp oo
  have same := am_trans xo (am_rev yo)
  have flat : BPContact Q e o o x U :=
    ⟨o,o,o,o,am_move w am_zero_left (am_rev xo) (am_rev xo) am_refl,oo,oo,am_zero_left,oo⟩
  constructor
  · rintro ⟨m,l,u,add,lz,mm,line⟩
    have hit := (line.resolve_left (fun chord => chord.1 same)).2
    have smooth : ¬ FibreSingular Q e o e :=
      fun bad => am_one_live w ((fibre_singular w).mp bad)
    have live := bp_contact_live w smooth pt.2.2 hit
    obtain ⟨_,_,_,uniq⟩ := bp_slope_contact w pt.1 pt.2.1 live
    have mo := am_trans (am_rev (uniq m hit)) (uniq o flat)
    have lo := (an_group w).single add xy
    exact am_trans ((rc_add_zero w lo).mp (an_swap w lz)) ((am_zero w mm).mpr (.inl mo))
  intro zo
  exact ⟨o,o,o,xy,(ag_rows w am_refl (am_rev zo) am_refl).mp oo,am_zero_left,
    .inr ⟨same,flat⟩⟩

/-- At constant one the two ordinates above zero form a closed
    family, while the measured point (2,3) lies outside it. -/
theorem by_finite (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q) :
    BJPoint Q e o e o e ∧ BJPoint Q e o e n q ∧
    BHClosed Q e o e e (fun x _ => SameRow Q x o) ∧
    (∀ x y, BJPoint Q e o e x y → SameRow Q x o →
      SameRow Q y e ∨ IntrinsicSum Q e y o) ∧ ¬ SameRow Q n o := by
  have re := zr_whole w (.inl (count_one w))
  have rn := zr_add w re re two
  have rq := zr_add w re rn en
  obtain ⟨c,cube,_⟩ := denominator_cube w (zr_axis w rn)
  obtain ⟨j,qq,_⟩ := am_total w (zr_axis w rq) q
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  refine ⟨⟨zr_whole w (.inl (rc_null am_refl)),re,o,e,
    ⟨o,am_zero_left,am_zero_left⟩,am_one_left,oe⟩,
    ⟨rn,rq,c,j,cube,qq,bsd_eight w two (an_swap w en) cube qq⟩,?_,?_,ri_two_live w two⟩
  · intro x U y V z Z pt _ _ line xo yo
    exact (by_finite_third w pt xo yo).mp line
  rintro x y ⟨_,_,_,_,xc,yy,add⟩ xo
  have ce := (hs_cube_zero w xc).mpr xo
  have eq := (an_group w).single ((ag_rows w ce am_refl am_refl).mp add) oe
  rcases rr_square_split w (am_move w yy am_refl am_refl eq) am_one_left with ye|ye
  · exact .inl ye
  exact .inr (an_swap w ye)

#print axioms by_finite_third
#print axioms by_finite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
