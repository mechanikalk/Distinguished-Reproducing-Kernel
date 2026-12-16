import JointHullRadius

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)


open Positive ReversalAxis
variable {D M N U V : X → X → Prop}

open ScriptSign
variable {S : X → Prop}

/-- A reciprocal polar point is unique up to the original incidence
    rows. Neither the carrier nor the table has been quotiented. -/
theorem joint_hull_row (r : ReturnsAt K e f o) (m : Partner K x y)
    (c : OppositeContact (Links K) x y) (n : Partner K x z)
    (d : OppositeContact (Links K) x z) : SameRow (Links K) y z := by
  have p := r.spine
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  obtain ⟨_,_,yy,_⟩ := pair_value p y y
  obtain ⟨_,_,zz,_⟩ := pair_value p z z
  obtain ⟨sy,ia⟩ := joint_hull_scale r m c xx yy
  obtain ⟨sz,ja⟩ := joint_hull_scale r n d xx zz
  obtain ⟨ni,na⟩ := live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr ia) p.unit
  obtain rfl := p.cancel_right na ia ja
  obtain ⟨_,mn⟩ := script_sign_linked_scale r sy.1 ni
  intro t
  obtain ⟨_,st⟩ := mn.2.1.2.1 t
  exact (mn.link sy st).symm.trans (mn.link sz st)

/-- Passing to the reciprocal interchanges the outer comparison with
    the first radial hull. -/
theorem joint_hull_beyond (r : ReturnsAt K e f o) (m : Partner K x y)
    (c : OppositeContact (Links K) x y) :
    Range.Hull K (Growth.Stage K 1) y ↔ Beyond (Links K) x := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  obtain ⟨_,_,yy,_⟩ := pair_value p y y
  have mul := (joint_hull_scale r m c xx yy).2
  have nz := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr mul) p.unit).2
  have h := norm_mul_iff p (unit_central ab) (diagonal_square p anc xx) nz
    (ab mul) (p.unit_right xx.1)
  exact (joint_hull_radius r yy).trans (h.symm.trans (unit_ge p anc ab xx).symm)

/-- Reconstruction on two charts is exactly the unit comparison test.
    The right hand side has no marked input. -/
theorem joint_hull_coverage (r : ReturnsAt K e f o) :
    UnitCoverage (Links K) ↔
    ∀ x, Range.Hull K (Growth.Stage K 1) x ∨
      ∃ y, Range.Hull K (Growth.Stage K 1) y ∧ Partner K x y ∧
        OppositeContact (Links K) x y := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  constructor
  · intro cov x
    obtain ⟨_,_,xx,_⟩ := pair_value p x x
    rcases cov x with small|unit|large
    · exact .inl ((joint_hull_radius r xx).mpr ((unit_less p anc xx).mp small).1)
    · exact .inl ((joint_hull_radius r ((pole_pair p anc x).mp unit)).mpr
        (norm_refl p (.inl rfl)))
    have nx := (diagonal_live p xx).mpr
      (let ⟨_,sq,gap⟩ := exterior_gap p anc large.1 xx
       exterior_live p sq gap)
    obtain ⟨y,m,c⟩ := joint_hull_polar r nx
    exact .inr ⟨y,(joint_hull_beyond r m c).mpr large.1,m,c⟩
  intro read x
  rcases contact_split p anc x with unit|miss
  · exact .inr (.inl unit)
  rcases read x with early|⟨_,early,m,c⟩
  · obtain ⟨_,_,xx,_⟩ := pair_value p x x
    exact .inl ((unit_less p anc xx).mpr
      ⟨(joint_hull_radius r xx).mp early,fun eq => miss ((unit_boundary p anc xx).mpr eq)⟩)
  exact .inr (.inr ⟨(joint_hull_beyond r m c).mp early,miss⟩)

#print axioms joint_hull_row
#print axioms joint_hull_beyond
#print axioms joint_hull_coverage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
