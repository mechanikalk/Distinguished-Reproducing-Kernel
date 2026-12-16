import ReturnPermutation

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- The two axial point tests suffice to construct a permutation graph.
   Equality of arbitrary points need not be decidable. -/
theorem axis_swap (p : Spine Q e f o) (ra : Radial Q e a) (rb : Radial Q e b) (ne : a≠b) :
    ∃ D : X → X → Prop, Covers D ∧ RigidMap D ∧ (∀ x y, D x y → D y x) ∧
      D a b ∧ ∀ z, z≠a → z≠b → D z z := by
  let D : X → X → Prop := fun x y =>
    (x=a ∧ y=b) ∨ (x=b ∧ y=a) ∨ (x≠a ∧ x≠b ∧ x=y)
  have total : ∀ x, ∃ y, D x y := by
    intro x
    rcases axis_point_cases p ra x with xa|xa
    · exact ⟨_,.inl ⟨xa,rfl⟩⟩
    rcases axis_point_cases p rb x with xb|xb
    · exact ⟨_,.inr (.inl ⟨xb,rfl⟩)⟩
    exact ⟨_,.inr (.inr ⟨xa,xb,rfl⟩)⟩
  have flip : ∀ x y, D x y → D y x := by
    rintro x y (⟨h,c⟩|⟨h,c⟩|⟨h,c,rfl⟩)
    · exact .inr (.inl ⟨c,h⟩)
    · exact .inl ⟨c,h⟩
    exact .inr (.inr ⟨h,c,rfl⟩)
  have single : ∀ {x y z}, D x y → D x z → y=z := by
    rintro x y z (⟨h,c⟩|⟨h,c⟩|⟨h,c,d⟩) (⟨u,v⟩|⟨u,v⟩|⟨u,v,w⟩)
    · exact c.trans v.symm
    · exact (ne (h.symm.trans u)).elim
    · exact (u h).elim
    · exact (ne (u.symm.trans h)).elim
    · exact c.trans v.symm
    · exact (v h).elim
    · exact (h u).elim
    · exact (c u).elim
    exact d.symm.trans w
  refine ⟨D,⟨total,?_⟩,⟨single,fun h k => single (flip _ _ h) (flip _ _ k)⟩,
    flip,.inl ⟨rfl,rfl⟩,fun _ za zb => .inr (.inr ⟨za,zb,rfl⟩)⟩
  intro y
  obtain ⟨x,h⟩ := total y
  exact ⟨x,flip _ _ h⟩

/- The polar partner of the unit has a zero comparison with it.
   A point that reads differently in the two orders cannot have that
   same zero. Interchanging these points fixes both distinguished marks
   and changes a triple even when the output is transformed too. -/
theorem marked_swap (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) :
    let K := Entries F
    ∃ D : X → X → Prop, Covers D ∧ RigidMap D ∧ (∀ x y, D x y → D y x) ∧
      D o o ∧ D e e ∧ ¬ Corresponds D K K := by
  intro K
  obtain ⟨a,ra,ao,ae,asym⟩ := swap_points F r cp
  obtain ⟨b,rb,eb⟩ := redo_partner F r
  have edge := (zero_cell F r _ _).mp eb
  have bo : b≠o := fun q => r.spine.origin e (q ▸ r.spine.symmetric edge)
  have be : b≠e := fun q =>
    Polar.clean r.spine r.source.diagonal.tests.1.geometry.anchor e (q ▸ edge)
  have ea : F e a ≠ o := fun h =>
    asym (((zero_cell F r _ _).mpr (r.spine.symmetric ((zero_cell F r _ _).mp h))).trans h.symm)
  have ba : b≠a := fun q => ea (q ▸ eb)
  obtain ⟨D,c,m,inv,swap,fix⟩ := axis_swap r.spine rb ra ba
  have doo := fix o (Ne.symm bo) (Ne.symm ao)
  have dee := fix e (Ne.symm be) (Ne.symm ae)
  exact ⟨D,c,m,inv,doo,dee,fun h => ea ((h.2 dee swap doo).mp eb)⟩

#print axioms axis_swap
#print axioms marked_swap

end SymReturn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

