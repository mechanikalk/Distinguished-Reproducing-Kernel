import SurvivalSelection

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


/- Even when equality on the entire carrier is not stable, a single
   axial point can be distinguished from every other point. -/
theorem axis_point_cases (p : Spine Q e f o) (ra : Radial Q e a) (x : X) :
    x=a ∨ x≠a := by
  obtain ⟨i,j,h⟩ := p.cover x
  obtain ⟨u,v,g⟩ := p.cover a
  have eq (b : x=a) : i=u ∧ j=v := by
    subst x
    exact p.incidence.coords p.moves h g (fun _ => Iff.rfl)
  rcases axis_split p h.1 g.1 with rfl|ne
  · rcases axis_split p h.2.1 g.2.1 with rfl|ne
    · exact .inl (p.frame.axis ra (p.labels h g))
    exact .inr (fun b => ne (eq b).2)
  exact .inr (fun b => ne (eq b).1)

theorem swap_points (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) : ∃ a, Radial (Links (Entries F)) e a ∧ a≠o ∧ a≠e ∧ F a e ≠ F e a := by
  obtain ⟨b,ne⟩ := ordered_witness F r ((SymmetryTest.axis_iff F r).mp (pair_rows_all r cp))
  obtain ⟨a,ra,neq⟩ := (unit_cell_iff F r).mpr ⟨_,_,cell_adjoint F r b e,ne⟩
  have oe : F o e = e := r.1.1 e
  have adj := cell_adjoint F r o e
  rw [oe] at adj
  have eo := adjoint_unique r.spine adj (adjoint_unit r.spine)
  exact ⟨a,ra,fun az => neq (az.symm ▸ oe.trans eo.symm),fun ae => neq (by rw [ae]),neq⟩

/- The transposition is total and single-valued. Its converse is itself.
   No representatives are selected from an existence statement. -/
theorem transposition (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) :
    ∃ D : X → X → Prop, (∀ x, ∃ y, D x y) ∧ (∀ x y, D x y → D y x) ∧
      (∀ x y z, D x y → D x z → y=z) ∧ D o o ∧ ∃ x y, D x y ∧ F x y ≠ F y x := by
  obtain ⟨a,ra,no,ne,h⟩ := swap_points F r cp
  let D : X → X → Prop := fun x y =>
    (x=a ∧ y=e) ∨ (x=e ∧ y=a) ∨ (x≠a ∧ x≠e ∧ x=y)
  have oe : o≠e := fun b => r.spine.unit (b ▸ r.spine.origin)
  refine ⟨D,?_,?_,?_,.inr (.inr ⟨Ne.symm no,oe,rfl⟩),a,e,.inl ⟨rfl,rfl⟩,h⟩
  · intro x
    rcases axis_point_cases r.spine ra x with xa|xa
    · exact ⟨_,.inl ⟨xa,rfl⟩⟩
    rcases axis_point_cases r.spine (.inl rfl) x with xe|xe
    · exact ⟨_,.inr (.inl ⟨xe,rfl⟩)⟩
    exact ⟨_,.inr (.inr ⟨xa,xe,rfl⟩)⟩
  · rintro x y (⟨b,c⟩|⟨b,c⟩|⟨b,c,rfl⟩)
    · exact .inr (.inl ⟨c,b⟩)
    · exact .inl ⟨c,b⟩
    exact .inr (.inr ⟨b,c,rfl⟩)
  rintro x y z (⟨b,c⟩|⟨b,c⟩|⟨b,c,d⟩) (⟨u,v⟩|⟨u,v⟩|⟨u,v,w⟩)
  · exact c.trans v.symm
  · exact (ne (b.symm.trans u)).elim
  · exact (u b).elim
  · exact (ne (u.symm.trans b)).elim
  · exact c.trans v.symm
  · exact (v b).elim
  · exact (b u).elim
  · exact (c u).elim
  exact d.symm.trans w

#print axioms axis_point_cases
#print axioms swap_points
#print axioms transposition

/- When tests return data, the very same transposition has a function
   presentation. The preceding theorem only needs propositional cases. -/
theorem transposition_map (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (dec : ∀ x y : X, Decidable (x=y)) :
    ∃ g : X → X, (∀ x, g (g x)=x) ∧ g o=o ∧ ∃ x y, F x y ≠ F (g x) (g y) := by
  obtain ⟨a,ra,no,ne,h⟩ := swap_points F r cp
  letI : DecidableEq X := dec
  let g : X → X := fun x => if x=a then e else if x=e then a else x
  have ga : g a = e := if_pos rfl
  have ge : g e = a := (if_neg (Ne.symm ne)).trans (if_pos rfl)
  have fixed (x : X) (xa : x≠a) (xe : x≠e) : g x = x :=
    (if_neg xa).trans (if_neg xe)
  have oe : o≠e := fun b => r.spine.unit (b ▸ r.spine.origin)
  refine ⟨g,?_,fixed o (Ne.symm no) oe,a,e,by rw [ga,ge]; exact h⟩
  intro x
  rcases axis_point_cases r.spine ra x with rfl|xa
  · rw [ga,ge]
  rcases axis_point_cases r.spine (.inl rfl) x with rfl|xe
  · rw [ge,ga]
  rw [fixed x xa xe,fixed x xa xe]

#print axioms transposition_map

end SymReturn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

