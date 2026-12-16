import MotionEntry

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
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace RankTest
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

/- Reversing the inputs produces the adjoint of the output even when
   neither input lies on the distinguished axis. -/
theorem cell_adjoint (F : X → X → X) (r : ReturnsAt (Entries F) e f o) (x y : X) :
    Adjoint (Links (Entries F)) e f (F x y) (F y x) := by
  have eq := exact_graph r (Q:=Links (Entries F)) (fun _ _ => Iff.rfl)
  exact compact_adjoint r.spine ((eq x y _).mp rfl) ((eq y x _).mp rfl)

/- For a single pair of transposed cells equal cubic labels need not
   identify their inputs. Three consecutive axial readings suffice. -/
theorem three_cells (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : Adjoint (Links (Entries F)) e f x y) (ne : x≠y)
    (xa : Plus (Links (Entries F)) e f x e a)
    (ab : Plus (Links (Entries F)) e f a e b) :
    F x e ≠ F e x ∨ F a e ≠ F e a ∨ F b e ≠ F e b := by
  let P := Links (Entries F)
  have p := r.spine
  have m := Seed.moves p.incidence p.moves
  have eq := exact_graph r (Q:=P) (fun _ _ => Iff.rfl)
  have test (u : X) : F u e = F e u ∨ F u e ≠ F e u :=
    axis_decision p (cell_adjoint F r u e).radial (cell_adjoint F r u e).1
  rcases test x with sx|nx
  · rcases test a with sa|na
    · rcases test b with sb|nb
      · have cubes {x y a u} (s : F x e = F e x) (j : Adjoint P e f x y)
            (l : Plus P e f x e a) (t : Plus P e f y e u) : CubeMatch P e a u :=
          ⟨F e x,extract_cube p (p.unit_pair j.radial) l ((eq x e _).mp s),
            extract_cube p (line_pair p (.inl rfl) j (p.unit_left j.1)) t ((eq e x _).mp rfl)⟩
        have succ {z} (rz : Radial P e z) := m.sum_exists p.origin rz (.inl rfl)
        obtain ⟨_,yu⟩ := succ h.1
        obtain ⟨_,uv⟩ := succ yu.1
        obtain ⟨_,bc⟩ := succ ab.1
        obtain ⟨_,vw⟩ := succ uv.1
        have au := h.add p (adjoint_unit p) xa yu
        have bv := au.add p (adjoint_unit p) ab uv
        have same := three_cubes p r.source.diagonal.tests.1.geometry.anchor ab uv bc vw
          (cubes sx h xa yu) (cubes sa au ab uv) (cubes sb bv bc vw)
        exact (ne (m.cancel p.origin (same ▸ m.commute p.origin xa) (m.commute p.origin yu))).elim
      exact .inr (.inr nb)
    exact .inr (.inl na)
  exact .inl nx

theorem unit_cell_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    (∃ x, Radial (Links (Entries F)) e x ∧ F x e ≠ F e x) ↔
      ∃ x y, Adjoint (Links (Entries F)) e f x y ∧ x≠y := by
  constructor
  · rintro ⟨x,_,n⟩
    exact ⟨_,_,cell_adjoint F r x e,n⟩
  rintro ⟨x,y,h,n⟩
  have p := r.spine
  have m := Seed.moves p.incidence p.moves
  obtain ⟨a,xa⟩ := m.sum_exists p.origin h.radial (.inl rfl)
  obtain ⟨b,ab⟩ := m.sum_exists p.origin xa.1 (.inl rfl)
  rcases three_cells F r h n xa ab with k|k|k
  · exact ⟨x,h.radial,k⟩
  · exact ⟨a,xa.1,k⟩
  exact ⟨b,ab.1,k⟩

theorem cell_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    (∃ x y, F x y ≠ F y x) ↔ ∃ x y, Adjoint (Links (Entries F)) e f x y ∧ x≠y := by
  constructor
  · rintro ⟨x,y,n⟩
    exact ⟨_,_,cell_adjoint F r x y,n⟩
  intro h
  obtain ⟨x,_,n⟩ := (unit_cell_iff F r).mpr h
  exact ⟨x,e,n⟩

#print axioms cell_adjoint
#print axioms three_cells
#print axioms unit_cell_iff
#print axioms cell_iff
end RankTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

