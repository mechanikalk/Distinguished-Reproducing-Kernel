import RankCell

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


/- Moving the argument of a unit-column comparison by the affine shift
   realizes a phase i as a label, since (i†)³ = i. -/
theorem phase_column (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (g : Generator (Links (Entries F)) e i) :
    ∃ x, Radial (Links (Entries F)) e x ∧ F x e = i := by
  have d := r.source.diagonal.tests
  have p := r.spine
  have anc := d.1.geometry.anchor
  have comm : Abelian (Links (Entries F)) e f := fun {_ _ _} h => dilation_order p anc d.2 h
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨j,h,m,z⟩ := generator_phase p anc comm g
  obtain ⟨x,hx⟩ := ops.solve p.origin (.inl rfl) h.1
  obtain ⟨_,jj⟩ := p.product h.1 h.1
  obtain ⟨_,cu⟩ := p.product (product_axis jj) h.1
  have neg := Cartesian.phase_square p (phase_reverse p h m z) jj
  have eq := ops.cancel p.origin (p.right_dist neg (p.unit_left h.1) cu
    (p.times_zero_left h.1)) (ops.commute p.origin z)
  have tab := exact_graph r (Q:=Links (Entries F)) (fun _ _ => Iff.rfl)
  have mul := p.incidence.projective_times p.moves
  exact ⟨x,((p.incidence.projective_plus p.moves _ _ _).mpr hx).2.1,
    (tab x e i).mpr ⟨_,p.unit_form hx,_,(mul _ _ _).mpr jj,(mul _ _ _).mpr (eq ▸ cu)⟩⟩

theorem loop_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o) (x y : X) :
    F (F x y) (F y x) = o ↔ Generator (Links (Entries F)) e (F x y) := by
  have d := r.source.diagonal.tests
  have p := r.spine
  have anc := d.1.geometry.anchor
  have tab := exact_graph r (Q:=Links (Entries F)) (fun _ _ => Iff.rfl)
  have edge := compact_zero p anc ((tab (F x y) (F y x) _).mp rfl)
  have t := cell_adjoint F r x y
  constructor
  · intro h
    exact (generator_edge d).mpr ⟨_,(projective_star_iff p).mpr (adjoint_conjugate p anc t),
      edge.mp (h.symm ▸ p.origin)⟩
  intro g
  obtain ⟨_,a,b⟩ := (generator_edge d).mp g
  have eq := adjoint_unique p ((conjugate_iff p anc).mp ((projective_star_iff p).mp a)) t
  exact p.pin (edge.mpr (eq ▸ b))

theorem phase_labels (F : X → X → X) (r : ReturnsAt (Entries F) e f o) (i : X) :
    Generator (Links (Entries F)) e i ↔
      ∃ x, Radial (Links (Entries F)) e x ∧ F x e = i ∧ F (F x e) (F e x) = o := by
  constructor
  · intro g
    obtain ⟨x,rx,h⟩ := phase_column F r g
    exact ⟨x,rx,h,(loop_iff F r x e).mpr (h.symm ▸ g)⟩
  rintro ⟨x,_,rfl,h⟩
  exact (loop_iff F r x e).mp h

theorem centre_loop (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    CentreRoots (Entries F) ↔ ∃ x, F (F x e) (F e x) = o := by
  have d := r.source.diagonal.tests
  constructor
  · intro roots
    obtain ⟨_,i,g⟩ := phase_tests_iff.mp ((centre_roots_iff r.source).mp roots)
    obtain ⟨x,_,_,loop⟩ := (phase_labels F r i).mp g
    exact ⟨x,loop⟩
  rintro ⟨x,loop⟩
  exact (centre_roots_iff r.source).mpr
    (phase_tests_iff.mpr ⟨d,_,(loop_iff F r x e).mp loop⟩)

theorem any_loop (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    CentreRoots (Entries F) ↔ ∃ x y, F (F x y) (F y x) = o := by
  constructor
  · intro roots
    obtain ⟨x,h⟩ := (centre_loop F r).mp roots
    exact ⟨x,e,h⟩
  rintro ⟨x,y,h⟩
  exact (centre_roots_iff r.source).mpr
    (phase_tests_iff.mpr ⟨r.source.diagonal.tests,_,(loop_iff F r x y).mp h⟩)

#print axioms phase_column
#print axioms loop_iff
#print axioms phase_labels
#print axioms centre_loop
#print axioms any_loop
end RankTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
