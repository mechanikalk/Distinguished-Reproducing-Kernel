import EdgeAlign
import EdgeMotion
import EdgeReport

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

namespace EdgeTest
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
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

variable {F : X → X → X}

theorem mark_test (h : ReflectsAt K e f x y) :
    (Links K x e ↔ Links K y f) ∧ (Links K y e ↔ Links K x f) := by
  have m : LineMotion (Links K) Eq :=
    ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by rintro _ _ rfl _; exact Iff.rfl⟩
  exact h Eq Eq e f ⟨m,m,by rintro _ _ _ _ rfl rfl _; exact ⟨Iff.rfl,Iff.rfl⟩⟩ rfl rfl

theorem second_live (t : LocalEdges K e f) (ne : ¬ Origin (Links K) e) :
    ¬ Origin (Links K) f := by
  intro z
  apply ne
  intro x q
  obtain ⟨_,_,u,_⟩ := t x e (links_swap q)
  exact z _ (links_swap ((mark_test u).1.mp (links_swap q)))

/- The local test mentions only incident pairs. An isolated point
   has empty readings at both marks and so reflects to itself. -/
theorem everywhere (h : Reports K e o) (t : LocalEdges K e f) (x : X) :
    ∃ y, ReflectsAt K e f x y := by
  rcases visible h x with z|⟨a,q⟩
  · have silent (u v : X) : Links K x u ↔ Links K x v :=
      ⟨fun g => (z _ g).elim,fun g => (z _ g).elim⟩
    exact ⟨x,fun _ _ _ _ _ _ _ => ⟨silent _ _,silent _ _⟩⟩
  obtain ⟨_,_,a,_,_⟩ := t x a q
  exact ⟨_,a⟩

/- A choice made at one edge cannot change the row measured at
   another edge, even if their other endpoints have no relation. -/
theorem patch_row (h : Reports K e o) (g : OrbitEquation K e f o)
    (t : LocalEdges K e f) (a : ReflectsAt K e f x y) (b : ReflectsAt K e f x z) :
    SameRow (Links K) y z := by
  obtain ⟨ho,_,cov,orient,ne⟩ := report_facts h
  have cf := cover_at cov orient ho (fun _ => zero_only h) (second_live t ne)
  have silent (v w : X) : Links K v o ↔ Links K w o :=
    ⟨fun q => (ho _ (links_swap q)).elim,fun q => (ho _ (links_swap q)).elim⟩
  have eq : PathEquation K e f o (JointStop K e f o) := g
  apply eq.joint
  · intro u ru
    rcases cov u ⟨_,ru,fun _ => Iff.rfl⟩ with rfl|⟨M,N,m,eu⟩
    · exact silent _ _
    obtain ⟨v,fv⟩ := m.1.1 f
    exact (a _ _ _ _ m eu fv).2.trans (b _ _ _ _ m eu fv).2.symm
  intro v rv
  rcases cf v ⟨_,rv,fun _ => Iff.rfl⟩ with rfl|⟨M,N,m,fv⟩
  · exact silent _ _
  obtain ⟨u,eu⟩ := m.1.1 e
  exact (a _ _ _ _ m eu fv).1.symm.trans (b _ _ _ _ m eu fv).1

#print axioms mark_test
#print axioms second_live
#print axioms everywhere
#print axioms patch_row

end EdgeTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
