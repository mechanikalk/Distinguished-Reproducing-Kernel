import OrbitReport
import OrbitCompose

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

namespace OrbitTest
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


/- The two point carriers may have unrelated representations. -/
def Between (F : X → X → X) (G : Y → Y → Y) (C : X → Y → Prop) :=
  (∀ x, ∃ p, C x p) ∧ (∀ p, ∃ x, C x p) ∧
  ∀ {x y z p q t}, C x p → C y q → C z t → (F x y=z ↔ G p q=t)

variable {F : X → X → X} {G : Y → Y → Y} {C E : X → Y → Prop} {m n p q' : Y}

theorem to_tested_frame (a : Test F e f o) : Fibres.FrameTest (Entries F) e f o := by
  have v := (SymmetryTest.criterion F).mp ((criterion F).mp a)
  have t := (MotionTest.criterion F).mp ((RankTest.criterion F).mp v)
  exact Marks.to_frame.mp ((ReflectionTest.criterion F).mp t)

theorem between_exists (a : Test F e f o) (b : Test G l m n) :
    ∃ C, Between F G C := by
  obtain ⟨C,u,v,h⟩ := Fibres.unique_function (to_tested_frame a) (to_tested_frame b)
  exact ⟨C,u,v,fun t s w => (h _ _ _ _ t s).1 _ _ w⟩

theorem opposite_between (c : Between F G C) : Between G F (Reverse C) :=
  ⟨c.2.1,c.1,fun u v w => (c.2.2 u v w).symm⟩

theorem target_action (c : Between F G C) (h : Between F G E) :
    Corresponds (fun p q => ∃ x, C x p ∧ E x q) (Entries G) (Entries G) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p
    obtain ⟨x,xp⟩ := c.2.1 p
    obtain ⟨q,xq⟩ := h.1 x
    exact ⟨q,x,xp,xq⟩
  · intro q
    obtain ⟨x,xq⟩ := h.2.1 q
    obtain ⟨p,xp⟩ := c.1 x
    exact ⟨p,x,xp,xq⟩
  rintro _ _ _ _ _ _ ⟨_,u,u'⟩ ⟨_,v,v'⟩ ⟨_,w,w'⟩
  exact (c.2.2 u v w).symm.trans (h.2.2 u' v' w')

theorem after_between (c : Between F G C) {H : Y → Y → Prop}
    (d : Corresponds H (Entries G) (Entries G)) :
    Between F G (fun x y => ∃ p, C x p ∧ H p y) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨p,h⟩ := c.1 x
    obtain ⟨u,v⟩ := d.1.1 p
    exact ⟨u,p,h,v⟩
  · intro u
    obtain ⟨p,h⟩ := d.1.2 u
    obtain ⟨x,z⟩ := c.2.1 p
    exact ⟨x,p,z,h⟩
  rintro _ _ _ _ _ _ ⟨_,u,u'⟩ ⟨_,v,v'⟩ ⟨_,w,w'⟩
  exact (c.2.2 u v w).trans (d.2 u' v' w')

theorem relates_marks (r : ReturnsAt (Entries F) e f o) (s : ReturnsAt (Entries G) l m n)
    (c : Between F G C) : C o n ∧ C e l ∧
      ∀ x p, C x p → (Radial (Links (Entries F)) e x ↔ Radial (Links (Entries G)) l p) := by
  have d := ReflectionTest.compare_edges F G C c.1 c.2.1 (fun _ _ _ _ _ _ => c.2.2)
  obtain ⟨u,h⟩ := c.1 o
  have z : C o n := s.spine.pin ((d.origin h).mp r.spine.origin) ▸ h
  obtain ⟨q,k⟩ := c.1 e
  have eq : G n n=q := (c.2.2 z z k).mp (first_row F r o)
  have w : C e l := (eq.symm.trans (first_row G s n)) ▸ k
  refine ⟨z,w,?_⟩
  intro x p xp
  constructor
  · intro rx
    obtain ⟨_,j,_,v⟩ := d.ray w rx
    exact (s.spine.axis v (d.same_row xp j)).symm ▸ v
  intro rp
  obtain ⟨_,j,_,v⟩ := d.flip.ray w rp
  exact (r.spine.axis v (d.flip.same_row xp j)).symm ▸ v

#print axioms Between
#print axioms to_tested_frame
#print axioms between_exists
#print axioms opposite_between
#print axioms target_action
#print axioms after_between
#print axioms relates_marks
end OrbitTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
