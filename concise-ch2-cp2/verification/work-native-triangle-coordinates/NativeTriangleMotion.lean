import NativeTriangleLeft
import NativeTriangleRight

/-! A comparison-preserving motion matches every pair under every dilation probe. Rigidity compares such a motion with a radial incidence motion on two points of one ray. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


def ProbeSymmetry (Q D : X → X → Prop) :=
  (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
    ∀ {x y u v}, D x u → D y v → SameProbes Q x y u v

def RayRigidity (Q : X → X → Prop) (e i : X) :=
  ∀ D M, Bridge Q Q D → (∀ {x y}, D x y → Radial Q x y) → ProbeSymmetry Q M →
    (∃ a, D e a ∧ M e a) → (∃ b, D i b ∧ M i b) →
    ∀ {x y z}, Radial Q e x → D x y → M x z → y=z

def RigidFrame (Q : X → X → Prop) (e i : X) :=
  PhaseImage Q e i ∧ RayRigidity Q e i

theorem probe_symmetry_iff (p : Spine Q e f o) :
    ProbeSymmetry Q D ↔ Transport (Projective.pairing Q e) D := by
  refine ⟨fun m => ⟨m.1,m.2.1,fun a b => probe_pair p (m.2.2 a b)⟩,fun m =>
    ⟨m.1,m.2.1,?_⟩⟩
  intro x y u v l r
  obtain ⟨_,_,g,_⟩ := pair_value p x y
  exact (probe_equal p g ((m.2.2 l r _).mp g)).mpr rfl

theorem probe_form_iff (p : Spine Q e f o) :
    ProbeSymmetry Q D ↔ Transport (Projective.form Q e true) D := by
  refine (probe_symmetry_iff p).trans ⟨fun m => ⟨m.1,m.2.1,?_⟩,fun m => ⟨m.1,m.2.1,?_⟩⟩
  · intro _ _ _ _ l r z
    exact exists_congr fun _ => and_congr (m.2.2 l r _) Iff.rfl
  intro x y u v l r z
  obtain ⟨_,_,⟨_,a,s⟩,_⟩ := form_value p true x y
  obtain ⟨_,b,t⟩ := (m.2.2 l r _).mp ⟨_,a,s⟩
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin
    ((p.incidence.projective_plus p.moves _ _ _).mp s) ((p.incidence.projective_plus p.moves _ _ _).mp t)
  exact ⟨fun k => pair_unique p a k ▸ b,fun k => pair_unique p b k ▸ a⟩

theorem probe_graph (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (r : ProbeSymmetry Q D) : Transport A D :=
  form_to_reading h vA ((probe_form_iff h.spine).mp r)

#print axioms ProbeSymmetry
#print axioms RayRigidity
#print axioms RigidFrame
#print axioms probe_symmetry_iff
#print axioms probe_form_iff
#print axioms probe_graph
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
