import MotionPersist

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

namespace MotionTest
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


theorem survivors_agree (r : ReturnsAt K e f o) (g : LinkedPair K M N) (me : M e a)
    (add : Projective.plus (Links K) e c z a)
    (only : ∀ t, Intersects (Links K) e U t → t=z) :
    (∀ x u v, Left K e U c x u → M x v → SameRow (Links K) u v) ∧
    (∀ x u v, Right K e U c x u → N x v → SameRow (Links K) u v) := by
  have p := r.spine
  have plus := p.incidence.projective_plus p.moves
  have ops := Seed.moves p.incidence p.moves
  constructor
  · intro x u v h mx
    rcases nonzero_input p x with zero|nz
    · obtain ⟨_,_,t,tx⟩ := h o (.zero p.origin)
      have eq := (p.pin ((t.1.zero tx).mp zero)).trans (p.pin ((g.zero mx).mp zero)).symm
      exact eq ▸ (show SameRow (Links K) u u from fun _ => Iff.rfl)
    obtain ⟨y,b,T,W,t,te,tx,s,hit⟩ := persist_left r h nz
    obtain rfl := only y hit
    obtain rfl := ops.single p.origin ((plus _ _ _).mp add) ((plus _ _ _).mp s)
    exact pin_rows p t g te me tx mx
  intro x u v h nx
  rcases nonzero_input p x with zero|nz
  · obtain ⟨_,_,t,tx⟩ := h o (.zero p.origin)
    have eq := (p.pin ((t.1.swap.zero tx).mp zero)).trans (p.pin ((g.swap.zero nx).mp zero)).symm
    exact eq ▸ (show SameRow (Links K) u u from fun _ => Iff.rfl)
  obtain ⟨y,b,T,W,t,te,tx,s,hit⟩ := persist_right r h nz
  obtain rfl := only y hit
  obtain rfl := ops.single p.origin ((plus _ _ _).mp add) ((plus _ _ _).mp s)
  obtain ⟨_,we⟩ := t.2.1.1 e
  obtain ⟨_,ne⟩ := g.2.1.1 e
  obtain rfl := pin_other r.source.diagonal.tests t g te me we ne
  exact pin_rows p t.swap g.swap we ne tx nx

/- Independent witnesses on different sides and at different marks
   reproduce both orders of every label. -/
theorem recombine (r : ReturnsAt K e f o) (g : LinkedPair K M N) (me : M e a)
    (add : Projective.plus (Links K) e c z a)
    (hit : Intersects (Links K) e U z) (only : ∀ t, Intersects (Links K) e U t → t=z) :
    Returns K e U c := by
  obtain ⟨l,b⟩ := keep_pair g me add hit
  obtain ⟨l',b'⟩ := survivors_agree r g me add only
  have mk : Mark (Links K) e o := .zero r.spine.origin
  refine ⟨⟨fun x => (g.1.1 x).imp (l x),fun y => (g.1.2.1 y).imp (fun x => l x y),?_⟩,
    ⟨fun x => (g.2.1.1 x).imp (b x),fun y => (g.2.1.2.1 y).imp (fun x => b x y),?_⟩,?_⟩
  · intro x y h
    obtain ⟨_,_,t,tx⟩ := h o mk
    exact t.1.1.2.2 tx
  · intro x y h
    obtain ⟨_,_,t,tx⟩ := h o mk
    exact t.1.2.1.2.2 tx
  intro x y u v xu yv w
  obtain ⟨u',mx⟩ := g.1.1 x
  obtain ⟨v',ny⟩ := g.2.1.1 y
  have a₁ := l' x u u' xu mx
  have a₂ := b' y v v' yv ny
  exact ⟨(g.2.2 mx ny w).1.trans (r.rows.2.2 a₁ a₂ w).symm,
    (g.2.2 mx ny w).2.trans (r.rows.2.2 a₂ a₁ w).symm⟩

#print axioms survivors_agree
#print axioms recombine
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
