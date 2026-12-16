import EdgeInput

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

theorem reflect_symm (h : ReflectsAt K e f x y) : ReflectsAt K e f y x :=
  fun _ _ _ _ p a b => (h _ _ _ _ p a b).symm

/- Moving both points by the first leg amounts to pulling the
   measurements back by the inverse of the second leg. -/
theorem reflect_move (p : LinkedPair K M N) (xu : M x u) (yv : M y v)
    (h : ReflectsAt K e f x y) : ReflectsAt K e f u v := by
  intro U V a b q ea fb
  obtain ⟨c,ca⟩ := p.2.1.2.1 a
  obtain ⟨d,db⟩ := p.2.1.2.1 b
  have both := h _ _ c d (linked_join q (linked_reverse p.swap)) ⟨a,ea,ca⟩ ⟨b,fb,db⟩
  exact ⟨(p.link xu ca).symm.trans (both.1.trans (p.link yv db)),
    (p.link yv ca).symm.trans (both.2.trans (p.link xu db))⟩

theorem coupled_reflection (b : Bridge (Links K) (Links K) (ReflectsAt K e f)) :
    Coupled K (ReflectsAt K e f) := by
  refine ⟨b.left,b.right,?_⟩
  intro x y u v xu yv M N p
  obtain ⟨a,ya⟩ := p.1.1 y
  obtain ⟨d,vd⟩ := p.1.1 v
  exact (p.probe_row ya (z:=y) (fun _ => Iff.rfl)).trans
    ((b.edge xu (reflect_move p ya vd yv)).trans
      (p.probe_row vd (z:=v) (fun _ => Iff.rfl)).symm)

theorem reflect_pair (c : Coupled K D) (ef : D e f) (fe : D f e) (xy : D x y) :
    ReflectsAt K e f x y := by
  intro M N u v p eu fv
  have first (z : X) : ProbeHit (Links K) M z e ↔ Links K z u :=
    p.probe_row eu (fun _ => Iff.rfl)
  have second (z : X) : ProbeHit (Links K) M z f ↔ Links K z v :=
    p.probe_row fv (fun _ => Iff.rfl)
  exact ⟨(first x).symm.trans ((c.2.2 xy ef M N p).trans (second y)),
    (first y).symm.trans ((c.2.2 xy fe M N p).symm.trans (second x))⟩

theorem local_of_swap (s : RawSwap K e f) : ReflectsAt K e f e f ∧ LocalEdges K e f := by
  obtain ⟨_,c,ef,fe⟩ := s
  refine ⟨reflect_pair c ef fe ef,?_⟩
  intro x z h
  obtain ⟨y,xy⟩ := c.1 x
  obtain ⟨w,zw⟩ := c.1 z
  exact ⟨y,w,reflect_pair c ef fe xy,reflect_pair c ef fe zw,(c.bridge.edge xy zw).mp h⟩

#print axioms reflect_symm
#print axioms reflect_move
#print axioms coupled_reflection
#print axioms reflect_pair
#print axioms local_of_swap

end EdgeTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

