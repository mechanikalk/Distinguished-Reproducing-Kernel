import NativeContinuityIntersection
import NativeContinuitySkew
import NativeContinuityOrient

/-! Generate the scalar mark by a mirror displacement matched in size to a fixed scalar. The sign choice does not affect which graphs can be emitted. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (m : Mobile Q e f i)
include m

def Generator (Q : X → X → Prop) (e j : X) :=
  ∃ x z d y a, Projective.star Q e x z ∧ x≠z ∧ Projective.minus Q e x z d ∧
    Projective.star Q e y y ∧ Flow.SquareNorm Q e d a ∧ Flow.SquareNorm Q e y a ∧
    Projective.times Q e y j d

def Source (Q : X → X → Prop) (e : X) (U : X → X → Prop) :=
  (∃ j, Generator Q e j ∧ Flow.Printed Q e j U) ∧ Flow.FastGraph Q e U ∧ Basis.Live Q e U

def Realized (Q : X → X → Prop) (e x : X) :=
  ∃ U, Source Q e U ∧ Intersects Q e U x

theorem generator_iff : Generator Q e j ↔ Basis.Turning Q e f j := by
  constructor
  · rintro ⟨_,_,_,_,_,cx,ne,sub,cy,nd,ny,mul⟩
    obtain ⟨_,_,turn,_,one⟩ := skew_quotient m.panel cx ne sub cy nd ny
    exact (one _ mul).symm ▸ turn
  · intro turn
    obtain ⟨x,z,d,_,_,cx,ne,sub,_⟩ := (balance_iff m).mpr ⟨_,turn⟩
    obtain ⟨_,_,match'⟩ := skew_match m.panel cx sub turn
    exact ⟨x,z,d,_,_,cx,ne,sub,match'⟩

theorem source_iff (turn : Basis.Turning Q e f j) : Source Q e U ↔
    Flow.Printed Q e j U ∧ Flow.FastGraph Q e U ∧ Basis.Live Q e U := by
  constructor
  · rintro ⟨⟨_,t,p⟩,g⟩
    exact ⟨(printed_iff ((generator_iff m).mp t) turn).mp p,g⟩
  · rintro ⟨pr,g⟩
    exact ⟨⟨j,(generator_iff m).mpr turn,pr⟩,g⟩

theorem run_intersection (turn : Basis.Turning Q e f j) :
    Source Q e U ∧ Intersects Q e U x ↔ Basis.Run Q e j U x := by
  constructor
  · rintro ⟨src,h⟩
    obtain ⟨pr,fast,live⟩ := (source_iff m turn).mp src
    exact ⟨⟨pr,fast,(intersection_iff m fast live).mp h⟩,live⟩
  · rintro ⟨⟨pr,fast,h⟩,live⟩
    exact ⟨(source_iff m turn).mpr ⟨pr,fast,live⟩,(intersection_iff m fast live).mpr h⟩

theorem realized_iff (turn : Basis.Turning Q e f j) :
    Realized Q e x ↔ Basis.Visits Q e j x :=
  exists_congr fun _ => run_intersection m turn

#print axioms generator_iff
#print axioms source_iff
#print axioms run_intersection
#print axioms realized_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
