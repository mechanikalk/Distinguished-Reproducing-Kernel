import NativeRoleUnion

/-! At successive generated indices the unique next value is the geometric product. The second and third powers are identified without an external numeral. -/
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

variable {h : X}

theorem parity_step (p : Spine Q e f o) (ar : ShearArithmetic Q e f)
    (mk : Mark Q e k) (step : Plus Q e f k e j)
    (pow : StripPower Q e f x k u) (z : X) :
    StripPower Q e f x j z ↔ Times Q e f u x z := by
  have next {v} (t : Times Q e f u x v) : StripPower Q e f x j v :=
    ⟨pow.1,fun R init send => send k j u v (pow.2 R init send)
      ((ar.plus _ _ _).mpr step) ((ar.times _ _ _).mpr t)⟩
  refine ⟨fun h => ?_,next⟩
  obtain ⟨_,rw,_,only⟩ := ar.iterate pow.1 mk
  obtain rfl := only u pow
  obtain ⟨v,t⟩ := p.product rw pow.1
  have mj := mk.step ((p.incidence.projective_plus p.moves _ _ _).mpr step)
  obtain ⟨_,_,_,one⟩ := ar.iterate pow.1 mj
  exact ((one v (next t)).trans (one z h).symm) ▸ t

theorem parity_square (p : Spine Q e f o) (ar : ShearArithmetic Q e f)
    (two : Plus Q e f e e h) (rx : Radial Q e x) (z : X) :
    StripPower Q e f x h z ↔ Times Q e f x x z := by
  have m := Seed.moves p.incidence p.moves
  have zero : StripPower Q e f x o e := ⟨rx,fun _ init _ => init o p.origin⟩
  have first := m.commute p.origin (m.plus_zero (show Radial Q e e from .inl rfl) p.origin)
  have one := (parity_step p ar (Mark.zero p.origin) first zero x).mpr (p.unit_left rx)
  exact parity_step p ar (depth_unit p) two one z

theorem parity_cube (p : Spine Q e f o) (ar : ShearArithmetic Q e f)
    (two : Plus Q e f e e h) (three : Plus Q e f h e j)
    (xx : Times Q e f x x u) (z : X) :
    StripPower Q e f x j z ↔ Times Q e f u x z := by
  have sq := (parity_square p ar two (product_axes xx).1 u).mpr xx
  have mk := (depth_unit p).step ((p.incidence.projective_plus p.moves _ _ _).mpr two)
  exact parity_step p ar mk three sq z

#print axioms parity_step
#print axioms parity_square
#print axioms parity_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
