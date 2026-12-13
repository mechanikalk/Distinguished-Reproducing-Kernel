import NativeHomogeneousRead

/-! The incidence return is tested only at two kinds of outputs. A collapsed frame gives the contact. The same contact separates every possible reading of the identity frame. -/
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

theorem frame_zero (p : Spine Q e f o) : FrameRead Q e f o o o := by
  have zero := p.times_zero_left (zero_axis (e:=e) p.origin)
  have mul := p.incidence.projective_times p.moves
  exact frame_cube p ⟨o,(mul _ _ _).mpr zero,(mul _ _ _).mpr zero⟩

theorem displaced_step (p : Spine Q e f o) (s : Plus Q e f e x a)
    (t : FrameRead Q e f o a z) : Displaced Q e f o x z := by
  have l := sum_laws p
  have m := natural_shift l p.upright ((p.low _).mp (show Radial Q e e from .inl rfl))
  exact ⟨_,_,slide_relation m,(l.reversible.zero p.origin e).2,
    ((p.incidence.projective_plus p.moves _ _ _).mpr s).2.2.2,t⟩

theorem raw_pin (g : LoosePlane Q e f o) (r : RawReturn Q e f o) :
    Anchor Q e ∧ FramePin Q e f o := by
  have p := g.spine (raw_active g r)
  obtain ⟨x,op⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) (zero_axis p.origin)
  have dx := displaced_step p op (frame_zero p)
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr op).2.1
  have hit := r x e rx dx g.self
  have ox := (Seed.moves p.incidence p.moves).commute p.origin op
  have sub := (p.incidence.projective_plus p.moves _ _ _).mpr ox
  refine ⟨⟨_,_,p.origin,rx,sub.2.2.2,hit⟩,fun z v => ?_⟩
  have side := r x z rx dx (g.receives v)
  exact p.axis_unique v.1 (.inl rfl) ((p.change rx (fun h => h _ hit) _ _).mp
    (form_same p (p.symmetric side) (p.symmetric hit)))

theorem raw_tests (g : LoosePlane Q e f o) (r : RawReturn Q e f o) : DualTests Q e f o := by
  have p := g.spine (raw_active g r)
  obtain ⟨a,pin⟩ := raw_pin g r
  exact ⟨plane_tests (spine_geometry p a),(dilation_abelian p a).mpr (frame_abelian p pin)⟩

#print axioms frame_zero
#print axioms displaced_step
#print axioms raw_pin
#print axioms raw_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
