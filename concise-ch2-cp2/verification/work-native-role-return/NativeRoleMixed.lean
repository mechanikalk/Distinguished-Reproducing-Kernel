import NativeRoleSeparation

/-! Opposite inputs recover the concealed square table from the union. Transport of that table suffices for scalar separation. -/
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


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

theorem Expansion.bridge (g : Expansion Q K e f o B) (d : Transport K D) :
    Bridge Q Q D :=
  ⟨d.1,d.2.1,fun {x y v w} r s =>
    (g.edges x y).trans ((d.bridge.edge r s).trans (g.edges v w).symm)⟩

theorem mixed_shift (p : Spine Q e f o) (a : Anchor Q e)
    (b : Bridge Q Q D) (d : Transport (TwoPowers Q e f o h j) D)
    (de : D e e) (ru : Radial Q e u) (du : D u v) (z : X) :
    MixedPower Q e f h j u z ↔ MixedPower Q e f h j v z := by
  have add := p.incidence.projective_plus p.moves
  obtain ⟨x,s⟩ := (Seed.moves p.incidence p.moves).solve p.origin
    (show Radial Q e e from .inl rfl) ru
  obtain ⟨y,dx⟩ := b.left x
  have r := (add _ _ _).mp ((carry_plus p p b de de dx du).mp ((add _ _ _).mpr s))
  exact (mixed_form p a (p.unit_form s) h j z).symm.trans
    ((d.2.2 dx de z).trans (mixed_form p a (p.unit_form r) h j z))

theorem mixed_square_transport (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (two : Plus Q e f e e h) (three : Plus Q e f h e j)
    (b : Bridge Q Q D) (d : Transport (TwoPowers Q e f o h j) D)
    (de : D e e) (ru : Radial Q e u) (du : D u v) (z : X) :
    StripPower Q e f u h z ↔ StripPower Q e f v h z := by
  have add := p.incidence.projective_plus p.moves
  obtain ⟨x,s⟩ := (Seed.moves p.incidence p.moves).solve p.origin ru (zero_axis p.origin)
  obtain ⟨y,dx⟩ := b.left x
  have neg := (add _ _ _).mp ((carry_plus p p b de du dx (p.bridge_pin b)).mp ((add _ _ _).mpr s))
  exact (mixed_intersection p a c two three s z).symm.trans
    ((and_congr (mixed_shift p a b d de ru du z)
      (mixed_shift p a b d de ((add _ _ _).mpr s).2.1 dx z)).trans (mixed_intersection p a c two three neg z))

theorem mixed_unit_motion (g : DualTests Q e f o)
    (two : Plus Q e f e e h) (three : Plus Q e f h e j)
    (d : Transport (TwoPowers Q e f o h j) D) (de : D e e) : ProbeSymmetry Q D := by
  have v := (two_return g two three).1.1
  have p := v.1.spine
  have a := v.1.contact
  have b := v.1.bridge d
  refine ⟨d.1,d.2.1,?_⟩
  intro x y u w dx dy
  obtain ⟨z,rz,k,_⟩ := pair_value p x y
  obtain ⟨l,dz⟩ := b.left z
  have r := (carry_pairing p p b de dx dy dz).mp k
  apply (probe_equal p k r).mpr
  refine power_separation p a v.order (second_point p two) rz (push_radial p b de dz rz) ?_
  intro t i n q mt s step
  have di := shift_add_image p b de (shift_mark p b de mt) dz s step
  exact (mixed_square_transport p a v.order two three b d de s.1 di q).mp

#print axioms Expansion.bridge
#print axioms mixed_shift
#print axioms mixed_square_transport
#print axioms mixed_unit_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
