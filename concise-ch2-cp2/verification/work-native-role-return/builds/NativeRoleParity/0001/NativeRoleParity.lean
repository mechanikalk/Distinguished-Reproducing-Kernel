import NativeRoleParityStep

/-! The square is recovered as the intersection of mixed square and cube readings at opposite inputs, including at the origin. -/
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

def MixedPower (Q : X → X → Prop) (e f h j x z : X) :=
  StripPower Q e f x h z ∨ StripPower Q e f x j z

theorem parity_opposites (p : Spine Q e f o) (neg : Plus Q e f x y o) :
    ∃ b, Times Q e f x x b ∧ Times Q e f y y b := by
  have r := (p.incidence.projective_plus p.moves _ _ _).mpr neg
  obtain ⟨b,xx⟩ := p.product r.1 r.1
  obtain ⟨_,yy⟩ := p.product r.2.1 r.2.1
  exact ⟨b,xx,(opposite_factors p neg neg xx yy).symm ▸ yy⟩

theorem parity_equal_cubes (p : Spine Q e f o) (neg : Plus Q e f x y o)
    (xx : Times Q e f x x b) (bx : Times Q e f b x z) (by' : Times Q e f b y z) :
    x=o ∧ z=o := by
  have vanish := p.left_dist neg bx by' (p.times_zero_right (product_axis xx))
  have hz := p.double_zero ⟨o,p.origin,vanish⟩
  have hx : Origin Q x := by
    intro t hit
    have nx : ¬ Origin Q x := fun h => h t hit
    exact p.product_nonzero (p.product_nonzero nx nx xx) nx bx hz
  exact ⟨p.pin hx,p.pin hz⟩

theorem mixed_intersection (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (two : Plus Q e f e e h) (three : Plus Q e f h e j) (neg : Plus Q e f x y o) (z : X) :
    MixedPower Q e f h j x z ∧ MixedPower Q e f h j y z ↔ StripPower Q e f x h z := by
  have ar := shear_arithmetic p a c
  obtain ⟨b,xx,yy⟩ := parity_opposites p neg
  have sx := parity_square p ar two (product_axes xx).1 z
  have sy := parity_square p ar two (product_axes yy).1 z
  have same : StripPower Q e f x h z ↔ StripPower Q e f y h z := by
    refine sx.trans (Iff.trans ?_ sy.symm)
    exact ⟨fun v => p.incidence.rays.single xx v ▸ yy,
      fun v => p.incidence.rays.single yy v ▸ xx⟩
  refine ⟨?_,fun sq => ⟨.inl sq,.inl (same.mp sq)⟩⟩
  rintro ⟨sq|cube,t⟩
  · exact sq
  rcases t with sq|cube'
  · exact same.mpr sq
  obtain ⟨rfl,rfl⟩ := parity_equal_cubes p neg xx
    ((parity_cube p ar two three xx z).mp cube)
    ((parity_cube p ar two three yy z).mp cube')
  exact sx.mpr (p.times_zero_left (zero_axis p.origin))

#print axioms MixedPower
#print axioms parity_opposites
#print axioms parity_equal_cubes
#print axioms mixed_intersection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
