import NativeShearFollow
import NativeShearSeed

/-! The origin carries every output that can return to the seed pair. At a collapsed comparison the two columns both shrink to the origin. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (p : Spine Q e f o)
include p

theorem relay_total (x y w : X) : ∃ z, Relay Q e x y w z := by
  obtain ⟨a,r,g,_⟩ := pair_value p w y
  obtain ⟨v,s⟩ := scale_full p r x
  obtain ⟨u,b⟩ := sum_full p w v
  obtain ⟨t,rt,h,_⟩ := form_value p true x y
  obtain ⟨z,m⟩ := scale_full p rt u
  exact ⟨z,u,t,(deflect_iff p).mpr ⟨a,v,g,s,b⟩,form_follow p h,m⟩

theorem recorded_total (x y : X) : ∃ z, Recorded Q e f x y z := by
  obtain ⟨u,l⟩ := relay_total p x y e
  obtain ⟨v,r⟩ := relay_total p x y f
  obtain ⟨_,t⟩ := generated_total p u v
  exact ⟨_,_,_,l,r,t⟩

theorem seed_row (g : GeneratedPair Q e f e f z) : ConstantRow (Recorded Q e f) o z :=
  fun y => ⟨_,_,(relay_iff p).mpr (tangent_origin p y e),(relay_iff p).mpr (tangent_origin p y f),g⟩

theorem seed_zero : GeneratedPair Q e f o o o := by
  have zero (x : X) : ProjectiveScale Q e o x o := by
    have d : Dilation Q (fun _ z => z=o) := by
      refine ⟨fun _ => ⟨o,rfl⟩,?_,?_⟩
      · rintro _ _ rfl
        exact zero_axis p.origin
      · rintro _ _ _ _ _ _ _ rfl rfl
        exact ident
    exact ⟨zero_axis p.origin,_,o,d,rfl,rfl,fun _ => Iff.rfl⟩
  have a := generated_stable Q e f
  exact a.second (a.first a.seed (zero e) (zero e)) (zero f) (zero o)

theorem recorded_zero (g : Projective.form Q e true x y o) :
    Recorded Q e f x y o :=
  ⟨_,_,(relay_iff p).mpr (tangent_collapse p g e),
    (relay_iff p).mpr (tangent_collapse p g f),seed_zero p⟩

theorem origin_probe :
    ∃ a, Radial Q e a ∧ IntrinsicSum Q a e o ∧ Recorded Q e f a e o := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,g⟩ := m.solve p.origin (.inl rfl) (zero_axis p.origin)
  have v := (p.incidence.projective_plus p.moves _ _ _).mpr (m.commute p.origin g)
  exact ⟨_,v.1,v.2.2.2,recorded_zero p (p.unit_form g)⟩

#print axioms relay_total
#print axioms recorded_total
#print axioms seed_row
#print axioms seed_zero
#print axioms recorded_zero
#print axioms origin_probe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
