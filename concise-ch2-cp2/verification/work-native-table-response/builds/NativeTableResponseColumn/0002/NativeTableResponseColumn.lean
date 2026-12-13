import NativeTableResponseBase

/-! A column with first coordinate one and a row with zero pairing give an unscaled rank-one update. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}
variable (p : Spine Q e f o)
include p

theorem polar_column (g : Grid Q e f e t y) (j : Adjoint Q e f t k) :
    Projective.pairing Q e e y e ∧ Projective.pairing Q e f y k := by
  have one : Radial Q e e := .inl rfl
  have m := Seed.moves p.incidence p.moves
  exact ⟨pair_grid p (p.row_zero one) g (adjoint_unit p) j (p.unit_left one)
      (p.times_zero_left j.1) (m.plus_zero one p.origin),
    pair_grid p (p.incidence.mark p.origin) g (adjoint_unit p) j
      (p.times_zero_left one) (p.unit_left j.1) (m.commute p.origin (m.plus_zero j.1 p.origin))⟩

theorem tangent_unit (xy : Projective.pairing Q e x y o)
    (wx : Projective.pairing Q e w y k) (v : Scale Q e f k x r)
    (h : AddPoint Q e f w r s) : Tangent Q e x y w s := by
  have one : Radial Q e e := .inl rfl
  have add := (Seed.moves p.incidence p.moves).plus_zero one p.origin
  exact ⟨_,wx,_,(p.incidence.projective_scale p.moves _ _ _).mpr v,
    _,(p.incidence.intrinsic_sum p.moves _ _ _).mp h,e,
    ⟨_,xy,(p.incidence.projective_plus p.moves _ _ _).mpr add⟩,
    ⟨one,Eq,s,identity_dilation Q,rfl,rfl,fun _ => Iff.rfl⟩⟩

theorem column_live (g : Grid Q e f e t y) : ¬ Origin Q y := by
  intro hy
  have s := g.2.2.1
  rw [p.pin hy] at s
  exact p.live (flip s)

#print axioms polar_column
#print axioms tangent_unit
#print axioms column_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
