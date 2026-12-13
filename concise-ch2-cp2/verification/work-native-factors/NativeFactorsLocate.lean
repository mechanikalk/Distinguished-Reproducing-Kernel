import NativeFactorsForm

/-! A pivot column reading and the transverse comparison determine an incidence row. -/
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

theorem locate_column (p : Spine Q e f o) (l : DrawFactor Q e f o x e z)
    (r : DrawFactor Q e f o y e z) (s : Same Q f x y) : SameRow Q x y := by
  have m := Seed.moves p.incidence p.moves
  have read {a b w : X} (g : Grid Q e f a b w) (h : DrawFactor Q e f o w e z) :
      Plus Q e f e a z := by
    obtain ⟨_,t,v⟩ := (drawn_form p _ _ _).mp h
    have j := pair_grid p g (p.row_zero (.inl rfl)) (adjoint_unit p) (adjoint_zero p)
      (p.unit_right g.1) (p.times_zero_right g.2.1) (m.plus_zero g.1 p.origin)
    obtain rfl := pair_unique p t j
    exact (p.incidence.projective_plus p.moves _ _ _).mp v
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain rfl := m.cancel p.origin (read gx l) (read gy r)
  exact p.separate (link (flip gx.2.2.1) gy.2.2.1) s

#print axioms locate_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
