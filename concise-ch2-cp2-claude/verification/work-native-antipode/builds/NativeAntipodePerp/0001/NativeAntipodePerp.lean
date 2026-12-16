import NativeAntipodeRepresent

/-! Detect the zero diagonal by the own probe and realize each scalar norm on a perpendicular direction. -/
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
variable {e f i j x y z o a u t : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem diagonal_null (p : Spine Q e f o) (k : Projective.pairing Q e x x o) : Origin Q x := by
  intro t h
  have n : ¬ Origin Q x := fun b => b _ h
  exact p.own_probe n (fun u r => ⟨fun l => (p.origin u l).elim,
    fun l => ((silent_iff p n).mpr k u r l).elim⟩)

theorem diagonal_zero (p : Spine Q e f o) (_a : Anchor Q e)
    (k : Projective.pairing Q e x x o) : Origin Q x := diagonal_null p k

theorem square_zero_flip (p : Spine Q e f o) (k : Projective.pairing Q e x y o) :
    Projective.pairing Q e y x o := by
  obtain ⟨_,_,t,_⟩ := pair_value p y x
  exact adjoint_unique p (pair_hermitian p k t) (adjoint_zero p) ▸ t

theorem perpendicular_square (p : Spine Q e f o) (a : Anchor Q e) (x : X)
    (r : SquareValue Q e f z) :
    ∃ w, Projective.pairing Q e w w z ∧ Projective.pairing Q e x w o := by
  obtain ⟨k,n,s⟩ := p.perp x
  obtain ⟨u,b,l,t⟩ := square_unit_ray p a k
  have g := (p.aligned_probe b n ⟨_,l,fun _ => Iff.rfl⟩ o x).mpr s
  have h := silent_pair p (x:=x) (y:=u) (fun v rv hit => p.origin v ((g _ rv).mpr hit))
  obtain ⟨_,_,d,m⟩ := r
  obtain ⟨_,sc⟩ := scale_full p d.radial u
  exact ⟨_,square_scale p t sc d m,
    square_zero_flip p (scale_pairing_left p sc (square_zero_flip p h) (p.times_zero_right d.radial))⟩

#print axioms diagonal_null
#print axioms diagonal_zero
#print axioms square_zero_flip
#print axioms perpendicular_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
