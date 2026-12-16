import NativeRechartLaw

/-! Commuting scalars allow the factors of a cubic reading to regroup. -/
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

theorem product_rectangle (p : Spine Q e f o) (comm : Abelian Q e f) {d : X}
    (ab : Times Q e f a b x) (cd : Times Q e f c d y)
    (ac : Times Q e f a c u) (bd : Times Q e f b d v)
    (uv : Times Q e f u v z) : Times Q e f x y z := by
  obtain ⟨_,bu⟩ := p.product (product_axes ab).2 (product_axis ac)
  have xc := p.associate (comm ab) ac bu
  have td := p.associate (comm bu) bd uv
  exact comm (p.associate (comm cd) (comm xc) (comm td))

theorem cube_product (p : Spine Q e f o) (comm : Abelian Q e f)
    (g : Times Q e f a b c) (l : Cube Q e a x) (k : Cube Q e b y)
    (h : Cube Q e c z) : Times Q e f x y z := by
  obtain ⟨_,aa,ax⟩ := l
  obtain ⟨_,bb,by'⟩ := k
  obtain ⟨_,cc,cz⟩ := h
  have m := p.incidence.projective_times p.moves
  have square := product_rectangle p comm ((m _ _ _).mp aa) ((m _ _ _).mp bb) g g
    ((m _ _ _).mp cc)
  exact product_rectangle p comm ((m _ _ _).mp ax) ((m _ _ _).mp by') square g
    ((m _ _ _).mp cz)

#print axioms product_rectangle
#print axioms cube_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
