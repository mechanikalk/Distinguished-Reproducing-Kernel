import NativePolarReturnGreatest

/-! A covering relation inside the coordinatewise adjoint already returns a corner. The largest such relation squares to equality of rows. -/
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

theorem corner_iff (s : Start Q e f o) :
    ReturnsCorner Q e f o D ↔ Covers D ∧ ∀ x y, D x y → Twin Q e f x y := by
  have p := s.1.spine
  refine ⟨fun h => ⟨⟨h.1.1.left,h.1.1.right⟩,fun _ _ => h.twin p⟩,?_⟩
  rintro ⟨c,sub⟩
  obtain ⟨⟨b,r⟩,k,l,h,u,t⟩ := twin_return s
  obtain ⟨y,v⟩ := c.1 k
  have a := t.same p (sub _ _ v)
  refine ⟨⟨⟨c.1,c.2,fun dx dy => b.edge (sub _ _ dx) (sub _ _ dy)⟩,?_⟩,
    k,y,h,⟨link u.1 (fun z _ => a z),link u.2 (fun z _ => a z)⟩,v⟩
  intro _ m mo _ _ _ _ mt dx mz
  exact r m mo mt (sub _ _ dx) mz

theorem return_canonical (s : Start Q e f o) :
    ReturnsCorner Q e f o (ReturnGraph Q e f o) := by
  have b := (twin_return s).1.1
  exact (corner_iff s).mpr ⟨⟨fun x => (b.left x).imp fun y => (return_graph s x y).mpr,
    fun y => (b.right y).imp fun x => (return_graph s x y).mpr⟩,fun x y => (return_graph s x y).mp⟩

theorem return_square (s : Start Q e f o) (x y : X) :
    Chain (ReturnGraph Q e f o) (ReturnGraph Q e f o) x y ↔ SameRow Q x y := by
  have p := s.1.spine
  have h := return_canonical s
  constructor
  · rintro ⟨_,a,b⟩
    exact ((h.twin p a).reverse p).same p (h.twin p b)
  · intro t
    obtain ⟨z,u⟩ := h.1.1.left x
    have r := (h.twin p u).reverse p
    exact ⟨z,u,(return_graph s z y).mpr ((h.enlarge p z y).mp
      ⟨x,(return_graph s z x).mpr r,t⟩)⟩

theorem ReturnsCorner.unique (p : Spine Q e f o) (sep : SeparatedRows Q)
    (h : ReturnsCorner Q e f o D) (k : ReturnsCorner Q e f o M) (x y : X) :
    D x y ↔ M x y := by
  constructor
  · intro u
    obtain ⟨_,v,t⟩ := (k.enlarge p x y).mpr (h.twin p u)
    exact sep t ▸ v
  · intro v
    obtain ⟨_,u,t⟩ := (h.enlarge p x y).mpr (k.twin p v)
    exact sep t ▸ u

#print axioms corner_iff
#print axioms return_canonical
#print axioms return_square
#print axioms ReturnsCorner.unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
