import NativeRoleContact

/-! Read a shear path constructively. At each column change either
recover the same ordered area or exhibit a specific noncommuting pair. -/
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

def OrderConflict (Q : X → X → Prop) (e f : X) :=
  ∃ x y a b, Times Q e f x y a ∧ Times Q e f y x b ∧ a≠b

theorem conflict_or_swap (p : Spine Q e f o) (m : Times Q e f x y a) :
    OrderConflict Q e f ∨ Times Q e f y x a := by
  obtain ⟨rx,ry⟩ := product_axes m
  obtain ⟨b,n⟩ := p.product ry rx
  rcases axis_split p (product_axis m) (product_axis n) with rfl|ne
  · exact .inr n
  exact .inl ⟨x,y,a,b,m,n,ne⟩

theorem conflict_or_flat (p : Spine Q e f o) (x : X) :
    OrderConflict Q e f ∨ Area Q e f x x o := by
  obtain ⟨_,_,grid⟩ := p.cover x
  obtain ⟨_,ab⟩ := p.product grid.1 grid.2.1
  rcases conflict_or_swap p ab with h|ba
  · exact .inl h
  exact .inr ⟨_,_,_,_,_,_,grid,grid,ab,ba,
    (Seed.moves p.incidence p.moves).plus_zero (product_axis ab) p.origin⟩

theorem conflict_or_first (p : Spine Q e f o) (ar : Area Q e f x y z)
    (col : AlongColumn Q e x y u) : OrderConflict Q e f ∨ Area Q e f u y z := by
  obtain ⟨_,_,_,_,_,_,gx,gy,ad,bc,sub⟩ := ar
  obtain ⟨_,_,_,_,_,kc,kd,ai,bj,gu⟩ := column_axes p gx gy col
  obtain ⟨_,cd⟩ := p.product gy.1 gy.2.1
  rcases conflict_or_swap p cd with h|dc
  · exact .inl h
  obtain ⟨_,mul⟩ := p.product (product_axes kc).1 (product_axis cd)
  obtain ⟨_,ld⟩ := p.product gu.1 gy.2.1
  obtain ⟨_,nc⟩ := p.product gu.2.1 gy.1
  exact .inr ⟨_,_,_,_,_,_,gu,gy,ld,nc,common_difference p sub
    (p.right_dist ai ad (p.associate kc cd mul) ld)
    (p.right_dist bj bc (p.associate kd dc mul) nc)⟩

theorem conflict_or_second (p : Spine Q e f o) (ar : Area Q e f x y z)
    (col : AlongColumn Q e y x v) : OrderConflict Q e f ∨ Area Q e f x v z := by
  obtain ⟨_,_,_,_,_,_,gx,gy,ad,bc,sub⟩ := ar
  obtain ⟨_,_,_,_,_,ka,kb,ci,dj,gv⟩ := column_axes p gy gx col
  obtain ⟨_,ab⟩ := p.product gx.1 gx.2.1
  rcases conflict_or_swap p ab with h|ba
  · exact .inl h
  obtain ⟨_,mul⟩ := p.product (product_axes ka).1 (product_axis ab)
  rcases conflict_or_swap p (p.associate kb ba mul) with h|aj
  · exact .inl h
  rcases conflict_or_swap p (p.associate ka ab mul) with h|bi
  · exact .inl h
  obtain ⟨_,an⟩ := p.product gx.1 gv.2.1
  obtain ⟨_,bl⟩ := p.product gx.2.1 gv.1
  exact .inr ⟨_,_,_,_,_,_,gx,gv,an,bl,common_difference p sub
    (p.left_dist dj ad aj an) (p.left_dist ci bc bi bl)⟩

#print axioms OrderConflict
#print axioms conflict_or_swap
#print axioms conflict_or_flat
#print axioms conflict_or_first
#print axioms conflict_or_second
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
