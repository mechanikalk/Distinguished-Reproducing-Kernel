import NativeContinuityPositive
import NativeContinuitySum

/-! Products of bounded displacements and positive budgets for sums. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (m : Mobile Q e f i)
include m

theorem bound_mul (bx : Bound Q e f x a) (by' : Bound Q e f y b)
    (xy : Times Q e f x y z) (ab : Times Q e f a b t) : Bound Q e f z t := by
  obtain ⟨hb,l,r,s⟩ := m.panel.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,nx,⟨_,rx⟩,xa⟩ := bx
  obtain ⟨_,_,ny,⟨_,ry⟩,yb⟩ := by'
  obtain ⟨_,nz⟩ := Basis.norm_axis m.panel (product_axis xy)
  obtain ⟨_,xr⟩ := l.product_exists r s (norm_output nx) (norm_output ry)
  obtain ⟨_,xb⟩ := l.product_exists r s (norm_output nx) yb.1
  obtain ⟨_,rb⟩ := l.product_exists r s (norm_output rx) yb.1
  have split := l.left_dist r s hb yb (Basis.norm_product m.panel nx ny nz xy) xr xb
  obtain ⟨_,plus⟩ := l.sum_exists ho (product_axis xr) (product_axis rb)
  have add := l.regroup r s hb split plus (l.right_dist r s hb xa xb rb ab)
  have sum := m.bootstrap.norms
  have rep := sum _ _ _ ⟨_,ny⟩ ⟨_,ry⟩ yb
  exact ⟨_,_,nz,sum _ _ _ (norm_prod m.panel ⟨_,nx⟩ ⟨_,ry⟩ xr)
    (norm_prod m.panel ⟨_,rx⟩ rep rb) plus,add⟩

theorem bound_zero (ho : Origin Q o) (ht : Positive Q e t) : Bound Q e f o t := by
  have p := m.panel
  exact ⟨o,t,⟨o,p.mark_fixed (.zero ho),p.mul_zero (zero_axis ho) ho⟩,
    pos_rep m ht,p.moves.commute ho (p.moves.plus_zero (pos_axis m ht) ho)⟩

theorem bound_exact (nx : NormGraph Q e f x a) : Bound Q e f x a := by
  obtain ⟨o,ho⟩ := m.tests.origin
  exact ⟨a,o,nx,pos_mark_rep m (.zero ho),m.panel.moves.plus_zero (norm_output nx) ho⟩

theorem bound_quarter (ht : Positive Q e t) :
    ∃ a, Positive Q e a ∧ ∀ {x y z}, Bound Q e f x a → Bound Q e f y a →
      Plus Q e f x y z → Bound Q e f z t := by
  obtain ⟨_,b,bb⟩ := pos_half m ht
  obtain ⟨_,a,aa⟩ := pos_half m b
  exact ⟨_,a,fun bx by' g => bound_sum m bx by' g aa bb⟩

theorem finite_add (hx : Finite Q e f x) (hy : Finite Q e f y)
    (add : Plus Q e f x y z) : Finite Q e f z := by
  obtain ⟨_,ho⟩ := m.tests.origin
  obtain ⟨_,px,bx⟩ := hx
  obtain ⟨_,py,by'⟩ := hy
  obtain ⟨_,ab⟩ := m.panel.moves.sum_exists ho (pos_axis m px) (pos_axis m py)
  obtain ⟨_,dd⟩ := m.panel.moves.sum_exists ho ab.1 ab.1
  have d := pos_add m px py ab
  exact ⟨_,pos_add m d d dd,bound_sum m bx by' add ab dd⟩

#print axioms bound_mul
#print axioms bound_zero
#print axioms bound_exact
#print axioms bound_quarter
#print axioms finite_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
