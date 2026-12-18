import RHFirstColumn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {g h f' f'' : X}
variable {X₁ J Y K P₁ H₁ V G U L P₂ H₂ T R : X}

/-- Compare the two orders a,b,c,d and a,c,b,d. In the second column
    the first step has already given the unit pair. Subtracting the
    final multiple of that column removes exactly d*(c-b), leaving
    T = R + z*(c-b)*(d-a). Neither gap needs to be nonzero. -/
theorem four_swap (w : rw_marked Q e o f M D P)
    (one : NormStep Q e o z a e e u h) (two : NormStep Q e o z b u h x j)
    (three : NormStep Q e o z c x j y k) (four : NormStep Q e o z d y k p f')
    (rev : NormStep Q e o z c u h v g) (next : NormStep Q e o z b v g t l)
    (last : NormStep Q e o z d t l q f'')
    (two' : NormStep Q e o z b e e X₁ J) (three' : NormStep Q e o z c X₁ J Y K)
    (four' : NormStep Q e o z d Y K P₁ H₁)
    (rev' : NormStep Q e o z c e e V G) (next' : NormStep Q e o z b V G U L)
    (last' : NormStep Q e o z d U L P₂ H₂)
    (left : ∃ v, am_mul Q e o d Y v ∧ IntrinsicSum Q T v p)
    (right : ∃ v, am_mul Q e o d U v ∧ IntrinsicSum Q R v q)
    (delta : IntrinsicSum Q b m c) (dm : am_mul Q e o d m s)
    (zm : am_mul Q e o z m r) (gap : IntrinsicSum Q a n d) (rn : am_mul Q e o r n i) :
    IntrinsicSum Q R i T := by
  obtain ⟨_,si,qw⟩ := first_column w one two three four rev next last delta dm zm gap rn
  obtain ⟨_,_,_,_,be,_⟩ := id two'
  obtain ⟨_,_,_,_,ce,_⟩ := id rev'
  have me := am_one_right w (az_diff_axis w (ad_axis w be) (ad_axis w ce) delta)
  have um := (order_defect w two' three' rev' next' delta me me zm).1
  obtain ⟨_,_,_,_,dy,_⟩ := four'
  obtain ⟨_,_,_,_,du,_⟩ := last'
  obtain ⟨_,dy',tp⟩ := left
  obtain ⟨_,du',rq⟩ := right
  have ta := (ag_rows w am_refl (am_congr w dy' dy am_refl am_refl) am_refl).mp tp
  have rb := (ag_rows w am_refl (am_congr w du' du am_refl am_refl) am_refl).mp rq
  have ba := ag_distrib w um du dm dy
  obtain ⟨_,ri⟩ := (an_group w).reversible.toProbeSum.total R i
  have ha := raq_medial w rb (an_swap w si) ri ba qw
  have same := (an_group w).cancel (an_swap w ha) (an_swap w ta) am_refl
  exact (ag_rows w am_refl am_refl same).mp ri

#print axioms four_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
