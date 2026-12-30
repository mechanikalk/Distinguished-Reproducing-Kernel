import RHDoublePass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f u h v g a b d x y p q : X}

/-- The pair (x,y) is the combination of the columns (u,h) and (v,g)
    with coefficients a and b. -/
def MatrixPair (Q : X → X → Prop) (e o u h v g a b x y : X) : Prop :=
  Combination Q e o a b u v x ∧ Combination Q e o a b h g y

theorem matrix_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (u h v g : X) :
    ∃ x y, MatrixPair Q e o u h v g a b x y := by
  obtain ⟨x,cx⟩ := combine_total w ra rb u v
  obtain ⟨y,cy⟩ := combine_total w ra rb h g
  exact ⟨x,y,cx,cy⟩

theorem matrix_axes (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rh : Aligned Q e h) (rv : Aligned Q e v) (rg : Aligned Q e g)
    (action : MatrixPair Q e o u h v g a b x y) : Aligned Q e x ∧ Aligned Q e y := by
  obtain ⟨⟨_,_,au,bv,sx⟩,⟨_,_,ah,bg,sy⟩⟩ := action
  exact ⟨an_sum_axis w (am_closed w au ru) (am_closed w bv rv) sx,
    an_sum_axis w (am_closed w ah rh) (am_closed w bg rg) sy⟩

theorem matrix_single (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ru : Aligned Q e u) (rh : Aligned Q e h) (rv : Aligned Q e v) (rg : Aligned Q e g)
    (action : MatrixPair Q e o u h v g a b x y)
    (other : MatrixPair Q e o u h v g a b p q) : x = p ∧ y = q := by
  have single : ∀ {i j s t : X}, Combination Q e o a b i j s →
      Combination Q e o a b i j t → SameRow Q s t := by
    rintro _ _ _ _ ⟨_,_,ai,bj,first⟩ ⟨_,_,ai',bj',second⟩
    exact (an_group w).single ((ag_rows w (am_congr w ai ai' am_refl am_refl)
      (am_congr w bj bj' am_refl am_refl) am_refl).mp first) second
  obtain ⟨rp,rq⟩ := matrix_axes w ru rh rv rg other
  exact ⟨pin (rw_exact pin rp) (single action.1 other.1),
    pin (rw_exact pin rq) (single action.2 other.2)⟩

/-- At zero trace the two columns of the square are (-d,0) and (0,-d),
    where d is the oriented area of the original columns. -/
theorem matrix_basis (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rh : Aligned Q e h) (rv : Aligned Q e v) (rg : Aligned Q e g)
    (diag : IntrinsicSum Q u g o) (area : Area Q e o u h v g d)
    (neg : IntrinsicSum Q d a o) :
    MatrixPair Q e o u h v g u h a o ∧ MatrixPair Q e o u h v g v g o a := by
  obtain ⟨_,_,ug,vh,old⟩ := area
  obtain ⟨_,uu,_⟩ := am_total w ru u
  obtain ⟨_,uh,_⟩ := am_total w ru h
  obtain ⟨_,hg,_⟩ := am_total w rh g
  obtain ⟨_,vu,_⟩ := am_total w rv u
  obtain ⟨_,gv,_⟩ := am_total w rg v
  obtain ⟨_,gg,_⟩ := am_total w rg g
  have top := ag_distrib w diag uu ug (am_zero_right w ru)
  have bottom := ad_right w (an_group w) diag ug gg am_zero_left
  have left := ag_distrib w diag (aq_comm w uh rh) hg (am_zero_right w rh)
  have right := ag_distrib w diag vu (aq_comm w gv rv) (am_zero_right w rv)
  exact ⟨⟨⟨_,_,uu,aq_comm w vh rh,az_difference w (an_swap w top) neg (an_swap w old)⟩,
    ⟨_,_,uh,hg,left⟩⟩,⟨⟨_,_,vu,gv,right⟩,
    ⟨_,_,vh,gg,an_swap w (az_difference w bottom neg (an_swap w old))⟩⟩⟩

#print axioms MatrixPair
#print axioms matrix_total
#print axioms matrix_axes
#print axioms matrix_single
#print axioms matrix_basis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
