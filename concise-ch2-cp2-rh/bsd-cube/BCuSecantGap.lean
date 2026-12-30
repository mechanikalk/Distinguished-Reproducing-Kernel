import BSpReturn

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
variable {g h A B C U V R S T W : X}

/-- The divided difference x² + u(x+u) + A, also defined at u = x. -/
def BCuQuot (Q : X → X → Prop) (e o A x u h : X) : Prop :=
  ∃ a l b c, am_mul Q e o x x a ∧ IntrinsicSum Q x u l ∧
    am_mul Q e o u l b ∧ IntrinsicSum Q b a c ∧ IntrinsicSum Q c A h

theorem bcu_quot (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (ru : Aligned Q e u) (A : X) :
    ∃ h, BCuQuot Q e o A x u h := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,xx,_⟩ := am_total w rx x
  obtain ⟨l,xu⟩ := plus x u
  obtain ⟨b,ul,_⟩ := am_total w ru l
  obtain ⟨c,ba⟩ := plus b a
  obtain ⟨h,cA⟩ := plus c A
  exact ⟨h,a,l,b,c,xx,xu,ul,ba,cA⟩

/-- Multiply the divided difference by u−x. The cubic change passes
    through u x², and the linear change contributes A(u−x). -/
theorem bcu_quot_gap (w : rw_marked Q e o f M D P)
    (left : hs_cube Q e o x U) (right : hs_cube Q e o u V)
    (Ax : am_mul Q e o A x p) (Au : am_mul Q e o A u q)
    (Up : IntrinsicSum Q U p R) (Vq : IntrinsicSum Q V q S)
    (form : BCuQuot Q e o A x u h) (xg : IntrinsicSum Q x g u)
    (gh : am_mul Q e o g h W) : IntrinsicSum Q R W S := by
  obtain ⟨a,l,b,c,xx,xu,ul,ba,cA⟩ := form
  obtain ⟨_,xx',xa'⟩ := left
  obtain ⟨_,uu,ub⟩ := right
  have xa := am_move w xa' am_refl (am_congr w xx' xx am_refl am_refl) am_refl
  have rg := ad_axis w gh
  obtain ⟨_,ua,_⟩ := am_total w (ad_axis w uu) a
  obtain ⟨_,ga,_⟩ := am_total w rg a
  obtain ⟨_,gb,_⟩ := am_total w rg b
  obtain ⟨_,gc,_⟩ := am_total w rg c
  obtain ⟨_,gA,_⟩ := am_total w rg A
  obtain ⟨_,gl,_⟩ := am_total w rg l
  have step := bp_square_gap w xx uu xu xg gl
  have old := ad_right w (an_group w) xg xa ga ua
  have last := ag_distrib w step ua (packet_commute w gl ul gb) ub
  have cube := az_rotate w old (an_swap w (ag_distrib w ba gb ga gc)) last
  have linear := ag_distrib w xg Ax (aq_comm w gA (ad_axis w Ax)) Au
  exact bp_grid w cube linear Vq Up (ag_distrib w cA gc gA gh)

/-- Replacing u by z changes the divided difference by (z−u)(x+u+z). -/
theorem bcu_quot_step (w : rw_marked Q e o f M D P)
    (old : BCuQuot Q e o A x u h) (new : BCuQuot Q e o A x z k)
    (xu : IntrinsicSum Q x u l) (lz : IntrinsicSum Q l z r)
    (ug : IntrinsicSum Q u g z) (gr : am_mul Q e o g r s) : IntrinsicSum Q h s k := by
  have grp := an_group w
  obtain ⟨a,L,b,c,xx,xL,uL,ba,cA⟩ := old
  obtain ⟨a',L',b',c',xx',xL',zL',ba',cA'⟩ := new
  have Lz := (ag_rows w (grp.single xu xL) am_refl am_refl).mp lz
  have rg := ad_axis w gr
  have rz := ad_axis w zL'
  obtain ⟨_,gL,_⟩ := am_total w rg L
  obtain ⟨_,gz,_⟩ := am_total w rg z
  obtain ⟨_,zL,_⟩ := am_total w rz L
  have first := ad_right w grp ug uL gL zL
  have last := ag_distrib w (bp_sum w xL xL' ug) zL (aq_comm w gz rz) zL'
  have bs := az_rotate w first (ag_distrib w Lz gL gz gr) last
  have eq := am_congr w xx' xx am_refl am_refl
  have cs := bp_sum w (an_swap w ba) (an_swap w ((ag_rows w am_refl eq am_refl).mp ba')) bs
  exact bp_sum w (an_swap w cA) (an_swap w cA') cs

#print axioms BCuQuot
#print axioms bcu_quot
#print axioms bcu_quot_gap
#print axioms bcu_quot_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
