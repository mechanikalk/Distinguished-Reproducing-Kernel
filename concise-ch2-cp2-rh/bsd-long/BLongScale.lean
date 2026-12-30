import BLongClear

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Use the signed coefficient on the exact part and its magnitude
    only on the local error. Both scans use one clearing. -/
theorem blong_scale (w : rw_marked Q e o f M D P)
    {x₂ y₂ z₂ w₁ u₁ : X}
    (hl : rc_count Q e o l) (hr : rc_count Q e o r) (hn : rc_count Q e o n)
    (hi : rc_count Q e o i) (hq : rc_count Q e o q)
    (hy : Whole Q e o y) (hx : Whole Q e o x)
    (hh : rc_count Q e o h) (sign : SameRow Q y h ∨ IntrinsicSum Q h y o)
    (di : IntrinsicSum Q d i r) (dq : am_mul Q e o d q l)
    (qy : am_mul Q e o q y z) (yv : am_mul Q e o y v x)
    (iy : am_mul Q e o i y j) (iz : am_mul Q e o i z k)
    (ii : am_mul Q e o i i a) (na : am_mul Q e o n a b)
    (dv : am_mul Q e o d v u) (uu : IntrinsicSum Q u u s)
    (dn : am_mul Q e o d n m) (mm : IntrinsicSum Q m m r₁)
    (gap : BCnGap Q e o s b r₁)
    (ll : IntrinsicSum Q l l c) (nl : am_mul Q e o n l p)
    (nr : am_mul Q e o n r t) (nc : am_mul Q e o n c g)
    (cx : am_mul Q e o c x x₂) (pj : am_mul Q e o p j y₂) (tk : am_mul Q e o t k z₂)
    (gh : am_mul Q e o g h w₁) (add : IntrinsicSum Q x₂ y₂ u₁) :
    BCnGap Q e o u₁ z₂ w₁ := by
  have hz := whole_mul w (.inl hq) hy qy
  have hk := whole_mul w (.inl hi) hz iz
  obtain ⟨m',_,qh⟩ := cd_mul w hq hh
  obtain ⟨u',hu',hn'⟩ := cd_mul w hh hn
  have hc := count_add w hl hl ll
  have cn := aq_comm w nc (cd_axis w hc)
  have cu := bhc_assoc w cn (aq_comm w hn' (cd_axis w hn)) gh
  have cost := blong_double w hq hl (cd_axis w hu') dq qh hn' dn mm ll cu
  have hit := blong_double w hq hl (am_star_axis w (whole_real w hx)) dq qy yv dv uu ll cx
  obtain ⟨f',zb,_⟩ := am_total w (am_star_axis w (whole_real w hz)) b
  have fk := blong_restore w hl hr (count_mul w hn (count_mul w hi hi ii) na)
    (am_star_axis w (whole_real w hk)) di dq qy iy iz ii na nl nr pj tk zb
  have price : Box Q e o z m' := bq_box_mul w ⟨q,hq,bo_inside w,.inl am_refl⟩
    ⟨h,hh,bo_inside w,sign⟩ qy qh
  obtain ⟨i',fi,small⟩ := bcn_gap_scale w gap price hit zb cost
  exact ⟨i',defect_assoc w (an_swap w fk) fi (an_swap w add),small⟩

#print axioms blong_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
