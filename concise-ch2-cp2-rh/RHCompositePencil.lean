import RHPencilLaws
import RHPrimeBisector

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

/-- Test the proposed second root against a pencil of four incident
    lines. The predicted output is never used to specify the lifts. -/
def PencilHit (Q : X → X → Prop) (e o f : X) (sign : Bool) (r s : X) : Prop :=
  ∃ z t, IntrinsicSum Q r f z ∧ IntrinsicSum Q e f t ∧
    PencilCross Q e o f sign (e,o,o) (o,o,e) (o,e,o) (o,r,e) (o,e,e) f e z t s

theorem hit_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) (sign : Bool)
    (rr : Aligned Q e r) : PencilHit Q e o f sign r s ↔ am_star Q e o r s := by
  constructor
  · rintro ⟨_,_,rf,ef,read⟩
    exact (pencil_chart w pin sign rr rf ef).mp read
  intro h
  obtain ⟨z,rf⟩ := (an_group w).reversible.toProbeSum.total r f
  obtain ⟨t,ef⟩ := (an_group w).reversible.toProbeSum.total e f
  exact ⟨z,t,rf,ef,(pencil_chart w pin sign rr rf ef).mpr h⟩

theorem column_products (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c)
    (na : ¬ SameRow Q a o) (nc : ¬ SameRow Q c o)
    (ad : am_mul Q e o a d i) (bc : am_mul Q e o b c j) :
    SamePolar Q e o true a b c d ↔ SameRow Q i j := by
  refine (polar_row_iff w ra rc).trans ?_
  constructor
  · rintro ⟨k,_,ka,kb⟩
    exact az_actions w (ap_star_add w) (aq_comm w kb rb) ad (aq_comm w ka ra) bc
  intro eq
  obtain ⟨k,ka⟩ := ap_divide w ra rc na
  have nk := fun z => nc ((am_zero w ka).mpr (.inl z))
  obtain ⟨t,kb,_⟩ := am_total w (ad_axis w ka) b
  obtain ⟨_,at',_⟩ := am_total w ra t
  have h := az_actions w (ap_star_add w) (aq_comm w kb rb) at' (aq_comm w ka ra) bc
  have td := (am_cancel w na at' ad).mpr (am_trans h (am_rev eq))
  exact ⟨k,nk,ka,am_move w kb am_refl am_refl td⟩

theorem product_test (w : rw_marked Q e o f M D P)
    (ry : Aligned Q e y) (ny : ¬ SameRow Q y o) (nu : ¬ SameRow Q u o)
    (xl : am_star Q e o x l) (up : am_star Q e o u p)
    (xu : am_mul Q e o x u a) (yv : am_mul Q e o y v b) :
    SamePolar Q e o true y l p v ↔ am_star Q e o a b := by
  have rl := am_star_axis w (am_star_rev w xl)
  have rp := am_star_axis w (am_star_rev w up)
  obtain ⟨_,lp,_⟩ := am_total w rl p
  have star := ac_star_product w xl up xu lp
  exact (column_products w ry rl rp ny (fun z => nu ((aq_star_zero w up).mp z)) yv lp).trans
    ⟨fun h => am_star_move w star am_refl (am_rev h),fun h => am_star_congr w h star am_refl⟩

/-- The two readings use (xv,yu) and (xu,yv). In both cases the
    product of the pencil input and its target is mn. -/
theorem composite_matches (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pn : ro_positive Q e o n) (pm : ro_positive Q e o m) (nm : am_mul Q e o n m k)
    (rv : Aligned Q e v) (ry : Aligned Q e y) (uv : am_mul Q e o u v n) (xy : am_mul Q e o x y m)
    (up : am_star Q e o u p) (xl : am_star Q e o x l) :
    ∃ a b c d, am_mul Q e o x v a ∧ am_mul Q e o y u b ∧
      am_mul Q e o x u c ∧ am_mul Q e o y v d ∧ am_mul Q e o a b k ∧ am_mul Q e o c d k ∧
      ∀ sign, (SamePolar Q e o true y l v p ↔ PencilHit Q e o f sign a b) ∧
        (SamePolar Q e o true y l p v ↔ PencilHit Q e o f sign c d) := by
  have nu := fun z => pn.2 ((am_zero w uv).mpr (.inl z))
  have nv := fun z => pn.2 ((am_zero w uv).mpr (.inr z))
  have ny := fun z => pm.2 ((am_zero w xy).mpr (.inr z))
  have ru := ad_axis w uv
  have rx := ad_axis w xy
  have rp := am_star_axis w (am_star_rev w up)
  obtain ⟨g,rg,vg,_⟩ := am_star_total w rv
  obtain ⟨j,pg,_⟩ := am_total w rp g
  have eq := am_star_congr w (ro_self w pn.1) (ac_star_product w up vg uv pg) am_refl
  have flip := (column_products w rv rp rg nv (fun z => nv ((aq_star_zero w vg).mp z))
    (aq_comm w uv rv) pg).mpr eq
  have replace : SamePolar Q e o true y l v p ↔ SamePolar Q e o true y l g u :=
    ⟨fun h a b => (h a b).trans (flip a b),fun h a b => (h a b).trans (flip a b).symm⟩
  obtain ⟨a,xv,_⟩ := am_total w rx v
  obtain ⟨b,yu,_⟩ := am_total w ry u
  obtain ⟨c,xu,_⟩ := am_total w rx u
  obtain ⟨d,yv,_⟩ := am_total w ry v
  have mn := aq_comm w nm (am_closed w xy ry)
  refine ⟨a,b,c,d,xv,yu,xu,yv,aq_quad w xy (aq_comm w uv rv) xv yu mn,aq_quad w xy uv xu yv mn,?_⟩
  intro sign
  exact ⟨replace.trans ((product_test w ry ny nv xl vg xv yu).trans
    (hit_iff w pin sign (am_closed w xv rv)).symm),
    (product_test w ry ny nu xl up xu yv).trans (hit_iff w pin sign (am_closed w xu ru)).symm⟩

#print axioms PencilHit
#print axioms hit_iff
#print axioms column_products
#print axioms product_test
#print axioms composite_matches
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
