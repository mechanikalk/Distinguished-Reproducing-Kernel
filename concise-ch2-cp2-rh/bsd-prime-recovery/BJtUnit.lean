import BIcReturn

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

/-- A nonzero signed count in the unit box acts twice as the identity. -/
theorem bjt_twice (w : rw_marked Q e o f M D P)
    (ha : Whole Q e o a) (na : ¬ SameRow Q a o) (box : Box Q e o a e)
    (ak : am_mul Q e o a k l) : am_mul Q e o a l k := by
  obtain ⟨r,aa,_⟩ := am_total w (ad_axis w ak) a
  have re := count_bound_antisymm w (bk_upper w (bq_box_mul w box box aa am_one_left))
    (be_pos w (whole_square w ha aa) (aq_live w aa na na))
  exact bhc_assoc w (am_move w aa am_refl am_refl re) ak am_one_left

/-- For either unit sign the factor a times the negative predecessor of
    an odd prime lies outside the unit box. The same factor works for
    all inputs of the two successive signed relations. -/
theorem bjt_unit (w : rw_marked Q e o f M D P)
    (ha : Whole Q e o a) (na : ¬ SameRow Q a o) (box : Box Q e o a e)
    (hp : CountPrime Q e o p) (odd : ¬ IntrinsicSum Q e e p) :
    ∃ b, Whole Q e o b ∧ ¬ Box Q e o b e ∧
      (∃ r, rc_count Q e o r ∧ IntrinsicSum Q r e p ∧ Box Q e o b r) ∧
      ∀ x y z u v t k l, am_mul Q e o a x u → IntrinsicSum Q z y u →
        am_mul Q e o a z v → am_mul Q e o p x t → IntrinsicSum Q k t v →
        am_mul Q e o a k l → ∃ g, am_mul Q e o b x g ∧ IntrinsicSum Q l y g := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have ra := am_star_axis w (whole_real w ha)
  obtain ⟨d,hd,dp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nd : ¬ SameRow Q d o := fun h =>
    hp.2.2.1 (am_rev ((rc_add_zero w h).mp (an_swap w dp)))
  obtain ⟨q,dq⟩ := grp.reversible.onto d o
  obtain ⟨b,aq,_⟩ := am_total w ra q
  have hb := whole_mul w ha (whole_neg w (.inl hd) dq) aq
  refine ⟨b,hb,?_,⟨d,hd,dp,bq_box_mul w box (be_neg w dq (be_self w hd)) aq am_one_left⟩,?_⟩
  · intro small
    have ab := bjt_twice w ha na box aq
    have bound := be_neg w (an_swap w dq) (bq_box_mul w box small ab am_one_left)
    have de := count_bound_antisymm w (bk_upper w bound) (be_pos w hd nd)
    exact odd ((ag_rows w de am_refl am_refl).mp dp)
  obtain ⟨c,ap,_⟩ := am_total w ra p
  have qp := az_rotate w (an_swap w dq) dp (zero e).1
  have bc := ag_distrib w qp aq ap (am_one_right w ra)
  intro x y z u v t k l ax zy az px kt ak
  obtain ⟨g,bx,_⟩ := am_total w (am_star_axis w (whole_real w hb)) x
  obtain ⟨r,at',_⟩ := am_total w ra t
  have lr := ag_distrib w kt ak at' (bjt_twice w ha na box az)
  have gr := ad_right w grp bc bx (am_compose w ap px at') ax
  obtain ⟨h,ly⟩ := grp.reversible.toProbeSum.total l y
  have hg := grp.cancel (az_rotate w (an_swap w lr) ly zy) (an_swap w gr) am_refl
  exact ⟨g,bx,(ag_rows w am_refl am_refl hg).mp ly⟩

#print axioms bjt_twice
#print axioms bjt_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
