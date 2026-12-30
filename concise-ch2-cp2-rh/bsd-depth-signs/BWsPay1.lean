import BMdReturn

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

/-- Clear a charge after multiplying the index and the clearing by
    the same p. Adding it to the signed entry leaves a count. -/
theorem bws_pay_balance (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (pl : am_mul Q e o p l q) (pd : am_mul Q e o p d g)
    (qx : am_mul Q e o q x i) (gu : am_mul Q e o g u t)
    (it : IntrinsicSum Q i t s)
    (charge : (rc_count Q e o x ∧ SameRow Q u o) ∨
      ∃ a b, am_mul Q e o l x a ∧ am_mul Q e o d u b ∧ IntrinsicSum Q a b o) :
    rc_count Q e o s := by
  rcases charge with ⟨hx,uo⟩|⟨a,b,lx,du,ab⟩
  · have to' := (am_zero w gu).mpr (.inr uo)
    exact count_move w (count_mul w hq hx qx) ((rc_add_zero w to').mp it)
  have io := ag_distrib w ab (bhc_assoc w pl lx qx) (bhc_assoc w pd du gu)
    (am_zero_right w (ad_axis w pl))
  exact rc_null ((an_group w).single it io)

/-- If the charge on y is nonzero, its exact cancellation of
    the signed term gives pv ≤ pu+a at the common index d. -/
theorem bws_pay_prime (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hl : rc_count Q e o l)
    (hp : rc_count Q e o p) (pj : am_mul Q e o p j d)
    (xz : IntrinsicSum Q x z y) (hx : Whole Q e o x) (hy : Whole Q e o y) (hz : Whole Q e o z)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) (ha : rc_count Q e o a)
    (left : (rc_count Q e o x ∧ SameRow Q u o) ∨
      ∃ i t, am_mul Q e o l x i ∧ am_mul Q e o d u t ∧ IntrinsicSum Q i t o)
    (right : (rc_count Q e o y ∧ SameRow Q v o) ∨
      ∃ i t, am_mul Q e o l y i ∧ am_mul Q e o d v t ∧ IntrinsicSum Q i t o)
    (prev : (rc_count Q e o z ∧ SameRow Q a o) ∨
      ∃ i t, am_mul Q e o l z i ∧ am_mul Q e o j a t ∧ IntrinsicSum Q i t o)
    (pu : am_mul Q e o p u b) (pv : am_mul Q e o p v c)
    (br : IntrinsicSum Q b a r) : Within Q e o c r := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hr := count_add w (count_mul w hp hu pu) ha br
  rcases right with ⟨_,vo⟩|⟨i,t,ly,dv,it⟩
  · have co := (am_zero w pv).mpr (.inr vo)
    exact ⟨r,hr,an_swap w ((rc_add_zero w co).mpr am_refl)⟩
  obtain ⟨q,hq,pl⟩ := cd_mul w hp hl
  obtain ⟨g,hg,pd⟩ := cd_mul w hp hd
  have rq := cd_axis w hq
  obtain ⟨x',xq,_⟩ := am_total w (am_star_axis w (whole_real w hx)) q
  obtain ⟨y',yq,_⟩ := am_total w (am_star_axis w (whole_real w hy)) q
  obtain ⟨z',zq,_⟩ := am_total w (am_star_axis w (whole_real w hz)) q
  have qx := aq_comm w xq rq
  have qy := aq_comm w yq rq
  have qz := aq_comm w zq rq
  obtain ⟨u',_,gu⟩ := cd_mul w hg hu
  obtain ⟨v',_,gv⟩ := cd_mul w hg hv
  obtain ⟨a',_,da⟩ := cd_mul w hd ha
  obtain ⟨r',_,dr⟩ := cd_mul w hd hr
  obtain ⟨s,xu⟩ := plus x' u'
  obtain ⟨m,za⟩ := plus z' a'
  obtain ⟨n,sm⟩ := plus s m
  have hs := bws_pay_balance w hq pl pd qx gu xu left
  have hm := bws_pay_balance w hq pl pj qz da za prev
  have hn := count_add w hs hm sm
  have dp := aq_comm w pd (cd_axis w hd)
  have ua := ag_distrib w br (bhc_assoc w dp pu gu) da dr
  have yr := bp_grid w xu za sm (ag_distrib w xz qx qz qy) ua
  have yv := ag_distrib w it (bhc_assoc w pl ly qy) (bhc_assoc w pd dv gv)
    (am_zero_right w (cd_axis w hp))
  exact be_order w hd nd (count_mul w hp hv pv) hr (bhc_assoc w dp pv gv) dr
    (be_skip w (an_swap w yv) (an_swap w yr)
      ⟨n,hn,(grp.reversible.toProbeSum.zero (ra_origin w) n).1⟩)

#print axioms bws_pay_balance
#print axioms bws_pay_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
