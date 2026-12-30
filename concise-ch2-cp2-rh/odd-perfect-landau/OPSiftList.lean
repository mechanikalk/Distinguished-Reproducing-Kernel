import OPSiftBudget

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A list of primes above one common width fits any allowance covering
    two places per prime in each of the B blocks. Carry the unused
    allowance unchanged through the row removals. -/
theorem op_sift_list {B : X} {C : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hB : rc_count Q e o B) (mb : am_mul Q e o m B g)
    (kg : Within Q e o k g) (db : am_mul Q e o d B j)
    (prod : OPRowProduct Q e o C a y)
    (big : ∀ c, C c → CountPrime Q e o c ∧ Smaller Q e o m c)
    (ja : am_mul Q e o j a z) (cap : Within Q e o z r) :
    OPSiftBudget Q e o d k C r := by
  intro R start step
  have hj := count_mul w (rc_succ (count_one w) two) hB db
  obtain ⟨b,hb,zb⟩ := cap
  refine op_row_induct prod (fun U i _ =>
    (∀ c, U c → CountPrime Q e o c ∧ Smaller Q e o m c) →
    ∀ z r, am_mul Q e o j i z → IntrinsicSum Q z b r → R U r) ?_ ?_ big z r ja zb
  · intro U i _ empty io _ _ z r ji zb
    exact start U r empty (count_add w (rc_null ((am_zero w ji).mpr (.inr io))) hb zb)
  intro U V c i l x y uc _ drop rest ih il _ big z r jl zb
  obtain ⟨p,hp,ji⟩ := cd_mul w hj (op_row_counts w rest).1
  obtain ⟨q,pb⟩ := (an_group w).reversible.toProbeSum.total p b
  have pj := ag_distrib w il ji (am_one_right w (cd_axis w hj)) jl
  obtain ⟨pc,mc⟩ := big c uc
  exact step U V c m B g j q r uc drop pc hm nm mc hB mb kg db (count_add w hp hb pb)
    (an_swap w (az_rotate w (an_swap w pj) pb zb))
    (ih (fun a va => big a ((drop a).mp va).1) p q ji pb)

/-- At width (2K)a and scan length Kr = mB, cancellation gives
    the exact allowance r = (2B)a. In particular K may be 288. -/
theorem op_sift_list_scale {B K W : X} {C : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hK : rc_count Q e o K) (nK : ¬ SameRow Q K o)
    (kd : am_mul Q e o K d W) (wa : am_mul Q e o W a m)
    (hB : rc_count Q e o B) (mb : am_mul Q e o m B k) (kr : am_mul Q e o K r k)
    (prod : OPRowProduct Q e o C a y)
    (big : ∀ c, C c → CountPrime Q e o c ∧ Smaller Q e o m c) :
    OPSiftBudget Q e o d k C r := by
  have hd := rc_succ (count_one w) two
  have ha := (op_row_counts w prod).1
  obtain ⟨x,hx,ab⟩ := cd_mul w ha hB
  obtain ⟨z,hz,dx⟩ := cd_mul w hd hx
  have kz := op_reassociate w kd dx (op_reassociate w wa ab mb)
  have zr := (am_cancel w nK kz kr).mpr am_refl
  rcases hs_row_cases w a o with ao|na
  · intro R start _
    refine start C r ?_ (count_move w hz zr)
    intro c hit
    obtain ⟨U,i,v,_,rest,ia,_⟩ := op_row_strip w prod hit (big c hit).1.1
    exact roc_live w (op_row_counts w rest).1 ia ao
  have hm := count_mul w (count_mul w hK hd kd) ha wa
  have nm := aq_live w wa (aq_live w kd nK (roc_live w (count_one w) two)) na
  obtain ⟨j,_,db⟩ := cd_mul w hd hB
  have ja := am_compose w db (aq_comm w ab (cd_axis w hB)) dx
  exact op_sift_list w two hm nm hB mb ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    db prod big ja ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr zr⟩

#print axioms op_sift_list
#print axioms op_sift_list_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
