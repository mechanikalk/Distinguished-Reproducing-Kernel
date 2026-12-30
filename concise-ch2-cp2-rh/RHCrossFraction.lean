import RHJoinGeometry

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

/-- The four entries are ca, db, cb, da in that order.
    Only cb and da have to be live. -/
def CrossFraction (Q : X → X → Prop) (e o a b c d r : X) : Prop :=
  ∃ i j, am_mul Q e o a b i ∧ am_mul Q e o c d j ∧ ¬ SameRow Q j o ∧ am_mul Q e o r j i

theorem fraction_at (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b i) (cd : am_mul Q e o c d j) :
    CrossFraction Q e o a b c d r ↔ ¬ SameRow Q j o ∧ am_mul Q e o r j i := by
  constructor
  · rintro ⟨_,_,one,two,nj,prod⟩
    have eq := am_congr w two cd am_refl am_refl
    exact ⟨fun z => nj (am_trans eq z),am_move w prod am_refl eq (am_congr w one ab am_refl am_refl)⟩
  exact fun h => ⟨i,j,ab,cd,h⟩

theorem fraction_change (w : rw_marked Q e o f M D P)
    (aa : SameRow Q a a') (bb : SameRow Q b b') (cc : SameRow Q c c') (dd : SameRow Q d d')
    (h : CrossFraction Q e o a b c d r) : CrossFraction Q e o a' b' c' d' r := by
  obtain ⟨i,j,ab,cd,g⟩ := h
  exact ⟨i,j,am_move w ab aa bb am_refl,am_move w cd cc dd am_refl,g⟩

theorem fraction_domain (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d) :
    (∃ r, CrossFraction Q e o a b c d r) ↔ ¬ SameRow Q c o ∧ ¬ SameRow Q d o := by
  constructor
  · rintro ⟨_,_,_,_,cd,nj,_⟩
    exact ⟨fun z => nj ((am_zero w cd).mpr (.inl z)),fun z => nj ((am_zero w cd).mpr (.inr z))⟩
  rintro ⟨nc,nd⟩
  obtain ⟨i,ab,_⟩ := am_total w ra b
  obtain ⟨j,cd,_⟩ := am_total w rc d
  have nj := aq_live w cd nc nd
  obtain ⟨r,rj⟩ := ap_divide w (am_closed w cd rd) (am_closed w ab rb) nj
  exact ⟨r,i,j,ab,cd,nj,rj⟩

/-- The individual factors may scale differently. It suffices for the
    products of the two numerator and two denominator scales to agree. -/
theorem fraction_scale (w : rw_marked Q e o f M D P)
    (ij : am_mul Q e o i j m) (kl : am_mul Q e o k l m) (nm : ¬ SameRow Q m o)
    (ia : am_mul Q e o i a a') (jb : am_mul Q e o j b b')
    (kc : am_mul Q e o k c c') (ld : am_mul Q e o l d d')
    (ra : Aligned Q e a) (rc : Aligned Q e c) :
    CrossFraction Q e o a b c d r ↔ CrossFraction Q e o a' b' c' d' r := by
  obtain ⟨u,ab,_⟩ := am_total w ra b
  obtain ⟨v,cd,_⟩ := am_total w rc d
  have rm := am_closed w ij (ad_axis w jb)
  obtain ⟨_,mu,_⟩ := am_total w rm u
  obtain ⟨v',mv,_⟩ := am_total w rm v
  refine (fraction_at w ab cd).trans (Iff.trans ?_
    (fraction_at w (aq_quad w ij ab ia jb mu) (aq_quad w kl cd kc ld mv)).symm)
  constructor
  · rintro ⟨nv,rv⟩
    obtain ⟨_,rv',_⟩ := am_total w (ad_axis w rv) v'
    exact ⟨aq_live w mv nm nv,am_move w rv' am_refl am_refl (az_actions w (ap_star_add w) mv rv' rv mu)⟩
  rintro ⟨nv',rv'⟩
  obtain ⟨z,rv,_⟩ := am_total w (ad_axis w rv') v
  obtain ⟨_,mz,_⟩ := am_total w rm z
  have eq := az_actions w (ap_star_add w) mv rv' rv mz
  exact ⟨fun z => nv' ((am_zero w mv).mpr (.inr z)),
    am_move w rv am_refl am_refl ((am_cancel w nm mz mu).mpr (am_rev eq))⟩

theorem fraction_star (w : rw_marked Q e o f M D P)
    (aa : am_star Q e o a a') (bb : am_star Q e o b b') (cc : am_star Q e o c c')
    (dd : am_star Q e o d d') (rs : am_star Q e o r s)
    (h : CrossFraction Q e o a b c d r) : CrossFraction Q e o a' b' c' d' s := by
  obtain ⟨i,j,ab,cd,nj,rj⟩ := h
  obtain ⟨u,ab',_⟩ := am_total w (am_star_axis w (am_star_rev w aa)) b'
  obtain ⟨v,cd',_⟩ := am_total w (am_star_axis w (am_star_rev w cc)) d'
  have jv := ac_star_product w cc dd cd cd'
  obtain ⟨_,sv,_⟩ := am_total w (am_star_axis w (am_star_rev w rs)) v
  have eq := am_star_congr w (ac_star_product w rs jv rj sv) (ac_star_product w aa bb ab ab') am_refl
  exact ⟨u,v,ab',cd',fun z => nj ((aq_star_zero w jv).mp z),am_move w sv am_refl am_refl eq⟩

#print axioms CrossFraction
#print axioms fraction_at
#print axioms fraction_change
#print axioms fraction_domain
#print axioms fraction_scale
#print axioms fraction_star
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
