import ReturnArithmeticCubic
import ReturnArithmeticMeasure

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Division on recovered scalars. The zero denominator uses the convention
    of the reciprocal table. It is excluded from geometric normalization. -/
def hs_div (Q : X → X → Prop) (e o a b t : X) :=
  ∃ i, ac_recip Q e o b i ∧ am_mul Q e o a i t

theorem hs_div_zero (w : rw_marked Q e o f M D P) (h : hs_div Q e o a b t) :
    SameRow Q t o ↔ SameRow Q a o ∨ SameRow Q b o := by
  obtain ⟨_,inv,prod⟩ := h
  have eq := ac_recip_zero w inv
  exact (am_zero w prod).trans
    ⟨fun r => r.elim Or.inl (fun z => .inr (eq.mp z)),
     fun r => r.elim Or.inl (fun z => .inr (eq.mpr z))⟩

theorem hs_div_unique (w : rw_marked Q e o f M D P)
    (h : hs_div Q e o a b t) (g : hs_div Q e o c d u)
    (ac : SameRow Q a c) (bd : SameRow Q b d) : SameRow Q t u := by
  obtain ⟨_,i,mul⟩ := h
  obtain ⟨_,j,prod⟩ := g
  exact am_congr w mul prod ac (ac_recip_unique w i j bd)

theorem hs_div_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ t, hs_div Q e o a b t ∧ Aligned Q e t := by
  obtain ⟨i,h⟩ := ac_recip_total w rb
  have ri : Aligned Q e i := by
    rcases h with ⟨_,z⟩|inv
    · exact am_along (am_null w) (am_rev z)
    exact ad_axis w (am_reverse w inv)
  obtain ⟨t,mul,_⟩ := am_total w ra i
  exact ⟨t,⟨i,h,mul⟩,am_closed w mul ri⟩

theorem hs_div_exact (w : rw_marked Q e o f M D P)
    (rb : Aligned Q e b) (nb : ¬ SameRow Q b o) :
    hs_div Q e o a b t ↔ am_mul Q e o t b a := by
  constructor
  · rintro ⟨i,h,mul⟩
    have bi := h.resolve_left (fun z => nb z.1)
    exact am_compose w mul (am_reverse w bi) (am_one_right w (ad_axis w mul))
  intro m
  obtain ⟨i,_,_,_,bi,_⟩ := am_inverse w rb nb
  exact ⟨i,.inr bi,am_compose w m bi (am_one_right w (ad_axis w m))⟩

/-- Positive and negative signs are read as row equality and additive inversion. -/
def hs_sign (Q : X → X → Prop) (o : X) (sign : Bool) (a b : X) : Prop :=
  match sign with
  | true => SameRow Q a b
  | false => IntrinsicSum Q a b o

theorem hs_sign_total (w : rw_marked Q e o f M D P) (sign : Bool) (a : X) :
    ∃ b, hs_sign Q o sign a b := by
  cases sign with
  | true => exact ⟨a,am_refl⟩
  | false =>
    obtain ⟨b,h,_⟩ := (an_group w).inverse a
    exact ⟨b,h⟩

theorem hs_sign_unique (w : rw_marked Q e o f M D P)
    (h : hs_sign Q o sign a b) (g : hs_sign Q o sign c d)
    (ac : SameRow Q a c) : SameRow Q b d := by
  cases sign with
  | true => exact am_trans (am_rev h) (am_trans ac g)
  | false => exact an_unique w ((ag_rows w ac am_refl am_refl).mp h) g

theorem hs_sign_zero (w : rw_marked Q e o f M D P)
    (h : hs_sign Q o sign a b) : SameRow Q b o ↔ SameRow Q a o := by
  cases sign with
  | true => exact ⟨am_trans h,am_trans (am_rev h)⟩
  | false =>
    have z := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
    exact ⟨fun r => an_unique w (an_swap w ((ag_rows w am_refl r am_refl).mp h)) z,
      fun r => an_unique w ((ag_rows w r am_refl am_refl).mp h) z⟩

theorem hs_sign_axis (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (h : hs_sign Q o sign a b) : Aligned Q e b := by
  cases sign with
  | true => exact am_along ra h
  | false => exact az_diff_axis w ra (am_null w) h

theorem hs_sign_star (w : rw_marked Q e o f M D P) (st : am_star Q e o a c)
    (h : hs_sign Q o sign a b) (g : hs_sign Q o sign c d) : am_star Q e o b d := by
  cases sign with
  | true => exact am_star_move w st h g
  | false =>
    obtain ⟨j,_,bj,_⟩ := am_star_total w (az_diff_axis w (am_star_axis w st) (am_null w) h)
    obtain ⟨k,sum⟩ := (an_group w).reversible.toProbeSum.total c j
    have ko := am_star_congr w (ap_star_add w st bj h sum) am_star_zero am_refl
    exact am_star_move w bj am_refl (an_unique w ((ag_rows w am_refl am_refl ko).mp sum) g)

/-- Homogeneous pairing on a scalar and a plane row in each argument.
    At the unit this reads 1 + h(x,y) or 1 − h(x,y). -/
def hs_pair (Q : X → X → Prop) (e o : X) (sign : Bool) (a x b y r : X) :=
  ∃ i u v t, am_star Q e o b i ∧ am_mul Q e o a i u ∧ ap_value Q e o x y v ∧
    hs_sign Q o sign v t ∧ IntrinsicSum Q u t r

theorem hs_total (w : rw_marked Q e o f M D P) (sign : Bool)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (x y : X) :
    ∃ r, hs_pair Q e o sign a x b y r := by
  obtain ⟨i,_,bi,_⟩ := am_star_total w rb
  obtain ⟨u,ai,_⟩ := am_total w ra i
  obtain ⟨v,xy,_⟩ := ap_total w x y
  obtain ⟨t,vt⟩ := hs_sign_total w sign v
  obtain ⟨r,ut⟩ := (an_group w).reversible.toProbeSum.total u t
  exact ⟨r,i,u,v,t,bi,ai,xy,vt,ut⟩

theorem hs_axis (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r) : Aligned Q e r := by
  obtain ⟨_,_,_,_,bi,ai,xy,vt,ut⟩ := h
  exact an_sum_axis w (am_closed w ai (am_star_axis w (am_star_rev w bi)))
    (hs_sign_axis w xy.1 vt) ut

theorem hs_unique (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r) (k : hs_pair Q e o sign a x b y s) :
    SameRow Q r s := by
  obtain ⟨_,_,_,_,bi,ai,xy,vt,ut⟩ := h
  obtain ⟨_,_,_,_,bj,aj,yx,ls,sum⟩ := k
  have first := am_congr w ai aj am_refl (am_star_congr w bi bj am_refl)
  have last := hs_sign_unique w vt ls (ap_unique w xy yx)
  exact (an_group w).single ((ag_rows w first last am_refl).mp ut) sum

theorem hs_zero (w : rw_marked Q e o f M D P) (h : hs_pair Q e o sign a x b y r) :
    SameRow Q r o ↔ hs_pair Q e o sign a x b y o := by
  refine ⟨?_,hs_unique w h⟩
  intro zero
  obtain ⟨i,u,v,t,bi,ai,xy,vt,ut⟩ := h
  exact ⟨i,u,v,t,bi,ai,xy,vt,(ag_rows w am_refl am_refl zero).mp ut⟩

theorem hs_adjoint (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r) (k : hs_pair Q e o sign b y a x s) :
    am_star Q e o r s := by
  obtain ⟨_,_,_,_,bi,ai,xy,vt,ut⟩ := h
  obtain ⟨_,_,_,_,aj,bj,yx,ls,sum⟩ := k
  exact ap_star_add w (am_anti w aj (am_star_rev w bi) ai bj)
    (hs_sign_star w (aq_star w xy yx) vt ls) ut sum

#print axioms hs_div
#print axioms hs_div_zero
#print axioms hs_div_unique
#print axioms hs_div_total
#print axioms hs_div_exact
#print axioms hs_sign
#print axioms hs_sign_total
#print axioms hs_sign_unique
#print axioms hs_sign_zero
#print axioms hs_sign_axis
#print axioms hs_sign_star
#print axioms hs_pair
#print axioms hs_total
#print axioms hs_axis
#print axioms hs_unique
#print axioms hs_zero
#print axioms hs_adjoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
