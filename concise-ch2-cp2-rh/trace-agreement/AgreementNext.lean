import AgreementStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {g h U H V G A B C D I J K L R T W Y Z : X}

/-- Two distinct norms can take the same product only on the zero row. -/
theorem gap_cancel (w : rw_marked Q e o f M D₀ P) (ne : ¬ SameRow Q n m)
    (ng : am_mul Q e o n g j) (mg : am_mul Q e o m g j) : SameRow Q g o := by
  have group := an_group w
  obtain ⟨d,nd⟩ := group.reversible.onto n m
  obtain ⟨_,dg,_⟩ := am_total w (az_diff_axis w (ad_axis w ng) (ad_axis w mg) nd) g
  have eq := group.cancel (ad_right w group nd ng dg mg) (group.reversible.toProbeSum.zero group.origin j).2 am_refl
  exact ((am_zero w dg).mp eq).resolve_left (fun dz => ne ((rc_add_zero w dz).mp nd))

/-- One successful extension can be repeated at the very same norm. -/
theorem gap_repeat (w : rw_marked Q e o f M D₀ P)
    (old : IntrinsicSum Q u g v)
    (one : NormStep Q e o z n u h x j)
    (two : NormStep Q e o z n v g y k)
    (now : IntrinsicSum Q x k y)
    (three : NormStep Q e o z n x j p q)
    (four : NormStep Q e o z n y k r s) : IntrinsicSum Q p s r := by
  obtain ⟨nk,test⟩ := gap_switch w old one two now three four
  exact test.mpr nk

/-- After a success a different norm works precisely at zero second flux gap. -/
theorem gap_change (w : rw_marked Q e o f M D₀ P) (ne : ¬ SameRow Q n m)
    (old : IntrinsicSum Q u g v)
    (one : NormStep Q e o z n u h x j)
    (two : NormStep Q e o z n v g y k)
    (now : IntrinsicSum Q x k y)
    (three : NormStep Q e o z m x j p q)
    (four : NormStep Q e o z m y k r s) :
    IntrinsicSum Q p s r ↔ SameRow Q k o := by
  obtain ⟨nk,test⟩ := gap_switch w old one two now three four
  constructor
  · exact fun ok => gap_cancel w ne nk (test.mp ok)
  · intro ko
    obtain ⟨_,_,_,_,mx,_⟩ := three
    obtain ⟨_,mk,_⟩ := am_total w (ad_axis w mx) k
    exact test.mpr (am_move w mk am_refl am_refl
      (am_trans ((am_zero w mk).mpr (.inr ko)) (am_rev ((am_zero w nk).mpr (.inr ko)))))

/-- At a nonzero parameter the four trace tests at the empty extension,
    n, m and then n followed by m detect equality of both columns. -/
theorem gap_detect (w : rw_marked Q e o f M D₀ P)
    (nz : ¬ SameRow Q z o) (ne : ¬ SameRow Q n m)
    (old : IntrinsicSum Q u g v)
    (one : NormStep Q e o z n u h x j)
    (two : NormStep Q e o z n v g y k)
    (now : IntrinsicSum Q x k y)
    (other : NormStep Q e o z m u h a b)
    (also : NormStep Q e o z m v g c d)
    (alt : IntrinsicSum Q a d c)
    (three : NormStep Q e o z m x j p q)
    (four : NormStep Q e o z m y k r s)
    (after : IntrinsicSum Q p s r) :
    SameRow Q u o ∧ SameRow Q h o ∧ SameRow Q v o ∧ SameRow Q g o := by
  have ng := (gap_next w old one two).mp now
  have mg := (gap_next w old other also).mp alt
  have ko := (gap_change w ne old one two now three four).mp after
  obtain ⟨_,_,zu,hj,_,_⟩ := one
  obtain ⟨_,_,zu',hj',_,_⟩ := other
  have jb := (an_group w).single ((ag_rows w am_refl (am_congr w zu zu' am_refl am_refl) am_refl).mp hj) hj'
  have go := gap_cancel w ne ng (am_move w mg am_refl am_refl (am_rev jb))
  obtain ⟨_,_,zv,gk,_,_⟩ := two
  have zvo := am_trans ((rc_add_zero w go).mp (an_swap w gk)) ko
  have vo := ((am_zero w zv).mp zvo).resolve_left nz
  have uo := am_trans ((rc_add_zero w go).mp old) vo
  have jo := (am_zero w ng).mpr (.inr go)
  have ho := am_trans ((rc_add_zero w ((am_zero w zu).mpr (.inr uo))).mp hj) jo
  exact ⟨uo,ho,vo,go⟩

/-- Equality of a whole column propagates under every common step. -/
theorem gap_stays_zero (w : rw_marked Q e o f M D₀ P)
    (uo : SameRow Q u o) (ho : SameRow Q h o) (one : NormStep Q e o z n u h x j) :
    SameRow Q x o ∧ SameRow Q j o := by
  obtain ⟨_,_,zu,hj,nu,bx⟩ := one
  have jo := am_trans (am_rev ((rc_add_zero w ((am_zero w zu).mpr (.inr uo))).mp hj)) ho
  exact ⟨am_trans (am_rev ((rc_add_zero w jo).mp bx)) ((am_zero w nu).mpr (.inr uo)),jo⟩

/-- Test the next two readings directly. The result uses only the old
    column differences, the fixed parameter and the proposed norm. -/
theorem gap_execute (w : rw_marked Q e o f M D₀ P)
    (old₁ : Diagonal Q U V G T) (old₂ : Diagonal Q A C D R)
    (eq : SameRow Q T R)
    (left₁ : NormStep Q e o z n U H I J) (left₂ : NormStep Q e o z n V G K L)
    (right₁ : NormStep Q e o z n A B a b) (right₂ : NormStep Q e o z n C D c d)
    (new₁ : Diagonal Q I K L t) (new₂ : Diagonal Q a c d s)
    (du : IntrinsicSum Q A u U) (dh : IntrinsicSum Q B h H)
    (dg : IntrinsicSum Q D g G) :
    SameRow Q t s ↔ ∃ r j, am_mul Q e o z u r ∧ IntrinsicSum Q h r j ∧ am_mul Q e o n g j := by
  obtain ⟨v,dv⟩ := (an_group w).reversible.onto C V
  have old := (gap_trace w old₁ old₂ du dv dg).mp eq
  have first := left₁
  obtain ⟨_,_,zU,_,nU,_⟩ := first
  obtain ⟨_,_,one⟩ := norm_step_total w (ad_axis w zU) (ad_axis w nU) u h
  obtain ⟨_,_,two⟩ := norm_step_total w (ad_axis w zU) (ad_axis w nU) v g
  have dx := (gap_transport w left₁ right₁ du dh one).1
  obtain ⟨dy,dk⟩ := gap_transport w left₂ right₂ dv dg two
  have test := (gap_trace w new₁ new₂ dx dy dk).trans (gap_next w old one two)
  obtain ⟨_,_,zu,hj,_,_⟩ := one
  constructor
  · exact fun yes => ⟨_,_,zu,hj,test.mp yes⟩
  · rintro ⟨_,_,zu',hj',ng⟩
    have jj := (an_group w).single ((ag_rows w am_refl (am_congr w zu' zu am_refl am_refl) am_refl).mp hj') hj
    exact test.mpr (am_move w ng am_refl am_refl jj)

#print axioms gap_cancel
#print axioms gap_repeat
#print axioms gap_change
#print axioms gap_detect
#print axioms gap_stays_zero
#print axioms gap_execute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
