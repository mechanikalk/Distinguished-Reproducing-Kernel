import BObReturn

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

/-- Strip represented prime factors. A positive input either has a
    representation itself or has a prime factor with no root of minus one. -/
theorem bcl_factor (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (four : IntrinsicSum Q v e d) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) :
    SignedSquares Q e o x ∨
      ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p x ∧ ¬ TurnRoot Q e o p := by
  refine row_count_descent w (fun y => (¬ SameRow Q y o) →
    SignedSquares Q e o y ∨
      ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p y ∧ ¬ TurnRoot Q e o p) ?_ hx nx
  intro y hy ih ny
  rcases hs_row_cases w y e with ye|ne
  · exact .inl (signed_squares_square w (count_one w)
      (am_move w am_one_left am_refl am_refl (am_rev ye)))
  obtain ⟨p,hp,a,ha,pa⟩ := count_prime_factor w hy ny ne
  rcases count_prime_classes w hp two three four with cl|pm
  · have sp := (count_prime_squares_iff w hp two three four).mpr cl
    have na : ¬ SameRow Q a o := fun ao => ny ((am_zero w pa).mpr (.inr ao))
    have ap := aq_comm w pa (cd_axis w ha)
    rcases ih a ha (cd_drop w ha hp.1 ny ap hp.2.2.1) na with sa|⟨q,hq,qa,no⟩
    · exact .inl (signed_squares_mul w sp sa pa)
    exact .inr ⟨q,hq,cd_trans w qa ⟨p,hp.1,ap⟩,no⟩
  obtain ⟨i,hi⟩ := turn_exists w
  exact .inr ⟨p,hp,⟨a,ha,pa⟩,fun root =>
    signed_squares_not_three w two three four (root_signed_squares w hi hp root) pm⟩

/-- The predecessor of four times a positive count has a prime factor
    avoiding that count and admitting no root of minus one. -/
theorem bcl_inert (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (four : IntrinsicSum Q v e d) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p m ∧ ¬ TurnRoot Q e o p := by
  have hv := rc_succ (rc_succ (count_one w) two) three
  have nv := roc_live w (rc_succ (count_one w) two) three
  have hd := rc_succ hv four
  obtain ⟨a,ha,ae⟩ := (rc_cases hm).resolve_left nm
  obtain ⟨b,hb,da⟩ := cd_mul w hd ha
  obtain ⟨y,_,dm⟩ := cd_mul w hd hm
  obtain ⟨x,bv⟩ := (an_group w).reversible.toProbeSum.total b v
  have nx : ¬ SameRow Q x o := fun xo => read_no_back w
    ⟨v,hv,nv,bv⟩ ⟨b,hb,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  have xy := defect_assoc w bv four (ag_distrib w ae da (am_one_right w (cd_axis w hd)) dm)
  have xv := residue_symm
    (residue_add_multiple w hv hd (roc_live w hv four) ha da (an_swap w bv))
  obtain ⟨p,hp,px,no⟩ := (bcl_factor w two three four (count_add w hb hv bv) nx).resolve_left
    (fun sq => signed_squares_not_three w two three four sq xv)
  refine ⟨p,hp,?_,no⟩
  intro pm
  have py := cd_trans w pm ⟨d,hd,aq_comm w dm (cd_axis w hm)⟩
  exact bp_odd_one w hp (bhc_signed (cd_diff w hp.1 (count_one w) px py xy))

#print axioms bcl_factor
#print axioms bcl_inert
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
