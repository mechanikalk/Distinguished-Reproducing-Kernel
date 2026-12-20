import OPMirrorPairParity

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

/-- Each even divisor k of h² + 1 is two or at least ten. Any prime
    dividing its half is distinct from two and congruent to one
    modulo four, so the half is either one or at least five. -/
theorem op_mirror_pair_gap (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e m) (ten : IntrinsicSum Q m m n)
    (hh : rc_count Q e o h) (h2 : am_mul Q e o h h a) (ae : IntrinsicSum Q a e u)
    (dk : CountDvd Q e o d k) (ku : CountDvd Q e o k u) :
    SameRow Q k d ∨ Within Q e o n k := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have hm := rc_succ hl five
  obtain ⟨j,hj,dj⟩ := dk
  rcases hs_row_cases w j e with je|ne
  · exact .inl (am_congr w dj (am_one_right w (cd_axis w hd)) am_refl je)
  have ju := cd_trans w (show CountDvd Q e o j k from
    ⟨d,hd,aq_comm w dj (cd_axis w hj)⟩) ku
  have nj : ¬ SameRow Q j o := by
    obtain ⟨z,_,jz⟩ := ju
    exact fun jo => roc_live w (count_mul w hh hh h2) ae ((am_zero w jz).mpr (.inl jo))
  obtain ⟨p,hp,pj⟩ := count_prime_factor w hj nj ne
  have root : TurnRoot Q e o p := ⟨h,a,u,hh,h2,ae,cd_trans w pj ju⟩
  have pd : ¬ SameRow Q p d := by
    intro eq
    obtain ⟨z,hz,dz⟩ := cd_move w pj eq am_refl
    exact op_mirror_pair_once w two three four hh h2 ae
      (cd_trans w ⟨z,hz,am_compose w (op_four w two three four) dz dj⟩ ku)
  have pe := ((count_prime_root_iff w hp two three four).mp root).resolve_left pd
  have el : Smaller Q e o e l := ⟨t,ht,roc_live w hd three,an_swap w four⟩
  obtain ⟨i,x,hi,li,xe⟩ := (count_class_quotient w hl nl (count_one w) el).mp pe
  have nx : ¬ SameRow Q x o := fun xo =>
    hp.2.2.1 (am_rev ((rc_add_zero w xo).mp (an_swap w xe)))
  have lx := divisor_within w hl nx ⟨i,hi,li⟩
  have mp := (op_shift w (an_swap w five) (an_swap w xe)).mpr lx
  have mj := within_trans w mp (divisor_within w hp.1 nj pj)
  obtain ⟨g,_,dm⟩ := cd_mul w hd hm
  have gn := (an_group w).single (ad_right w (an_group w) two am_one_left am_one_left dm) ten
  exact .inr (op_within_mul w hd mj (am_move w dm am_refl am_refl gn) dj)

/-- Since 2q ≤ h² + 1, translating by 2h gives 2y ≤ (h + 1)². -/
theorem op_mirror_pair_bound (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hq : rc_count Q e o q) (hh : rc_count Q e o h) (qh : IntrinsicSum Q q h y)
    (h2 : am_mul Q e o h h a) (ae : IntrinsicSum Q a e u)
    (qk : am_mul Q e o q k u) (dk : CountDvd Q e o d k)
    (he : IntrinsicSum Q h e t) (tt : am_mul Q e o t t g) (ym : IntrinsicSum Q y y m) :
    Within Q e o m g := by
  have group := an_group w
  have hd := rc_succ (count_one w) two
  have nk : ¬ SameRow Q k o := fun ko =>
    roc_live w (count_mul w hh hh h2) ae ((am_zero w qk).mpr (.inr ko))
  obtain ⟨x,_,qd⟩ := cd_mul w hq hd
  have xu := op_within_mul w hq (divisor_within w hd nk dk) qd qk
  have qq := ag_distrib w two (am_one_right w (cd_axis w hq)) (am_one_right w (cd_axis w hq)) qd
  obtain ⟨z,hz⟩ := group.reversible.toProbeSum.total h h
  have xz := raq_medial w qh qh qq hz ym
  obtain ⟨i,_,ht⟩ := cd_mul w hh (rc_succ hh he)
  have ah := ag_distrib w he h2 (am_one_right w (cd_axis w hh)) ht
  have it := ad_right w group he ht am_one_left tt
  have uz := raq_medial w ah (an_swap w he) ae hz it
  exact (op_shift w (an_swap w xz) (an_swap w uz)).mpr xu

#print axioms op_mirror_pair_gap
#print axioms op_mirror_pair_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
