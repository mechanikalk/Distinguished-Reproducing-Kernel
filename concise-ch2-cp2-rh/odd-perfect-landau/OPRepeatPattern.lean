import OPMatch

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

/-- Prescribe a positive divisor of the earlier norm and
    match just its prime divisors through a given cutoff. -/
theorem op_repeat_divisor (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e r)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (gr : CountDvd Q e o g r)
    (hm : rc_count Q e o m) :
    ∃ x a b, rc_count Q e o x ∧ CountDvd Q e o d x ∧
      Smaller Q e o m x ∧ Smaller Q e o y x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
      (¬ CountPrime Q e o b) ∧ CountDvd Q e o g b ∧
      (∀ p, CountPrime Q e o p → Within Q e o p m → (CountDvd Q e o p b ↔ CountDvd Q e o p g)) ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p b →
        ∃ t u v, rc_count Q e o t ∧ CountDvd Q e o d t ∧ Smaller Q e o t x ∧
          am_mul Q e o t t u ∧ IntrinsicSum Q u e v ∧ CountDvd Q e o p v := by
  obtain ⟨k,hk,dk⟩ := dy
  obtain ⟨j,my⟩ := (an_group w).reversible.toProbeSum.total m y
  obtain ⟨u,hu,nu,ju,uk,miss⟩ := op_match w hg ng (count_add w hm hy my) hk
  obtain ⟨x,a,b,hx,dx,ux,div,xx,ae,⟨v,h,s,hv,du,vv,he,sb⟩,all⟩ := op_folded w two hu nu
  have hd := rc_succ (count_one w) two
  have vy := residue_mul_right w hg ng uk hd (aq_comm w du (cd_axis w hu))
    (aq_comm w dk (cd_axis w hk))
  have sr := residue_add_right w hg ng (residue_mul w hg ng vy vy vv yy) (count_one w) he ce
  have rb := cd_trans w (residue_dvd_transport w hg (residue_symm sr) gr) sb
  have mx := (op_bound w hx hm).resolve_left (fun xm =>
    read_no_back w ju (within_trans w ux (within_trans w xm ⟨y,hy,my⟩)))
  have yx := (op_bound w hx hy).resolve_left (fun xy =>
    read_no_back w ju (within_trans w ux (within_trans w xy ⟨m,hm,an_swap w my⟩)))
  have nx : ¬ SameRow Q x o := by
    obtain ⟨z,hz,uz⟩ := ux
    intro xo
    exact nu (ro_proper w (roc_nonnegative w hu) (roc_nonnegative w hz)
      ((ag_rows w am_refl am_refl xo).mp uz)).1
  have no : ¬ CountPrime Q e o b := by
    intro prime
    exact (op_sieve w hx nx xx ae).mp prime b prime (all b prime (cd_self w prime.1))
      (cd_self w prime.1)
  refine ⟨x,a,b,hx,dx,mx,yx,xx,ae,no,rb,?_,fun p hp pb =>
    (op_earlier w two hx dx xx ae hp pb).mp (all p hp pb)⟩
  intro p hp pm
  refine ⟨?_,fun pr => cd_trans w pr rb⟩
  intro pb
  apply (cd_decide w hp.1 hg).resolve_right
  intro absent
  have pu := miss p hp (within_trans w pm ⟨y,hy,my⟩) absent
  have pa := cd_trans w (cd_trans w pu div) (show CountDvd Q e o x a from ⟨x,hx,xx⟩)
  obtain ⟨z,hz,pz⟩ := cd_diff w hp.1 (count_one w) pa pb ae
  exact hp.2.2.1 (factor_one w hp.1 hz pz).1

/-- Reproduce the entire input norm as a divisor of a later norm.
    Up to an independently prescribed cutoff, the prime divisors
    agree in both directions. Nevertheless every prime divisor of
    the later norm has already occurred at an earlier even input. -/
theorem op_repeat_pattern (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e r) (hm : rc_count Q e o m) :
    ∃ x a b, rc_count Q e o x ∧ CountDvd Q e o d x ∧
      Smaller Q e o m x ∧ Smaller Q e o y x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
      (¬ CountPrime Q e o b) ∧ CountDvd Q e o r b ∧
      (∀ p, CountPrime Q e o p → Within Q e o p m → (CountDvd Q e o p b ↔ CountDvd Q e o p r)) ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p b →
        ∃ t u v, rc_count Q e o t ∧ CountDvd Q e o d t ∧ Smaller Q e o t x ∧
          am_mul Q e o t t u ∧ IntrinsicSum Q u e v ∧ CountDvd Q e o p v := by
  have hc := count_mul w hy hy yy
  have hr := rc_succ hc ce
  exact op_repeat_divisor w two hy dy yy ce hr (roc_live w hc ce) (cd_self w hr) hm

#print axioms op_repeat_divisor
#print axioms op_repeat_pattern
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
