import OPSiftWindow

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

/-- A second observer can choose fewer than H prime rows after seeing
    the selected entries. Either T prime norms occur above b, or a
    prime outside both lists divides all T returns of one cofactor. -/
theorem op_sift_after (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    ∀ b T A C j L z V v m i y (E R B : X → Prop), rc_count Q e o b →
    (∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q ∧
        ∀ c, CountPrime Q e o c → CountDvd Q e o c q → Smaller Q e o m c ∧ ¬ E c) →
    OPNestAvoid Q e o d b R i → OPRowProduct Q e o B i y → (∀ c, B c → CountPrime Q e o c) →
    ∃ p q S Y, R p ∧ OPChorusHit Q e o d j L z p q ∧ OPRowProduct Q e o S T Y ∧
      (∀ c, CountPrime Q e o c → CountDvd Q e o c q →
        Smaller Q e o m c ∧ Within Q e o c L ∧ (¬ E c) ∧ ¬ B c) ∧
      (SameRow Q q e ∨ ∃ c, CountPrime Q e o c ∧ Smaller Q e o m c ∧ Within Q e o c L ∧
        CountDvd Q e o c q ∧ (¬ E c) ∧ ¬ B c) ∧
      ∀ a, S a → CountPrime Q e o a ∧ Smaller Q e o v a ∧
        ∃ x u n, rc_count Q e o x ∧ Smaller Q e o b x ∧ CountDvd Q e o d x ∧
          Smaller Q e o x a ∧ am_mul Q e o x x u ∧ IntrinsicSum Q u e n ∧ am_mul Q e o a q n ∧
          (CountPrime Q e o n ↔ SameRow Q q e) := by
  intro b T A C j L z V v m i y E R B hb pick avoid rows primes
  obtain ⟨p,q,rp,rd,miss⟩ := avoid B i y rows
    (fun c bc => ⟨(primes c bc).1,(primes c bc).2.2.1⟩)
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  obtain ⟨r,entry,clear⟩ := pick p rp
  have rq := op_nest_same w two am_refl entry.1 rd
  have hit := (op_chorus_hit w entry).1
  obtain ⟨_,_,_,band,S,Y,_,prod,each,_⟩ := entry
  refine ⟨p,r,S,Y,rp,hit,prod,?_,?_,?_⟩
  · intro c pc cr
    have cl := within_trans w (divisor_within w pc.1 band.2.1 cr) band.2.2
    have pair := clear c pc cr
    exact ⟨pair.1,cl,pair.2,fun bc => miss c bc (cd_move w cr am_refl rq)⟩
  · rcases hs_row_cases w r e with re|ne
    · exact .inl re
    obtain ⟨c,pc,cr⟩ := count_prime_factor w band.1 band.2.1 ne
    have cl := within_trans w (divisor_within w pc.1 band.2.1 cr) band.2.2
    have pair := clear c pc cr
    exact .inr ⟨c,pc,pair.1,cl,cr,pair.2,fun bc => miss c bc (cd_move w cr am_refl rq)⟩
  intro a sa
  obtain ⟨⟨ha,hr,x,u,n,hx,bx,dx,xa,xx,ue,ar⟩,va⟩ := each a sa
  have nx : ¬ SameRow Q x o := fun xo => read_no_back w bx
    ⟨b,hb,(ag_rows w (am_rev xo) am_refl am_refl).mp
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).1⟩
  exact ⟨ha,va,x,u,n,hx,bx,dx,xa,xx,ue,ar,
    (op_large w hx nx xx ue ha xa hr ar).2.2.2⟩

#print axioms op_sift_after
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
