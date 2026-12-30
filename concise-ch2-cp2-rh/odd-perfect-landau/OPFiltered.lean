import OPFirstFar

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

/-- Retain a step precisely when its greatest common divisor with r is
    the unit. Every skipped prime already divides r. -/
theorem op_filtered (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (hm : rc_count Q e o m) :
    ∃ v, rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ CountCoprime Q e o v r ∧
      ∀ p, CountPrime Q e o p → Within Q e o p m → (¬ CountDvd Q e o p r) →
        CountDvd Q e o p v := by
  refine rc_induct hm (fun a => ∃ v, rc_count Q e o v ∧ (¬ SameRow Q v o) ∧
    CountCoprime Q e o v r ∧ ∀ p, CountPrime Q e o p → Within Q e o p a →
      (¬ CountDvd Q e o p r) → CountDvd Q e o p v) ?_ ?_
  · intro a ao
    refine ⟨e,count_one w,am_one_live w,?_,?_⟩
    · rintro c hc ⟨k,hk,ck⟩ _
      exact (factor_one w hc hk ck).1
    rintro p hp ⟨d,hd,pd⟩ _
    exact (hp.2.1 (ro_proper w (roc_nonnegative w hp.1) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl ao).mp pd)).1).elim
  rintro a b ha ⟨v,hv,nv,cop,prev⟩ ab
  have hb := rc_succ ha ab
  obtain ⟨g,gcd⟩ := count_gcd w hb hr
  rcases hs_row_cases w g e with ge|ng
  · obtain ⟨z,hz,bv⟩ := cd_mul w hb hv
    refine ⟨z,hz,fun zo => ((am_zero w bv).mp zo).elim (roc_live w ha ab) nv,?_,?_⟩
    · intro c hc cz cr
      apply (hs_row_cases w c e).resolve_right
      intro ne
      have nc : ¬ SameRow Q c o := by
        obtain ⟨_,_,prod⟩ := cr
        exact fun co => nr ((am_zero w prod).mpr (.inl co))
      obtain ⟨q,hq,qc⟩ := count_prime_factor w hc nc ne
      have qr := cd_trans w qc cr
      rcases count_euclid w hq hb hv bv (cd_trans w qc cz) with qb|qv
      · obtain ⟨k,hk,qk⟩ := cd_move w (count_greatest w gcd hq.1 qb qr) am_refl ge
        exact hq.2.2.1 (factor_one w hq.1 hk qk).1
      exact hq.2.2.1 (cop q hq.1 qv qr)
    intro p hp pb miss
    rcases odd_upper w ab pb with pa|same
    · exact cd_trans w (prev p hp pa miss) ⟨b,hb,aq_comm w bv (cd_axis w hv)⟩
    exact ⟨v,hv,am_move w bv (am_rev same) am_refl am_refl⟩
  refine ⟨v,hv,nv,cop,?_⟩
  intro p hp pb miss
  rcases odd_upper w ab pb with pa|same
  · exact prev p hp pa miss
  obtain ⟨k,hk,gk⟩ := cd_move w gcd.2.1 am_refl (am_rev same)
  have ke := (hp.2.2.2 g k gcd.1 hk gk).resolve_left ng
  have pg := am_congr w gk (am_one_right w (cd_axis w gcd.1)) am_refl ke
  exact (miss (cd_move w gcd.2.2.1 (am_rev pg) am_refl)).elim

#print axioms op_filtered
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
