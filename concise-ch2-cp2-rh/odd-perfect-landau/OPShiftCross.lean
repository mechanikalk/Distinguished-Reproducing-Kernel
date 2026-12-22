import OPShiftCharge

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


/-- Keep the offset and both multiplicity bounds on the same
    product. The selected prime occurs at a positive index. -/
theorem op_shift_cross {F B Y V A : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (aa : am_mul Q e o a a s) (ae : IntrinsicSum Q s e b)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g F)
    (bb : am_mul Q e o b b l) (safe : CountDvd Q e o l g ∨ CountCoprime Q e o b F)
    (hk : rc_count Q e o k) (dk : am_mul Q e o d k i)
    (fact : OPFact Q e o i B) (hA : OPSilent Q e o A) (ab : CountDvd Q e o A B)
    (hn : rc_count Q e o n) (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (ct : rpow_at Q e o c t Y) (yy : am_mul Q e o Y Y V) (va : Smaller Q e o V A)
    (all : ∀ x, rc_count Q e o x → (¬ SameRow Q x o) → Within Q e o x n → CountDvd Q e o x c)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (dr : CountDvd Q e o d r)
    (limit : ∀ j h x, rc_count Q e o j → Within Q e o j k → am_mul Q e o F j h →
      IntrinsicSum Q a h x → ∃ v, am_mul Q e o r x v ∧ Within Q e o v n) :
    ∃ j h x u z p, OPResidueBand Q e o k j ∧ am_mul Q e o F j h ∧ IntrinsicSum Q a h x ∧
      am_mul Q e o x x u ∧ IntrinsicSum Q u e z ∧ CountPrime Q e o p ∧
      CountDvd Q e o p z ∧ Smaller Q e o n p := by
  have hF := count_mul w (rc_succ (count_one w) two) hg dg
  have hY := op_period_power_count w hc ct
  have nY := op_pow_live w nc ct
  have hV := count_mul w hY hY yy
  obtain ⟨u,prod⟩ := op_batch_exists w hF ha hk
  obtain ⟨_,hu,nu⟩ := op_batch_live w hF ha prod
  obtain ⟨z,_,pg,_⟩ := rpow_total w (cd_axis w hg) hk
  have hz := op_period_power_count w hg pg
  obtain ⟨v,hv,bv⟩ := cd_mul w (op_row_counts w fact).2 hV
  obtain ⟨y,hy,vz⟩ := cd_mul w hv hz
  have miss := op_shift_miss w two hg ng dg ha hk dk prod fact hA ab hV (aq_live w yy nY nY)
    va bv pg vz
  obtain ⟨p,hp,pu,bad⟩ := op_part_miss w hu nu hy miss
  obtain ⟨j,h,x,m,q,band,fj,ah,xx,me,pq⟩ := op_batch_hit w hF ha prod hp pu
  refine ⟨j,h,x,m,q,p,band,fj,ah,xx,me,hp,pq,(op_bound w hp.1 hn).resolve_left ?_⟩
  intro pn
  have pf : ¬ CountDvd Q e o p F := by
    intro hit
    rcases safe with lg|cop
    · exact bad (op_part_trans (op_shift_fixed w two ha aa ae hg ng dg bb lg hp hit prod pg)
        (op_part_dvd w ⟨v,hv,aq_comm w vz (cd_axis w hz)⟩))
    obtain ⟨i',hi',pi'⟩ := cd_trans w hit (show CountDvd Q e o F h from ⟨j,band.1,fj⟩)
    have ax := residue_add_multiple w ha hp.1 hp.2.1 hi' pi' ah
    have bq := residue_add_right w hp.1 hp.2.1 (residue_mul w hp.1 hp.2.1 ax ax aa xx)
      (count_one w) ae me
    exact hp.2.2.1 (cop p hp.1 (residue_dvd_transport w hp.1 (residue_symm bq) pq) hit)
  apply bad
  refine op_part_trans (op_shift_charge w hF ha na hp pf hY yy prod ((ri_double w two).mp dk)
    fact bv ?_) (op_part_dvd w ⟨z,hz,vz⟩)
  intro j h x g m hj jk fj ah xx ge l U pow um
  have hh := count_mul w hF hj fj
  have hx := count_add w ha hh ah
  have nx : ¬ SameRow Q x o := fun xo => na (ro_proper w (roc_nonnegative w ha)
    (roc_nonnegative w hh) ((ag_rows w am_refl am_refl xo).mp ah)).1
  obtain ⟨v,rx,vn⟩ := limit j h x hj jk fj ah
  have hv := count_mul w hr hx rx
  obtain ⟨P',_,nn⟩ := cd_mul w hn hn
  obtain ⟨q,_,vv⟩ := cd_mul w hv hv
  have mq := (op_wide_size w two hr nr dr hx nx xx ge rx vv).2.2
  have small := divisor_within w (op_period_power_count w hp.1 pow)
    (roc_live w (count_mul w hx hx xx) ge) um
  exact op_cover_cube w two three hn nn hc ct all hp.1 hp.2.1 pn pow
    (within_trans w small (within_trans w mq (op_mul_limits w hn hv vn vn vv nn)))

#print axioms op_shift_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
