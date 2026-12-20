import OPBalance

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- At even exponent a hit by five forces the prime into the unit class.
    The classes two and three return after four steps, and four after two.
    The unit class then measures the length of the chain. -/
theorem op_five_hit (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (ke : IntrinsicSum Q k e j) (dk : CountDvd Q e o d k) (qb : CountDvd Q e o q b) :
    CongruentCount Q e o q p e ∧ CountDvd Q e o q j := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have dd := op_four w two three four
  have dl : CountDvd Q e o d l := ⟨d,hd,dd⟩
  have de : ¬ CountDvd Q e o d e := by
    rintro ⟨i,hi,di⟩
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hi di).1)
  have odd : ¬ CountDvd Q e o d q := fun dq => de (cd_diff w hd one dl dq five)
  have oj : ¬ CountDvd Q e o d j := fun dj => de (cd_diff w hd one dk dj ke)
  have ha := (count_read_counts w power.2).1
  obtain ⟨z,_,pa⟩ := cd_mul w hp.1 ha
  have test := op_power_hit w hp hq pow power pa ke
  have plus := (an_group w).reversible.toProbeSum.total
  have pe : CongruentCount Q e o q p e := by
    obtain ⟨i,r,hi,hr,⟨v,hv,nv,rv⟩,m,qi,mr⟩ := residue_exists w hp.1 hq.1 hq.2.1
    have pr := residue_symm (residue_add_multiple w hr hq.1 hq.2.1 hi qi (an_swap w mr))
    have move : ∀ y, SameRow Q r y → CongruentCount Q e o q p y :=
      fun _ ry => residue_trans w hq.1 pr (residue_of_row w hq.1 hq.2.1 hr ry)
    have reject : ∀ y c s, SameRow Q r y → am_mul Q e o y y c →
        IntrinsicSum Q c e s → CountDvd Q e o q s → False := by
      intro y c s ry yy ce qs
      obtain ⟨x,_,pp⟩ := cd_mul w hp.1 hp.1
      obtain ⟨u,xe⟩ := plus x e
      have py := move y ry
      have us := residue_add_right w hq.1 hq.2.1 (residue_mul w hq.1 hq.2.1 py py pp yy) one xe ce
      have qu := residue_dvd_transport w hq.1 (residue_symm us) qs
      exact oj (cd_trans w dl ((op_turn_hit w two dd hp hq odd pp xe qu pow power ke).mp qb))
    obtain ⟨g,hg,gv⟩ := (rc_cases hv).resolve_left nv
    obtain ⟨u,rg⟩ := plus r g
    have ul := rc_injective w ((rc_add_step w gv rg).mp rv) five am_refl
    have rl : Within Q e o r l := ⟨g,hg,(ag_rows w am_refl am_refl ul).mp rg⟩
    rcases odd_upper w four rl with rt|eq
    · rcases odd_upper w three rt with rd|eq
      · rcases odd_upper w two rd with ⟨y,hy,ry⟩|eq
        · rcases count_partition w hr hy ry with ⟨ro,_⟩|⟨re,_⟩
          · have qp := residue_zero_dvd w hq.1 (move o ro)
            have ze := test.1.mpr (.inr qb)
            obtain ⟨n,hn,qn⟩ := residue_dvd_transport w hq.1 ze (cd_trans w qp ⟨a,ha,pa⟩)
            exact (hq.2.2.1 (factor_one w hq.1 hn qn).1).elim
          exact move e re
        exact (reject d l q eq dd five (cd_self w hq.1)).elim
      obtain ⟨c,_,tt⟩ := cd_mul w ht ht
      obtain ⟨s,ce⟩ := plus c e
      have dt := az_rotate w (az_rotate w three two four) three five
      exact (reject t c s eq tt ce (op_mirror w hq.1 hd ht dt dd five tt ce (cd_self w hq.1))).elim
    obtain ⟨s,ps⟩ := plus p e
    have sq := residue_add_right w hq.1 hq.2.1 (move l eq) one ps five
    have qs := residue_dvd_transport w hq.1 (residue_symm sq) (cd_self w hq.1)
    exact (oj ((op_minus_hit w two hp hq odd ps qs pow power ke).mp qb)).elim
  exact ⟨pe,(test.2 pe).mp qb⟩

#print axioms op_five_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
