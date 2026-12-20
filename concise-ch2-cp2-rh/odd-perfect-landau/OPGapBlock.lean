import OPNoTurn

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

/-- Refine any class modulo m by requiring x to agree with
    (2m−1)g modulo b = 4m−1. Then 2x+g is divisible by b.
    A turn at 2x+g would therefore give a turn at b. -/
theorem op_gap_block (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (ha : rc_count Q e o a) (hg : rc_count Q e o g) :
    ∃ k r, rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ rc_count Q e o r ∧
      ∀ x u z, rc_count Q e o x → CongruentCount Q e o k x r →
        IntrinsicSum Q x x u → IntrinsicSum Q u g z →
        CongruentCount Q e o m x a ∧ ¬ TurnRoot Q e o z := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have hl := rc_succ (rc_succ hd three) four
  obtain ⟨s,hs,dm⟩ := cd_mul w hd hm
  have ns : ¬ SameRow Q s o := fun so => ((am_zero w dm).mp so).elim (roc_live w one two) nm
  obtain ⟨h,hh,he⟩ := (rc_cases hs).resolve_left ns
  obtain ⟨i,twice⟩ := plus h h
  obtain ⟨b,ie⟩ := plus i e
  have hi := count_add w hh hh twice
  have hb := rc_succ hi ie
  have nb := roc_live w hi ie
  obtain ⟨n,hn,lm⟩ := cd_mul w hl hm
  have ss := (ri_double w two).mp (op_reassociate w (op_four w two three four) dm lm)
  have bn := bezout_translate w he (an_swap w (az_rotate w twice he ie)) ss
  have no := op_no_turn w two three four hb hn bn ⟨m,hm,lm⟩
  have cop : CountCoprime Q e o m b := by
    intro c hc cm cb
    have cn := cd_trans w cm ⟨l,hl,aq_comm w lm (cd_axis w hm)⟩
    obtain ⟨j,hj,cj⟩ := cd_diff w hc one cb cn bn
    exact (factor_one w hc hj cj).1
  obtain ⟨y,hy,prod⟩ := cd_mul w hh hg
  obtain ⟨v,_,ig⟩ := cd_mul w hi hg
  obtain ⟨q,_,bg⟩ := cd_mul w hb hg
  have yy := ad_right w law twice prod prod ig
  have vg := ad_right w law ie ig am_one_left bg
  obtain ⟨k,hk,mb⟩ := cd_mul w hm hb
  have nk : ¬ SameRow Q k o := fun ko => ((am_zero w mb).mp ko).elim nm nb
  obtain ⟨r,hr,_,_,_,test⟩ := count_crt w hm hb nm nb mb cop ha hy
  refine ⟨k,r,hk,nk,hr,?_⟩
  intro x u z _ xr xx ug
  obtain ⟨xa,xy⟩ := (test x).1.mpr xr
  have zq := residue_add_right w hb nb (residue_add w hb nb xy xy xx yy) hg ug vg
  have bz := residue_dvd_transport w hb (residue_symm zq) ⟨g,hg,bg⟩
  refine ⟨xa,?_⟩
  rintro ⟨j,c,p,hj,jj,ce,zp⟩
  exact no ⟨j,c,p,hj,jj,ce,cd_trans w bz zp⟩

#print axioms op_gap_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
