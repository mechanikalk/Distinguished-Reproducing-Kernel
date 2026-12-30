import BTCube

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n q d : X}

/-- At h = 6d every prime dividing h² + h + 1 misses h. Multiplying
    the sum by h returns the unit after cubing, while a unit first
    reading would force the prime to divide three. -/
theorem bt_supply (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ p h, CountPrime Q e o p ∧ ¬ SameRow Q p n ∧ ¬ SameRow Q p q ∧
      ¬ CountDvd Q e o p d ∧ (∃ l, am_mul Q e o n q l ∧ am_mul Q e o l d h) ∧
      BTSpin Q e o p h := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have one := count_one w
  have hn := rc_succ one two
  have hq := count_prime_three w two (an_swap w en)
  obtain ⟨l,hl,nq⟩ := cd_mul w hn hq.1
  obtain ⟨h,hh,ld⟩ := cd_mul w hl hd
  have nh := aq_live w ld (aq_live w nq (ri_two_live w two) hq.2.1) nd
  obtain ⟨a,ha,sq⟩ := cd_mul w hh hh
  obtain ⟨b,ah⟩ := plus a h
  have hb := count_add w ha hh ah
  obtain ⟨c,be⟩ := plus b e
  have hc := rc_succ hb be
  have ne : ¬ SameRow Q c e := by
    intro ce
    have bo := rc_injective w be (grp.reversible.toProbeSum.zero (ra_origin w) e).1 ce
    exact nh (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hh)
      ((ag_rows w am_refl am_refl bo).mp ah)).2
  obtain ⟨p,hp,pc⟩ := count_prime_factor w hc (roc_live w hb be) ne
  have miss : ¬ CountDvd Q e o p h := by
    intro ph
    have pa := cd_trans w ph (show CountDvd Q e o h a from ⟨h,hh,sq⟩)
    obtain ⟨r,hr,pr⟩ := cd_diff w hp.1 one (cd_add w pa ph ah) pc be
    exact hp.2.2.1 (factor_one w hp.1 hr pr).1
  have pl : ¬ CountDvd Q e o p l := fun div => miss (cd_trans w div ⟨d,hd,ld⟩)
  have pn : ¬ SameRow Q p n := fun eq =>
    pl ⟨q,hq.1,am_move w nq (am_rev eq) am_refl am_refl⟩
  have no : ¬ CountDvd Q e o p q := fun div =>
    pl (cd_trans w div ⟨n,hn,aq_comm w nq (cd_axis w hq.1)⟩)
  have pq : ¬ SameRow Q p q := fun eq => no (cd_move w (cd_self w hp.1) am_refl eq)
  have pd : ¬ CountDvd Q e o p d := fun div =>
    miss (cd_trans w div ⟨l,hl,aq_comm w ld (cd_axis w hd)⟩)
  refine ⟨p,h,hp,pn,pq,pd,⟨l,nq,ld⟩,hh,?_,?_⟩
  · intro he
    have ae := residue_mul w hp.1 hp.2.1 he he sq am_one_left
    have bn := residue_add w hp.1 hp.2.1 ae he ah two
    have cq := residue_add_right w hp.1 hp.2.1 bn one be (an_swap w en)
    exact no (residue_dvd_transport w hp.1 cq pc)
  obtain ⟨k,hk,ha'⟩ := cd_mul w hh ha
  obtain ⟨_,_,hb'⟩ := cd_mul w hh hb
  obtain ⟨g,_,hg⟩ := cd_mul w hh hc
  have kb := az_rotate w (ag_distrib w ah ha' sq hb') ah
    (ag_distrib w be hb' (am_one_right w (cd_axis w hh)) hg)
  obtain ⟨_,ge⟩ := plus g e
  obtain ⟨s,hs,ps⟩ := cd_trans w pc ⟨h,hh,aq_comm w hg (cd_axis w hc)⟩
  obtain ⟨r,hr,pr⟩ := pc
  have ki := residue_add_multiple w hk hp.1 hp.2.1 hr pr (az_rotate w kb be ge)
  have ei := residue_add_multiple w one hp.1 hp.2.1 hs ps (an_swap w ge)
  exact ⟨k,⟨a,sq,ha'⟩,residue_trans w hp.1 ki (residue_symm ei)⟩

#print axioms bt_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
