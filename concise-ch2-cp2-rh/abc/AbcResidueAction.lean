import AbcChainLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a h p t u x y : X}

/-- The positive counting rows through h, including the unit. -/
def AbcResidueBand (Q : X → X → Prop) (e o h x : X) : Prop :=
  rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ Within Q e o x h

theorem abc_residue_band_small (w : rw_marked Q e o f M D P)
    (he : IntrinsicSum Q h e p) (hx : AbcResidueBand Q e o h x) :
    Smaller Q e o x p := by
  obtain ⟨g,hg,xg⟩ := hx.2.2
  obtain ⟨j,ge⟩ := (an_group w).reversible.toProbeSum.total g e
  exact ⟨j,rc_succ hg ge,roc_live w hg ge,az_rotate w xg ge he⟩

/-- The remainder of ax is positive. A zero remainder would put
    a or x in the prime image, and the band excludes the latter. -/
theorem abc_residue_action (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (he : IntrinsicSum Q h e p)
    (ha : rc_count Q e o a) (pa : ¬ CountDvd Q e o p a)
    (hx : AbcResidueBand Q e o h x) :
    ∃ y t, AbcResidueBand Q e o h y ∧ am_mul Q e o a x t ∧ CongruentCount Q e o p t y := by
  have px := fixed_small_nonmultiple w hp.1 hp.2.1 hx.1 hx.2.1 (abc_residue_band_small w he hx)
  obtain ⟨t,ht,ax⟩ := cd_mul w ha hx.1
  obtain ⟨q,y,hq,hy,yp,u,pq,uy⟩ := residue_exists w ht hp.1 hp.2.1
  have ny : ¬ SameRow Q y o := by
    intro yo
    have pt : CountDvd Q e o p t :=
      ⟨q,hq,am_move w pq am_refl am_refl ((rc_add_zero w yo).mp uy)⟩
    exact (count_euclid w hp ha hx.1 ax pt).elim pa px
  obtain ⟨g,hg,ng,yg⟩ := yp
  obtain ⟨k,hk,kg⟩ := (rc_cases hg).resolve_left ng
  obtain ⟨j,yk⟩ := (an_group w).reversible.toProbeSum.total y k
  have jh := rc_injective w ((rc_add_step w kg yk).mp yg) he am_refl
  exact ⟨y,t,⟨hy,ny,k,hk,(ag_rows w am_refl am_refl jh).mp yk⟩,ax,
    residue_symm (residue_add_multiple w hy hp.1 hp.2.1 hq pq (an_swap w uy))⟩

/-- An inverse of a restores both original residues after multiplication. -/
theorem abc_residue_cancel (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : rc_count Q e o a) (pa : ¬ CountDvd Q e o p a)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (ax : am_mul Q e o a x t) (ay : am_mul Q e o a y u)
    (tu : CongruentCount Q e o p t u) : CongruentCount Q e o p x y := by
  have cop : CountCoprime Q e o a p := by
    rintro d hd da ⟨q,hq,dq⟩
    rcases hp.2.2.2 d q hd hq dq with de|qe
    · exact de
    have dp := am_congr w (am_one_right w (cd_axis w hd)) dq am_refl (am_rev qe)
    exact (pa (cd_move w da dp am_refl)).elim
  obtain ⟨b,hb,g,ab,ge⟩ := count_inverse w ha hp.1 hp.2.1 cop
  have ba := aq_comm w ab (cd_axis w hb)
  have ht := count_mul w ha hx ax
  have hu := count_mul w ha hy ay
  obtain ⟨k,_,bt⟩ := cd_mul w hb ht
  obtain ⟨l,_,bu⟩ := cd_mul w hb hu
  have kx := residue_mul_right w hp.1 hp.2.1 ge hx (am_compose w ba ax bt) am_one_left
  have ly := residue_mul_right w hp.1 hp.2.1 ge hy (am_compose w ba ay bu) am_one_left
  have kl := residue_mul_right w hp.1 hp.2.1 tu hb
    (aq_comm w bt (cd_axis w ht)) (aq_comm w bu (cd_axis w hu))
  exact residue_trans w hp.1 (residue_symm kx) (residue_trans w hp.1 kl ly)

#print axioms AbcResidueBand
#print axioms abc_residue_band_small
#print axioms abc_residue_action
#print axioms abc_residue_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
