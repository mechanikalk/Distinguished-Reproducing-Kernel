import OPLocalReturn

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

/-- For x = m + 2u with u ≤ m, any prime divisor p of the norm
    must satisfy x < 2p. Otherwise x−2p is an earlier even hit.
    Reflection then puts 2p−x strictly above m,
    forcing x−p < u and m+u < p. -/
theorem op_third_gap (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hm : rc_count Q e o m) (_nm : ¬ SameRow Q m o)
    (hu : rc_count Q e o u) (um : Within Q e o u m)
    (mu : IntrinsicSum Q m u v) (vu : IntrinsicSum Q v u x)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hp : CountPrime Q e o p) (px : Within Q e o p x) (pb : CountDvd Q e o p b)
    (clear : ∀ y c s, rc_count Q e o y → CountDvd Q e o d y → Within Q e o y m →
      am_mul Q e o y y c → IntrinsicSum Q c e s → CountCoprime Q e o b s) :
    ∃ r, rc_count Q e o r ∧ IntrinsicSum Q p r x ∧ Smaller Q e o r u ∧ Smaller Q e o v p := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have odd : ¬ CountDvd Q e o d p := by
    intro dp
    obtain ⟨i,hi,di⟩ := cd_diff w hd one (cd_trans w dx ⟨x,hx,xx⟩) (cd_trans w dp pb) ae
    exact am_one_live w (rc_injective w two
      (law.reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hi di).1)
  have mp : Smaller Q e o m p := by
    apply (op_bound w hp.1 hm).resolve_left
    intro pm
    obtain ⟨y,c,s,hy,_,dy,⟨q,hq,_,yq⟩,yy,ce,ps⟩ :=
      op_even_root w two hp odd ⟨x,a,b,hx,xx,ae,pb⟩
    have ym := within_trans w (show Within Q e o y p from ⟨q,hq,yq⟩) pm
    exact hp.2.2.1 (clear y c s hy dy ym yy ce p hp.1 pb ps)
  obtain ⟨r,hr,pr⟩ := px
  obtain ⟨h,_,rr⟩ := cd_mul w hr hr
  obtain ⟨k,he⟩ := plus h e
  have pe := am_one_right w (cd_axis w hp.1)
  have rx := residue_add_multiple w hr hp.1 hp.2.1 one pe (an_swap w pr)
  have kb := residue_add_right w hp.1 hp.2.1 (residue_mul w hp.1 hp.2.1 rx rx rr xx) one he ae
  have pk := residue_dvd_transport w hp.1 (residue_symm kb) pb
  have miss : ¬ CountDvd Q e o d r := fun dr => odd (cd_diff w hd hp.1 dr dx (an_swap w pr))
  have parity := residue_trans w hd (op_odd w two hr miss) (residue_symm (op_odd w two hp.1 odd))
  have rp : Smaller Q e o r p := by
    apply (op_bound w hp.1 hr).resolve_left
    rintro ⟨y,hy,py⟩
    have dy := residue_gap_dvd w hd hy py (residue_symm parity)
    obtain ⟨c,_,yy⟩ := cd_mul w hy hy
    obtain ⟨s,ce⟩ := plus c e
    have yr := residue_add_multiple w hy hp.1 hp.2.1 one pe (an_swap w py)
    have sk := residue_add_right w hp.1 hp.2.1 (residue_mul w hp.1 hp.2.1 yr yr yy rr) one ce he
    have ps := residue_dvd_transport w hp.1 (residue_symm sk) pk
    obtain ⟨q,hq,_,mq⟩ := mp
    have up := within_trans w um (show Within Q e o m p from ⟨q,hq,mq⟩)
    obtain ⟨i,ru⟩ := plus r u
    have ix := (op_shift w ru (an_swap w pr)).mpr up
    have rv := (op_shift w (an_swap w ru) (an_swap w vu)).mp ix
    obtain ⟨j,yu⟩ := plus y u
    have jr := (op_shift w yu (an_swap w py)).mpr up
    have ym := (op_shift w (an_swap w yu) (an_swap w mu)).mp (within_trans w jr rv)
    exact hp.2.2.1 (clear y c s hy dy ym yy ce p hp.1 pb ps)
  obtain ⟨y,hy,_,ry⟩ := rp
  have dy := residue_gap_dvd w hd hy ry parity
  obtain ⟨c,_,yy⟩ := cd_mul w hy hy
  obtain ⟨s,ce⟩ := plus c e
  have ps := op_mirror w hp.1 hr hy ry rr he yy ce pk
  obtain ⟨g,hg,ng,mg⟩ := (op_bound w hy hm).resolve_left
    (fun ym => hp.2.2.1 (clear y c s hy dy ym yy ce p hp.1 pb ps))
  obtain ⟨t,mr⟩ := plus m r
  have tp : Smaller Q e o t p := ⟨g,hg,ng,bezout_translate w mg (an_swap w mr) ry⟩
  have ru : Smaller Q e o r u := by
    apply (op_bound w hu hr).resolve_left
    intro ur
    obtain ⟨i,pu⟩ := plus p u
    have ix := (op_shift w pu pr).mpr ur
    have pv := (op_shift w (an_swap w pu) (an_swap w vu)).mp ix
    exact read_no_back w tp (within_trans w pv ((op_shift w mu mr).mpr ur))
  obtain ⟨l,hl,nl,rl⟩ := id ru
  obtain ⟨n,vl⟩ := plus v l
  have np := law.cancel (az_rotate w rl (an_swap w vl) (an_swap w vu)) (an_swap w pr) am_refl
  exact ⟨r,hr,pr,ru,l,hl,nl,(ag_rows w am_refl am_refl np).mp vl⟩

#print axioms op_third_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
