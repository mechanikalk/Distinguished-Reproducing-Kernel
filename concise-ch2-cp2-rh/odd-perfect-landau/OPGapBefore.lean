import OPGapSquare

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

/-- The reflected hit y = p − r lies strictly above m, so m+r < p.
    If u ≤ r, then p+u ≤ x ≤ m+2u forces p ≤ m+u ≤ m+r.
    Thus r lies at or below the predecessor of u. -/
theorem op_gap_before (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hm : rc_count Q e o m) {u' : X} (ve : IntrinsicSum Q u' e u) (hv : rc_count Q e o u')
    (mu : IntrinsicSum Q m u v) (au : IntrinsicSum Q v u z) (mm : IntrinsicSum Q m m j)
    (_hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xb : Within Q e o x z) (xj : Within Q e o x j)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (mp : Smaller Q e o m p) (px : Within Q e o p x) (pb : CountDvd Q e o p b)
    (clear : ∀ y c s, rc_count Q e o y → CountDvd Q e o d y → Within Q e o y m →
      am_mul Q e o y y c → IntrinsicSum Q c e s → CountCoprime Q e o b s) :
    ∃ r h k, rc_count Q e o r ∧ IntrinsicSum Q p r x ∧ (¬ CountDvd Q e o d r) ∧
      am_mul Q e o r r h ∧ IntrinsicSum Q h e k ∧ CountDvd Q e o p k ∧
      Within Q e o r u' ∧ ∃ i, IntrinsicSum Q m r i ∧ Smaller Q e o i p := by
  obtain ⟨r,hr,pr⟩ := px
  have one := count_one w
  have hd := rc_succ one two
  have miss : ¬ CountDvd Q e o d r := fun dr => odd (cd_diff w hd hp.1 dr dx (an_swap w pr))
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨h,_,rr⟩ := cd_mul w hr hr
  obtain ⟨k,he⟩ := plus h e
  have rx := residue_add_multiple w hr hp.1 hp.2.1 one (am_one_right w (cd_axis w hp.1)) (an_swap w pr)
  have kb := residue_add_right w hp.1 hp.2.1 (residue_mul w hp.1 hp.2.1 rx rx rr xx) one he ae
  have pk := residue_dvd_transport w hp.1 (residue_symm kb) pb
  obtain ⟨i,hi,_,mi⟩ := mp
  have le : Within Q e o m p := ⟨i,hi,mi⟩
  obtain ⟨t,mr⟩ := plus m r
  have tx := (op_shift w (an_swap w mr) (an_swap w pr)).mpr le
  have rm := (op_shift w mr mm).mp (within_trans w tx xj)
  obtain ⟨y,hy,ry⟩ := within_trans w rm le
  have dy := residue_gap_dvd w hd hy ry (residue_trans w hd (op_odd w two hr miss)
    (residue_symm (op_odd w two hp.1 odd)))
  obtain ⟨c,_,yy⟩ := cd_mul w hy hy
  obtain ⟨s,ce⟩ := plus c e
  have ps := op_mirror w hp.1 hr hy ry rr he yy ce pk
  have my := (op_bound w hy hm).resolve_left
    (fun ym => hp.2.2.1 (clear y c s hy dy ym yy ce p hp.1 pb ps))
  obtain ⟨g,hg,ng,mg⟩ := my
  have tp : Smaller Q e o t p := ⟨g,hg,ng,bezout_translate w mg (an_swap w mr) ry⟩
  refine ⟨r,h,k,hr,pr,miss,rr,he,pk,?_,t,mr,tp⟩
  apply (op_bound w hr hv).resolve_right
  rintro ⟨n,hn,nn,un⟩
  obtain ⟨l,hl,le'⟩ := (rc_cases hn).resolve_left nn
  have ur : Within Q e o u r := ⟨l,hl,bezout_translate w (an_swap w le') ve un⟩
  obtain ⟨a',pu⟩ := plus p u
  have az := within_trans w ((op_shift w pu pr).mpr ur) xb
  have pv := (op_shift w (an_swap w pu) (an_swap w au)).mp az
  exact read_no_back w tp (within_trans w pv ((op_shift w mu mr).mpr ur))

#print axioms op_gap_before
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
