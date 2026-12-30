import BKrBase
import BCdRule
import BHCBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f j l m p r s u y z N S T K L : X}

/-- The grid count is the gap p − y plus j. Thus the same scaled
    count s N bounds each of p, y and j at the first power. -/
theorem bkr_first (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hN : rc_count Q e o N) (nN : ¬ SameRow Q N o)
    (hl : rc_count Q e o l) (hr : rc_count Q e o r) (rs : IntrinsicSum Q r e s)
    (hj : rc_count Q e o j) (hy : Whole Q e o y)
    (Ny : IntrinsicSum Q N y m) (pj : IntrinsicSum Q p j m) (jp : Within Q e o j p)
    (save : ∀ x z, am_mul Q e o s y x → am_mul Q e o r p z → Box Q e o x z)
    (pay : BKrPay Q e o l N p y j u) (hu : rc_count Q e o u)
    (ul : IntrinsicSum Q u l z) (ss : IntrinsicSum Q s s S)
    (Ss : IntrinsicSum Q S s T) (Te : IntrinsicSum Q T e K)
    (lK : am_mul Q e o l K L) : Within Q e o z L := by
  have hs := rc_succ hr rs
  have hS := count_add w hs hs ss
  have hT := count_add w hS hs Ss
  obtain ⟨g,a,yg,hg,sg,pa⟩ := bcd_rule_gap w hr rs hp hy save
  have gj := az_difference w pj (an_swap w Ny) yg
  obtain ⟨b,_,Ns⟩ := cd_mul w hN hs
  obtain ⟨c,_,NS⟩ := cd_mul w hN hS
  obtain ⟨d,hd,NT⟩ := cd_mul w hN hT
  have pb := within_trans w pa (be_mono w hs ⟨j,hj,an_swap w gj⟩ sg (aq_comm w Ns (cd_axis w hs)))
  obtain ⟨x,t,v,py,xj,lt,Nu⟩ := pay
  have xb := bds_harmonic_add w pb (within_trans w ⟨g,hg,yg⟩ pb) py (ag_distrib w ss Ns Ns NS)
  have td := bds_harmonic_add w xb (within_trans w jp pb) xj (ag_distrib w Ss NS Ns NT)
  obtain ⟨q,hq,lT⟩ := cd_mul w hl hT
  obtain ⟨k,_,ld⟩ := cd_mul w hl hd
  obtain ⟨i,_,lN⟩ := cd_mul w hl hN
  have Nq := bhc_assoc w (aq_comm w lN (cd_axis w hN)) lT (am_compose w lN NT ld)
  have uq := be_order w hN nN hu hq Nu Nq (be_mono w hl td lt ld)
  exact bds_harmonic_add w uq (bo_inside w) ul
    (ag_distrib w Te lT (am_one_right w (cd_axis w hl)) lK)

#print axioms bkr_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
