import OPWindowFar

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

/-- For N(2h)=pv the multiples (py+2)h that return modulo p²
    are precisely those indexed by the row v modulo p. -/
theorem op_lift_step (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (pp : am_mul Q e o p p q)
    (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e b) (hv : rc_count Q e o v) (pv : am_mul Q e o p v b)
    (hy : rc_count Q e o y) (py : am_mul Q e o p y t) (td : IntrinsicSum Q t d g)
    (gh : am_mul Q e o g h z) (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e s) :
    CountDvd Q e o q s ↔ CongruentCount Q e o p y v := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hx := count_add w hh hh dbl
  have ha := count_mul w hx hx xx
  have hb := rc_succ ha ae
  have ht := count_mul w hp hy py
  have hq := count_mul w hp hp pp
  obtain ⟨j,u,r,m,ta,bj,th,rr,um⟩ := op_lift_expand w two ht td hh dbl gh xx ae zz ce
  have hu := count_add w hb (count_mul w ht ha ta) bj
  have hr := count_mul w ht hh th
  have pr := cd_trans w (show CountDvd Q e o p t from ⟨y,hy,py⟩) ⟨h,hh,th⟩
  have qm := op_pair_dvd w hp hr pr pr pp rr
  obtain ⟨l,hl,ya⟩ := cd_mul w hy ha
  obtain ⟨i,vl⟩ := plus v l
  obtain ⟨i',_,pi⟩ := cd_mul w hp (count_add w hv hl vl)
  obtain ⟨j',_,pl⟩ := cd_mul w hp hl
  have pj := am_move w pl am_refl am_refl (am_rev (am_assoc w py ya ta pl))
  have iu := (an_group w).single (ag_distrib w vl pv pj pi) bj
  have pu := am_move w pi am_refl am_refl iu
  obtain ⟨n,_,yb⟩ := cd_mul w hy hb
  have ly := ag_distrib w ae ya (am_one_right w (cd_axis w hy)) yb
  have pn := cd_trans w (show CountDvd Q e o p b from ⟨v,hv,pv⟩)
    ⟨y,hy,aq_comm w yb (cd_axis w hb)⟩
  constructor
  · intro qs
    have hit := op_unscale w np hp pp pu (cd_diff w hq hu qm qs (an_swap w um))
    obtain ⟨j',vn⟩ := plus v n
    have yi := an_swap w (bezout_translate w ly vl vn)
    obtain ⟨k,hk,pk⟩ := hit
    obtain ⟨k',hk',pk'⟩ := pn
    exact residue_trans w hp (residue_add_multiple w hy hp np hk pk yi)
      (residue_symm (residue_add_multiple w hv hp np hk' pk' vn))
  intro yv
  have hit := residue_dvd_transport w hp (residue_add_right w hp np yv hl (an_swap w ly) vl) pn
  exact cd_add w (op_pair_dvd w hp (count_add w hv hl vl) (cd_self w hp) hit pp pu) qm um

#print axioms op_lift_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
