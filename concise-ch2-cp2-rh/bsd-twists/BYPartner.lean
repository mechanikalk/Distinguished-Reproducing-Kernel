import BYChord

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i j k n p q r v x T : X}
variable {K L : X → X → X → Prop}

/-- At every live rational distance, the quotient of trace by distance
    recurs at a distinct rational abscissa. Neither reading needs an
    ordinate or a square root of the quotient. -/
theorem by_partner (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (rx : ZRational Q e o x) (xr : IntrinsicSum Q x n r) (nr : ¬ SameRow Q r o)
    (rv : am_mul Q e o r v T) (read : BPTrace Q e o K L i p x T) :
    ∃ y t B, ZRational Q e o y ∧ IntrinsicSum Q y n t ∧ ¬ SameRow Q t o ∧
      ¬ SameRow Q x y ∧ am_mul Q e o r t k ∧ BPTrace Q e o K L i p y B ∧
      am_mul Q e o t v B := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have one := zr_whole w (.inl (count_one w))
  have rn := zr_add w one one two
  have rr := zr_add w rx rn xr
  have three := an_swap w en
  obtain ⟨b,eb,trace⟩ := read
  have rb := zr_sub w rx one eb
  obtain ⟨z,bb,_⟩ := am_total w (zr_axis w rb) b
  have qT := (hj_trace w kc lc hi hp pn bb en).mp trace
  have rq := zr_add w one rn en
  have av := zr_axis w (bp_div w rr (zr_add w rq (zr_mul w rb rb bb) qT) nr rv)
  obtain ⟨a,qa⟩ := grp.reversible.onto q o
  have left := bp_anchor_column w two en nn qj qa av
  have qb := defect_assoc w three eb (an_swap w xr)
  have right : BPColumn Q e o q v o b r o :=
    ⟨z,T,T,T,qb,bb,qT,aq_comm w rv av,(zero T).2,(zero T).2⟩
  obtain ⟨h,ab⟩ := grp.reversible.toProbeSum.total a b
  obtain ⟨t,ht⟩ := grp.reversible.onto h v
  have ne : ¬ SameRow Q a b := fun eq =>
    nr (grp.single qb ((ag_rows w am_refl eq am_refl).mp qa))
  have ar := zr_axis w rr
  have rt := ((bp_root w left right ab ht ar am_zero_left).mp (am_zero_right w ar)).resolve_left ne
  have rat := bp_div w rr (zr_mul w rq (zr_mul w rn rn nn) qj) nr rt
  have nq := roc_live w (rc_succ (count_one w) two) three
  have nk := aq_live w qj nq (aq_live w nn (ri_two_live w two) (ri_two_live w two))
  have nt := fun to' => nk ((am_zero w rt).mpr (.inr to'))
  obtain ⟨y,ny⟩ := grp.reversible.onto n t
  have yt := an_swap w ny
  have ry := zr_sub w rat rn ny
  have apart := (bp_separate w two three nn qj rt rr).1
  have diff := fun eq => apart (grp.single ((ag_rows w eq am_refl am_refl).mp xr) yt)
  obtain ⟨c,ec⟩ := grp.reversible.onto e y
  have qc := defect_assoc w three ec ny
  obtain ⟨l,ac⟩ := grp.reversible.toProbeSum.total a c
  have lr := bp_rotate w ab ht qb qc ac
  obtain ⟨A,_,last⟩ := bp_column w (ad_axis w qj) av (am_null w) (zr_axis w (zr_sub w ry one ec)) qc
  have at' := zr_axis w rat
  have tA := (bp_root w left last ac lr at' am_zero_left).mpr (.inr (aq_comm w rt at'))
  have Ao := ((am_zero w tA).mp am_refl).resolve_left nt
  obtain ⟨_,B,_,_,_,cc,qB,vt,add,end'⟩ := last
  have eq := am_trans ((rc_add_zero w am_refl).mp add) ((rc_add_zero w Ao).mp end')
  exact ⟨y,t,B,ry,yt,nt,diff,rt,⟨c,ec,(hj_trace w kc lc hi hp pn cc en).mpr qB⟩,
    am_move w (aq_comm w vt at') am_refl am_refl eq⟩

#print axioms by_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
