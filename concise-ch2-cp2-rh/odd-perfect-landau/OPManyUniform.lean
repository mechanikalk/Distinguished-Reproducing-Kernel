import OPManyCover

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

/-- Uniformity in the endpoint, the deletion count and
    every admissible positive product of the deleted rows. -/
theorem op_many_uniform (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (six : am_mul Q e o t d s) (eighteen : am_mul Q e o s t u)
    (eight : am_mul Q e o l d i) (scale : am_mul Q e o i u j)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
    ∀ k c B h y v p W E, rc_count Q e o k → Within Q e o z k → am_mul Q e o d k c → OPFact Q e o c B →
      rc_count Q e o h → am_mul Q e o j h y → Within Q e o y k →
      am_mul Q e o m k v → am_mul Q e o v v p → rpow_at Q e o p h W →
      rc_count Q e o E → Within Q e o E W →
    ∃ c y a U, rc_count Q e o c ∧ (¬ SameRow Q c o) ∧ rpow_at Q e o c t y ∧
      OPSilent Q e o a ∧ CountDvd Q e o a B ∧ am_mul Q e o y E U ∧ Smaller Q e o U a ∧
      ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i v → CountDvd Q e o i c := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨g,hg,_,grid⟩ := op_grid_scale w two three four
  obtain ⟨a,ha,mi⟩ := cd_mul w hm (count_mul w hl hd eight)
  obtain ⟨r,hr,la⟩ := cd_mul w hl ha
  obtain ⟨Y,_,dy,_⟩ := rpow_total w (cd_axis w hd) hr
  obtain ⟨G,_,yt,_⟩ := rpow_total w (rpow_axis w dy) ht
  obtain ⟨H,_,gt,_⟩ := rpow_total w (rpow_axis w yt) ht
  have hG := op_period_power_count w (op_period_power_count w hd dy) yt
  obtain ⟨Z,hZ,gh⟩ := cd_mul w (op_period_power_count w hG gt) hg
  obtain ⟨u',az⟩ := plus a Z
  obtain ⟨A,ua⟩ := plus u' e
  have hu := count_add w ha hZ az
  have hA := rc_succ hu ua
  have nA := roc_live w hu ua
  obtain ⟨c,hc,AA⟩ := cd_mul w hA hA
  have nc := aq_live w AA nA nA
  obtain ⟨l',hl',cc⟩ := cd_mul w hc hc
  obtain ⟨z,_,dl⟩ := cd_mul w hd hl'
  refine ⟨z,count_mul w hd hl' dl,aq_live w dl nd (aq_live w cc nc nc),?_⟩
  intro k i' B h y v p W E hk low dk fac hh jh yk mv vv pw hE ew
  obtain ⟨n,b,z',x,hn,nn,sq,cb,db,zk,lz,kx⟩ :=
    op_grid_window w two three four hc nc cc dl hk low
  have nk : ¬ SameRow Q k o := by
    intro ko
    obtain ⟨g',hg',d⟩ := zk
    exact aq_live w db nd (aq_live w sq nn nn) (ro_proper w
      (roc_nonnegative w (count_mul w hd (count_mul w hn hn sq) db)) (roc_nonnegative w hg')
      ((ag_rows w am_refl am_refl ko).mp d)).1
  have An := op_grid_cancel w hA hn hd nd
    (rpow_succ (rpow_one w (cd_axis w hA)) two AA)
    (rpow_succ (rpow_one w (cd_axis w hn)) two sq) cb
  have un := within_trans w ⟨e,count_one w,ua⟩ An
  have zn := (op_bound w hn hZ).resolve_left fun nz =>
    read_no_back w ⟨e,count_one w,am_one_live w,ua⟩
      (within_trans w An (within_trans w nz ⟨a,ha,an_swap w az⟩))
  exact op_many_cover w two three four six eighteen eight scale hg grid hm nm mi la dy yt gt gh
    hn nn sq (within_trans w ⟨Z,hZ,az⟩ un) zn db zk lz kx hk nk dk fac hh jh yk mv vv pw hE ew

#print axioms op_many_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
