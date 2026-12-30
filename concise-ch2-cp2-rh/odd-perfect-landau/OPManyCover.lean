import OPManyWindow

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

/-- A single positive divisor of the factorial is absent from
    all column returns. It exceeds the joint cost of keeping the
    original cutoff and removing the prescribed rows. -/
theorem op_many_cover {B W E Y G H Z : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (six : am_mul Q e o t d s) (eighteen : am_mul Q e o s t u)
    (eight : am_mul Q e o l d i) (scale : am_mul Q e o i u j)
    (hg : rc_count Q e o g) (grid : OPGridScale Q e o d t l g)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mi : am_mul Q e o m i a) (la : am_mul Q e o l a r)
    (dy : rpow_at Q e o d r Y) (yt : rpow_at Q e o Y t G) (gt : rpow_at Q e o G t H)
    (gh : am_mul Q e o H g Z)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (sq : am_mul Q e o n n b)
    (an : Within Q e o a n) (zn : Smaller Q e o Z n)
    (db : am_mul Q e o d b z) (zk : Within Q e o z k)
    (lz : am_mul Q e o l z x) (kx : Within Q e o k x)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (dk : am_mul Q e o d k c)
    (fac : OPFact Q e o c B)
    (hh : rc_count Q e o h) (jh : am_mul Q e o j h y) (yk : Within Q e o y k)
    (mv : am_mul Q e o m k v) (vv : am_mul Q e o v v p)
    (pw : rpow_at Q e o p h W) (hE : rc_count Q e o E) (ew : Within Q e o E W) :
    ∃ c y a U, rc_count Q e o c ∧ (¬ SameRow Q c o) ∧ rpow_at Q e o c t y ∧
      OPSilent Q e o a ∧ CountDvd Q e o a B ∧ am_mul Q e o y E U ∧ Smaller Q e o U a ∧
      ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i v → CountDvd Q e o i c := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hi := count_mul w hl hd eight
  have ni := aq_live w eight (roc_live w ht four) (roc_live w (count_one w) two)
  have hY := op_period_power_count w hd dy
  have hb := count_mul w hn hn sq
  have hv := count_mul w hm hk mv
  obtain ⟨z',hz',dz⟩ := cd_mul w hd (count_mul w hd hb db)
  have lb := am_compose w (op_four w two three four) db dz
  have ib := am_compose w eight db lz
  obtain ⟨P',small⟩ := op_fact_exists w hz'
  have pb := op_grid_prefix w small fac (op_within_mul w hd zk dz dk)
  obtain ⟨f',_,self,_⟩ := rpow_total w (cd_axis w hb) hb
  obtain ⟨g',_,gb,_⟩ := rpow_total w (cd_axis w hg) hb
  obtain ⟨A,V,R,ha,ap,at',vz,xr⟩ := op_grid_mass w two three four grid hn nn sq lb small self gb
  obtain ⟨q,hq,lv⟩ := cd_mul w hl hv
  obtain ⟨L,_,dq,_⟩ := rpow_total w (cd_axis w hd) hq
  obtain ⟨C,hc,nc,cl,all⟩ := op_short_cover w two three four hv (aq_live w mv nm nk) lv dq
  obtain ⟨T,_,ct,_⟩ := rpow_total w (cd_axis w hc) ht
  obtain ⟨U,_,ue⟩ := cd_mul w (op_period_power_count w hc ct) hE
  obtain ⟨d',_,yb,_⟩ := rpow_total w (cd_axis w hY) hb
  obtain ⟨u',_,nb,_⟩ := rpow_total w (cd_axis w hn) hb
  obtain ⟨i',_,et,_⟩ := rpow_total w (cd_axis w hE) ht
  obtain ⟨bound,ij⟩ := op_many_window w two three four six eighteen scale hm hi ni mi la dy
    an hn nn sq ib kx hh jh yk hv mv vv lv dq pw hE ew yb nb et
  exact ⟨C,T,A,U,hc,nc,ct,ha,cd_trans w ap pb,ue,op_many_price w ht hn nn sq self hg gb ha.1
    at' vz xr hY yt gt gh zn yb hc (within_trans w cl bound) ct hE et nb ij ue,all⟩

#print axioms op_many_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
