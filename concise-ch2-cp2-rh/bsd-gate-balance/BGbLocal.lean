import BGbLock
import BGbRecover

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Compare the two proposed integers on one common endpoint. -/
theorem bgb_dual (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (eight : BGbEight Q e m)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (ha : rc_count Q e o a)
    (upper : ∃ r, IntrinsicSum Q v v r ∧ ∃ s, IntrinsicSum Q r v s ∧ Within Q e o a s)
    (hb : rc_count Q e o b) (left : BGbCheck Q e o m v a F) (right : BGbCheck Q e o m v b F) :
    SameRow Q a b := by
  obtain ⟨i,hi,first⟩ := left
  obtain ⟨j,hj,second⟩ := right
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,ij⟩ := add i j
  obtain ⟨n,ke⟩ := add k e
  have hk := count_add w hi hj ij
  have hn := rc_succ hk ke
  have nn := roc_live w hk ke
  have kn : Within Q e o k n := ⟨e,count_one w,ke⟩
  have out := bo_sum_data w (bo_sum_data w data)
  obtain ⟨x,nx⟩ := out.1 n hn nn
  obtain ⟨t,tri⟩ := (bo_sum_data w (bo_sum_data w (ba_ones w))).1 n hn nn
  obtain ⟨z,_,xx⟩ := cd_mul w hn hn
  obtain ⟨q,tt⟩ := add t t
  obtain ⟨ht,nt,_⟩ := bgb_triangle w hn nn xx tri tt
  obtain ⟨s,_,vt⟩ := cd_mul w hv ht
  obtain ⟨r,ax,_⟩ := am_total w (cd_axis w ha) x
  obtain ⟨d,bx,_⟩ := am_total w (cd_axis w hb) x
  obtain ⟨u,rs⟩ := add r s
  obtain ⟨l,ds⟩ := add d s
  have real := cd_axis w (bgb_size w eight).1
  obtain ⟨U,mu,_⟩ := am_total w real u
  obtain ⟨V,ml,_⟩ := am_total w real l
  exact bgb_lock w eight hv nv ha upper hb ht nt (out.2.1 n x hn nn nx) ax bx vt rs ds mu ml
    (first n x t r s u U hn nn (within_trans w ⟨j,hj,ij⟩ kn) nx tri ax vt rs mu)
    (second n x t d s l V hn nn (within_trans w ⟨i,hi,an_swap w ij⟩ kn) nx tri bx vt ds ml)

/-- Under the original fading hypothesis one fixed precision recovers
    the count of all bounded marked hits at each eligible prime. -/
theorem bgb_local (w : rw_marked Q e o f M D P)
    (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) j)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h) (split : BGbSplit Q e o A B p l F)
    (hk : rc_count Q e o k) (obs : BGbAt Q e o A B i j m k p F G) :
    SameRow Q k l := by
  obtain ⟨a,s,d,N,read,ha,ae,dl,grid,hN,nN⟩ := split
  obtain ⟨a',s',d',b,f',y,v,u,other,step,part,hf,fe,fy,pv,by',test⟩ := obs
  have db := bgb_refit w read ae other step part
  have hA := be_integer w ar
  have hB := be_integer w br
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have out := bo_repeat_data w (bfs_keep w data (bfs_neg (bfs_inside w hp.1)))
  obtain ⟨t,_,Ny⟩ := cd_mul w hN (bmo_count w hf fy)
  have exactTest := bgb_observe w hA hB mask path ij eight fade hp ph hf fe pv fy hN nN grid Ny
  obtain ⟨hv,nv,hy,ny,ht,_⟩ := bgb_live w hp hf fe pv fy hN nN Ny
  have hb := count_add w (rc_succ ha ae) hk db
  have eq := bgb_dual w out eight hv nv ht
    (bgb_ceiling w hA hB hp hf fe ij pv fy grid Ny) (count_mul w hb hy by') exactTest test
  have Nb := (am_cancel w ny (aq_comm w Ny (cd_axis w hy)) (aq_comm w by' (cd_axis w hy))).mpr eq
  exact (an_group w).cancel db dl (am_rev Nb)

#print axioms bgb_dual
#print axioms bgb_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
