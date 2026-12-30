import BGbDown
import BGbSelect
import BGbLocal
import BGbPrime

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

/-- For each requested precision choose a prime beyond the cost of
    every allowed pair of counts. No shared endpoint threshold is needed. -/
theorem bgb_reverse (w : rw_marked Q e o f M D P)
    {a' b' : X} (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m) (hA' : rc_count Q e o a') (hB' : rc_count Q e o b')
    (tail : ∀ t, rc_count Q e o t → ∃ p, CountPrime Q e o p ∧ Smaller Q e o t p ∧
      ¬ CountDvd Q e o p h ∧ ∃ l k F, rc_count Q e o l ∧ Within Q e o l a' ∧
        rc_count Q e o k ∧ Within Q e o k b' ∧ BGbSplit Q e o A B p l F ∧
        BGbAt Q e o A B i j m k p F G) :
    BOFades Q e o (BUCoeff Q e o A B h) j := by
  have src := (bu_reading w hA hB mask).1
  obtain ⟨hi,data⟩ := bo_layer w src path
  refine (bfs_thin w src (bo_more path ij)).mpr ?_
  intro m' hm' _
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,hs,_,g,hg,ng,out⟩ := bgb_prime w hA hB mask nh
  obtain ⟨a,two⟩ := add e e
  have ha := rc_succ (count_one w) two
  obtain ⟨b,_,pow,_⟩ := rpow_total w (cd_axis w ha) hi
  obtain ⟨D',hD,st⟩ := cd_mul w hs (bmo_count w ha pow)
  obtain ⟨K',De⟩ := add D' e
  have hK := rc_succ hD De
  obtain ⟨L',lB⟩ := add a' b'
  obtain ⟨u',hu',mulMax⟩ := cd_mul w (count_add w hA' hB' lB) hK
  obtain ⟨v',geMax⟩ := add u' e
  obtain ⟨J',ieMax⟩ := add v' e
  obtain ⟨target,htarget,jmMax⟩ := cd_mul w (rc_succ (rc_succ hu' geMax) ieMax) hm'
  obtain ⟨t,targetl⟩ := add target a'
  obtain ⟨q,hq,sq⟩ := cd_mul w hs (count_add w htarget hA' targetl)
  obtain ⟨p,hp,pg,qp,ph,l,k,F,hl,lA,hk,kB,split,obs⟩ := bgb_select w tail hg ng hq
  obtain ⟨a₁,_,d,N,read,ha₁,ae,dN,grid,hN,nN⟩ :=
    split
  have hd := rc_succ ha₁ ae
  obtain ⟨_,_,_,b₁,_,y,v,_,other,step,part,hf,fe,fy,pv,by',test⟩ := obs
  have db := bgb_refit w read ae other step part
  obtain ⟨x,_,sN⟩ := cd_mul w hs hN
  have low := out p hp pg N x ph grid sN
  have targetd := bgb_far w htarget hl hd hs dN sN low lA targetl sq qp
  obtain ⟨u,_,Ny⟩ := cd_mul w hN (bmo_count w hf fy)
  obtain ⟨hv,_,hy,ny,hu,nu⟩ := bgb_live w hp hf fe pv fy hN nN Ny
  obtain ⟨c,_,Du⟩ := cd_mul w hD hu
  have vc := bgb_upper w hp hf fe ij pv fy hN Ny hs sN low two pow st Du
  have rate := bge_single w hA hB mask path ij hp ph hf fe pv fy hN grid Ny
  have ok := bfs_inside w hp.1
  have left := bfs_keep w data ok
  have right := bfs_keep w data (bfs_neg ok)
  obtain ⟨sum,lk⟩ := add l k
  have hsum := count_add w hl hk lk
  obtain ⟨g₁,hg₁,mul⟩ := cd_mul w hsum hK
  obtain ⟨i₁,ge⟩ := add g₁ e
  obtain ⟨J,ie⟩ := add i₁ e
  have hJ := rc_succ (rc_succ hg₁ ge) ie
  obtain ⟨t₁,_,jm⟩ := cd_mul w hJ hm'
  have le := bds_harmonic_add w lA kB lk lB
  have le' := bmo_mul w hsum hK le (bo_inside w) mul mulMax
  have Jle := bds_harmonic_add w (bds_harmonic_add w le' (bo_inside w) ge geMax)
    (bo_inside w) ie ieMax
  have tb := within_trans w (bmo_mul w hJ hm' Jle (bo_inside w) jm jmMax)
    (within_trans w targetd ⟨k,hk,db⟩)
  refine bgb_down w (bo_repeat_data w data) hm' hJ (roc_live w (rc_succ hg₁ ge) ie)
    (count_add w hd hk db) jm tb ?_
  exact bgb_estimate w (bo_repeat_data w left) (bo_repeat_data w right) (bo_repeat_data w data)
    (fun _ _ _ _ _ _ => bmo_loss_div w left right (bfs_add w data ok))
    (bgb_size w eight).1 (bgb_size w eight).2 hv hu nu hk hl hd hy ny dN db Ny by'
    hD Du vc De lk mul ge ie rate test

#print axioms bgb_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
