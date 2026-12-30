import BSqEstimate
import BSqRead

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

/-- The list is chosen after the square endpoint. Its number of
    actual hits only has to lie between zero and its length k. -/
theorem bsq_reverse (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m) (hk : rc_count Q e o k)
    (tail : ∀ t, rc_count Q e o t → ∃ p, CountPrime Q e o p ∧ Smaller Q e o t p ∧
      ¬ CountDvd Q e o p h ∧
      ∃ g q v b, rc_count Q e o g ∧ IntrinsicSum Q g e p ∧
        rpow_at Q e o g i q ∧ rpow_at Q e o p j v ∧ rc_count Q e o b ∧
        ∀ x n, rc_count Q e o x → ¬ SameRow Q x o → Within Q e o b x →
          am_mul Q e o x x n → ∃ l F s, rc_count Q e o l ∧ Within Q e o l k ∧
            BGbSplit Q e o A B p l F ∧ BSqAt Q e o A B m q v k p n s F G) :
    BOFades Q e o (BUCoeff Q e o A B h) j := by
  have src := (bu_reading w hA hB mask).1
  obtain ⟨hi,data⟩ := bo_layer w src path
  have next := bo_more path ij
  have full := bo_repeat_data w data
  refine (bwn_square w src next (bwn_chord w full (bwn_shift w hA hB mask nh next))).mpr ?_
  intro m' hm' _
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,hs,_,g,hg,ng,out⟩ := bgb_prime w hA hB mask nh
  obtain ⟨a,two⟩ := add e e
  have ha := rc_succ (count_one w) two
  obtain ⟨b,_,pow,_⟩ := rpow_total w (cd_axis w ha) hi
  obtain ⟨D',hD,st⟩ := cd_mul w hs (bmo_count w ha pow)
  obtain ⟨K',De⟩ := add D' e
  have hK := rc_succ hD De
  obtain ⟨L',lB⟩ := add k k
  obtain ⟨u',hu',mulMax⟩ := cd_mul w (count_add w hk hk lB) hK
  obtain ⟨v',geMax⟩ := add u' e
  obtain ⟨J',ieMax⟩ := add v' e
  obtain ⟨target,htarget,jmMax⟩ := cd_mul w (rc_succ (rc_succ hu' geMax) ieMax) hm'
  obtain ⟨t,targetl⟩ := add target k
  obtain ⟨q,hq,sq⟩ := cd_mul w hs (count_add w htarget hk targetl)
  obtain ⟨p,hp,pg,qp,ph,f',y,v,cut,hf,fe,fy,pv,hcut,readAt⟩ := bgb_select w tail hg ng hq
  obtain ⟨N,grid,hN,_⟩ := bu_count w hA hB hp
  obtain ⟨_,_,_,_,scan,ce⟩ := id grid
  have nN := roc_live w (count_read_counts w scan).2.1 ce
  obtain ⟨x,_,sN⟩ := cd_mul w hs hN
  have low := out p hp pg N x ph grid sN
  obtain ⟨u,_,Ny⟩ := cd_mul w hN (bmo_count w hf fy)
  obtain ⟨hv,_,hy,ny,hu,nu⟩ := bgb_live w hp hf fe pv fy hN nN Ny
  obtain ⟨c,_,Du⟩ := cd_mul w hD hu
  have vc := bgb_upper w hp hf fe ij pv fy hN Ny hs sN low two pow st Du
  have rate := bge_single w hA hB mask path ij hp ph hf fe pv fy hN grid Ny
  have ok := bfs_inside w hp.1
  have left := bfs_keep w data ok
  have right := bfs_keep w data (bfs_neg ok)
  obtain ⟨min,hmin,first⟩ := bgb_inner w (bo_repeat_data w left) hv hu rate
  obtain ⟨B',hB',join⟩ := bb_middle_after w hcut hmin
  refine ⟨B',hB',?_⟩
  intro r n z U V hr nr br rr tx mx nz
  obtain ⟨xr,mr,_⟩ := join r br
  obtain ⟨l,F,s',hl,lA,split,obs⟩ := readAt r n hr nr xr rr
  obtain ⟨a₁,d,b₁,_,read,ae,db,by',test⟩ := obs
  obtain ⟨hd,dN⟩ := bsq_sum w hA hB hp grid split read ae
  have targetd := bgb_far w htarget hl hd hs dN sN low lA targetl sq qp
  have hn := count_mul w hr hr rr
  have nn := aq_live w rr nr nr
  have inner := fun x t a z => first n x t a z hn nn (within_trans w mr (count_square_bound w hr rr))
  obtain ⟨sum,lk⟩ := add l k
  have hsum := count_add w hl hk lk
  obtain ⟨g₁,hg₁,mul⟩ := cd_mul w hsum hK
  obtain ⟨i₁,ge⟩ := add g₁ e
  obtain ⟨J,ie⟩ := add i₁ e
  have hJ := rc_succ (rc_succ hg₁ ge) ie
  obtain ⟨t₁,_,jm⟩ := cd_mul w hJ hm'
  have le := bds_harmonic_add w lA (bo_inside w) lk lB
  have le' := bmo_mul w hsum hK le (bo_inside w) mul mulMax
  have Jle := bds_harmonic_add w (bds_harmonic_add w le' (bo_inside w) ge geMax)
    (bo_inside w) ie ieMax
  have tb := within_trans w (bmo_mul w hJ hm' Jle (bo_inside w) jm jmMax)
    (within_trans w targetd ⟨k,hk,db⟩)
  refine bsq_down w full hm' hJ (roc_live w (rc_succ hg₁ ge) ie)
    (count_add w hd hk db) jm tb hn ?_ z U V tx mx nz
  exact bsq_estimate w (bo_repeat_data w left) (bo_repeat_data w right) (bo_repeat_data w data)
    (fun _ _ _ _ _ _ => bmo_loss_div w left right (bfs_add w data ok))
    (bgb_size w eight).1 (bgb_size w eight).2 hv hu nu hk hl hd hy ny dN db Ny by'
    hD Du vc De lk mul ge ie hn inner test

#print axioms bsq_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
