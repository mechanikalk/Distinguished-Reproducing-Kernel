import BGbReturn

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

/-- A later passing layer supplies arbitrarily late successful squares
    at the specified earlier depth. For k the root of the window start,
    its next square is at most 2k+1 steps away, hence within 3k. -/
theorem bsq_windows (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (jl : Within Q e o j l) (fade : BOFades Q e o (BUCoeff Q e o A B h) l) :
    ∀ m c, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o c →
      ∃ r n, rc_count Q e o r ∧ ¬ SameRow Q r o ∧ Within Q e o c r ∧ am_mul Q e o r r n ∧
        ∀ x y z, BOTotal Q e o (BODiv Q e o G) n x → am_mul Q e o m x y →
          am_mul Q e o n n z → Box Q e o y z := by
  have src := (bu_reading w hA hB mask).1
  have next := bo_more path ij
  have data := (bo_layer w src next).2
  obtain ⟨d,hd,jd⟩ := jl
  have recur := bex_descend w data ((bsp_split w src next hd jd).mp fade)
  obtain ⟨H,other,thin⟩ := fade
  have late := (bo_layer w src other).2
  have slope := bwn_slope w late (bwn_chord w late (bwn_shift w hA hB mask nh other))
    (bwn_thin w late thin)
  have flat := bwn_flat w data (bwn_chord w data (bwn_shift w hA hB mask nh next))
    ((bwn_same w src next).mp ((bwn_same w src other).mpr slope))
  have runs := bwn_runs w data flat (bcv_first w hA hB mask nh next) recur
  intro m c hm nm hc
  have plus := (an_group w).reversible.toProbeSum.total
  have he := count_one w
  obtain ⟨a,two⟩ := plus e e
  obtain ⟨b,three⟩ := plus a e
  have ha := rc_succ he two
  obtain ⟨q,hq,cc⟩ := cd_mul w hc hc
  obtain ⟨t,qt⟩ := plus q e
  obtain ⟨z,k,u,hz,⟨d',hd',_,tz⟩,root,bu,win⟩ :=
    runs m b t hm nm (rc_succ ha three) (roc_live w ha three) (rc_succ hq qt)
  have tz' : Within Q e o t z := ⟨d',hd',tz⟩
  have ck := root.2.2 c q hc cc (within_trans w ⟨e,he,qt⟩ tz')
  have ek := root.2.2 e e he am_one_left (within_trans w ⟨q,hq,an_swap w qt⟩ tz')
  have hk := root.1
  obtain ⟨r,kr⟩ := plus k e
  have hr := rc_succ hk kr
  obtain ⟨n,_,rr⟩ := cd_mul w hr hr
  obtain ⟨v,hv,zv⟩ := bwn_next w hz root kr rr
  obtain ⟨x,kk,xz⟩ := root.2.1
  obtain ⟨y,_,ky⟩ := cd_mul w hk hr
  have ke := am_one_right w (cd_axis w hk)
  have xy := ag_distrib w kr kk ke ky
  have yn := ag_distrib w kr (aq_comm w ky (cd_axis w hr)) (am_one_right w (cd_axis w hr)) rr
  obtain ⟨s,ks⟩ := plus k r
  have xs := az_rotate w xy ks yn
  obtain ⟨p,_,kp⟩ := cd_mul w hk ha
  have rp := bds_harmonic_add w (bo_inside w) ek kr (ag_distrib w two ke ke kp)
  have su := bds_harmonic_add w (bo_inside w) rp ks
    (an_swap w (ag_distrib w three kp ke (aq_comm w bu (cd_axis w hk))))
  obtain ⟨g,zs⟩ := plus z s
  have vs := be_skip w (an_swap w zv) (an_swap w zs) (bds_harmonic_add w xz (bo_inside w) xs zs)
  exact ⟨r,n,hr,roc_live w hk kr,within_trans w ck ⟨e,he,kr⟩,rr,
    fun x y z => win v n x y z hv (within_trans w vs su) zv⟩

#print axioms bsq_windows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
