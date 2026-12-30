import BYcWindow
import BYcEnd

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Every depth of the given coefficient obeys the same alternative
    on its own signed and magnitude totals at the requested cutoff. -/
theorem byc_alternative (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hm : rc_count Q e o m)
    (hk : rc_count Q e o k) (hb : rc_count Q e o b) :
    BYbSmall Q e o G m b ∨ BXqSpike Q e o G k b := by
  have src := (bu_reading w hA hB mask).1
  obtain ⟨hi,data⟩ := bo_layer w src path
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨β,z,hβ,_,bβ,sign,dom⟩ :=
    byb_sign w hA hB mask nh path hm hb
  have cap : Box Q e o z m := by
    rcases sign with zm|zm
    · exact ⟨m,hm,bo_inside w,.inl zm⟩
    exact ⟨m,hm,bo_inside w,.inr (an_swap w zm)⟩
  have hz := bx_box_axis w cap
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,ij⟩ := plus i e
  have hj := rc_succ hi ij
  obtain ⟨a,ha,ij'⟩ := cd_mul w hi hj
  obtain ⟨c,aa⟩ := plus a a
  have hc := count_add w ha ha aa
  obtain ⟨r,jc⟩ := plus j c
  obtain ⟨s,hs,ns,early⟩ := count_common_multiple w (count_add w hj hc jc)
  obtain ⟨g,hg,sh⟩ := cd_mul w hs hh
  obtain ⟨u,mm⟩ := plus m m
  obtain ⟨q,uq⟩ := plus u e
  have hq := rc_succ (count_add w hm hm mm) uq
  obtain ⟨p,hp,qq⟩ := cd_mul w hq hq
  obtain ⟨l,hl,pp⟩ := cd_mul w hp hp
  obtain ⟨v,hv,mk⟩ := cd_mul w hm hk
  rcases byb_choose w hA hB mask nh path hg (aq_live w sh ns nh) hl hv with
    ⟨t,φ,ψ,ht,nt,clean,zero,scan,lφ,ψt⟩|joint
  case inr => exact byb_mass w data hm hk mk joint hβ bβ hz cap dom
  have good : ∀ p, CountPrime Q e o p → CountDvd Q e o p t →
      ¬ CountDvd Q e o p h ∧ Within Q e o j p ∧ Within Q e o c p ∧
      ∃ u, BUCoeff Q e o A B h p u ∧ IntrinsicSum Q u i o := by
    intro p hp pt
    have pg := clean p hp pt
    have rp : Within Q e o r p := by
      rcases bsp_compare w (count_add w hj hc jc) (.inl hp.1) with le|⟨d,hd,_,pd⟩
      · exact le
      exact (pg (cd_trans w (early p hp.1 hp.2.1 ⟨d,hd,pd⟩) ⟨h,hh,sh⟩)).elim
    obtain ⟨x,px⟩ := src.1 p hp.1 hp.2.1
    obtain ⟨y,py⟩ := data.1 p hp.1 hp.2.1
    have sum := bo_prime w src (bu_start am_refl am_refl) path hp px py
    exact ⟨fun ph => pg (cd_trans w ph ⟨s,hs,aq_comm w sh (cd_axis w hh)⟩),
      within_trans w ⟨c,hc,jc⟩ rp,within_trans w ⟨j,hj,an_swap w jc⟩ rp,
      x,px,(ag_rows w am_refl am_refl (zero p hp pt y py)).mp sum⟩
  obtain ⟨d,hd,tt⟩ := cd_mul w ht ht
  rcases byc_window w hA hB mask nh path hm hk hβ bβ cap dom hd (aq_live w tt nt nt) with
    done|⟨b₁,N,l₁,k₁,v₁,u₁,hb₁,db,hN,hl₁,cov,hk₁,nk₁,last,kk,vu,base⟩
  case inl => exact done
  obtain ⟨a₁,x,y,ha₁,na₁,hx,nx,hy,ny,ratio,ratio',pass⟩ := byc_period w hA hB mask nh path
    hN hl₁ cov hk₁ hz last base ij ij' aa ht nt φ good scan
  obtain ⟨hφ,nφ⟩ := bge_scan w ht nt scan
  obtain ⟨δ,_,qd⟩ := cd_mul w hq hd
  obtain ⟨η,_,xy⟩ := cd_mul w hx hy
  have rs := byc_ratio_bound w ht nt hφ nφ ha₁ na₁ hx nx hy ny ratio ratio' hq qq pp lφ ψt tt qd xy
  exact byc_end w hA hB ht nt hm hk₁ nk₁ hb₁ hx hy hN hl₁ cov (byc_pos w last) cap
    kk vu mm uq tt db qd xy rs pass

#print axioms byc_alternative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
