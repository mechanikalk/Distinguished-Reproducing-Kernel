import BAmGain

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

/-- Once c is given the multiplier and the prime threshold can
    both be prescribed. Keep the old list and the actual next layer. -/
theorem bam_access (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (list : BVList Q e o A B i F) :
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ c z t, rc_count Q e o c → ¬ SameRow Q c o →
        Within Q e o b c → rc_count Q e o z → rc_count Q e o t →
        ∃ p a n d v x y s, ¬ Within Q e o p t ∧ BOrLoss Q e o A B h F G c p a n ∧
          am_mul Q e o z c d ∧ Within Q e o d p ∧
          BKAt Q e o (BODiv Q e o G) n p v ∧ am_mul Q e o k v x ∧
          am_mul Q e o z x y ∧ am_mul Q e o n n s ∧ Box Q e o y s := by
  intro k hk nk
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  have next := bo_more path ij
  have data := (bo_layer w (bu_reading w hA hB mask).1 next).2
  obtain ⟨l,hl,gain⟩ := bam_gain w data (bcv_first w hA hB mask nh next) k hk nk
  obtain ⟨r,hr,hit⟩ := bor_access w hA hB mask nh path list
  obtain ⟨b,hb,both⟩ := bb_middle_after w hl hr
  refine ⟨b,hb,?_⟩
  intro c z t hc nc bc hz ht
  obtain ⟨lc,rc,_⟩ := both c bc
  obtain ⟨d,hd,zc⟩ := cd_mul w hz hc
  obtain ⟨m,hm,after⟩ := bb_middle_after w hd ht
  obtain ⟨dm,tm,_⟩ := after m (bo_inside w)
  obtain ⟨p,a,n,pm,loss⟩ := hit c m hc nc rc hm
  have hp := loss.1
  have hn := loss.2.2.1
  have dp := (bds_bound w (.inl hd) hp.1).resolve_left (by
    rintro ⟨q,hq,_,pq⟩
    exact pm (within_trans w ⟨q,hq,pq⟩ dm))
  obtain ⟨v,obs⟩ := (bk_at_data w data hn).1 p hp.1 hp.2.1
  obtain ⟨x,kv,_⟩ := am_total w (cd_axis w hk) v
  obtain ⟨y,zx,_⟩ := am_total w (cd_axis w hz) x
  obtain ⟨s,_,nn⟩ := cd_mul w hn hn
  exact ⟨p,a,n,d,v,x,y,s,fun pt => pm (within_trans w pt tm),loss,zc,dp,obs,kv,zx,nn,
    gain p n c a v z d x y s hp.1 hp.2.1 lc hn loss.2.2.2.1 obs hz zc dp kv zx nn⟩

#print axioms bam_access
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
