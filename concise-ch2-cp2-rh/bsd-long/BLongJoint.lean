import BLongJump
import BLongSmall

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

/-- Both neighboring errors are small at the same scale on
    every sufficiently late prime square with side p+1. Their
    difference remains nonzero modulo p for every allowed clearing. -/
theorem blong_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∃ b, rc_count Q e o b ∧
      ∀ p, CountPrime Q e o p → Within Q e o b p →
        ∃ r n t s, IntrinsicSum Q p e r ∧ am_mul Q e o r r n ∧
          am_mul Q e o n r t ∧ am_mul Q e o n n s ∧
          (∃ m l, rc_count Q e o m ∧ ¬ CountDvd Q e o p m ∧ am_mul Q e o p m l ∧
            rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BACovers Q e o r l) ∧
          ∀ m l, rc_count Q e o m → ¬ CountDvd Q e o p m → am_mul Q e o p m l →
            rc_count Q e o l → BACovers Q e o r l →
            ∃ E J x, BLongError Q e o G p r n l t E ∧
              BLongError Q e o (BODiv Q e o G) p r n l t J ∧
              IntrinsicSum Q E x J ∧ ¬ BPEven Q e o p x ∧
              ∀ v y u, am_mul Q e o k E v → am_mul Q e o k J y → am_mul Q e o l s u →
                Box Q e o v u ∧ Box Q e o y u := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,ij⟩ := plus i e
  intro k hk nk
  obtain ⟨a,ha,first⟩ := blong_small w hA hB mask nh path k hk nk
  obtain ⟨c,hc,second⟩ := blong_small w hA hB mask nh (bo_more path ij) k hk nk
  obtain ⟨b,hb,after⟩ := bb_middle_after w ha hc
  refine ⟨b,hb,?_⟩
  intro p hp bp
  obtain ⟨r,pr⟩ := plus p e
  have hr := rc_succ hp.1 pr
  obtain ⟨ar,cr,_⟩ := after r (within_trans w bp ⟨e,count_one w,pr⟩)
  obtain ⟨n,hn,rr⟩ := cd_mul w hr hr
  obtain ⟨t,_,nt⟩ := cd_mul w hn hr
  obtain ⟨s,_,nn⟩ := cd_mul w hn hn
  refine ⟨r,n,t,s,pr,rr,nt,nn,blong_cover w hp pr,?_⟩
  intro m l hm miss pm hl cover
  obtain ⟨E,left⟩ := blong_error w data hp.1 pr rr nt hl cover
  obtain ⟨J,right⟩ := blong_error w (bo_repeat_data w data) hp.1 pr rr nt hl cover
  obtain ⟨x,ex⟩ := (an_group w).reversible.onto E J
  refine ⟨E,J,x,left,right,ex,blong_jump w src (bu_start am_refl am_refl)
    path hp pr rr nt hm miss pm left right ex,?_⟩
  intro v y u kv ky lu
  exact ⟨first p r n l t E s v u hp.1 pr ar rr nt hl cover left nn kv lu,
    second p r n l t J s y u hp.1 pr cr rr nt hl cover right nn ky lu⟩

#print axioms blong_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
