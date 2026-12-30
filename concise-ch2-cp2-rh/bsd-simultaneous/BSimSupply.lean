import BSimMeet
import BSimRange
import BSimAway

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

/-- Choose one free replacement strictly below u, after fixing the
    whole interval and the lower prime threshold. Earlier selections,
    both consecutive divisor layers and the preceding closed family
    stay fixed. The lower cutoff works for every endpoint. -/
theorem bsim_supply (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (list : BVList Q e o A B i F)
    (old : BUClosed Q e o A B C)
    (live : BULive Q e o A B u) (free : BUFree Q e o A B C u) :
    ∃ a, rc_count Q e o a ∧ ∀ b l t,
      Within Q e o a b → rc_count Q e o l → rc_count Q e o t →
      ∃ s x y z, rc_count Q e o s ∧
        BUSpan Q e o A B C u x ∧ BUFree Q e o A B C x ∧ ¬ BUSpan Q e o A B C x u ∧
        BSimRange Q e o A B h F G b l t s x y z := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have cols := bsp_marked w hA hB mask nh path list
  obtain ⟨r,hr,all⟩ := bsim_window w list
  obtain ⟨a,ha,after⟩ := bb_middle_after w hr (count_one w)
  refine ⟨a,ha,?_⟩
  intro b l t ab hl ht
  obtain ⟨j,ll⟩ := (an_group w).reversible.toProbeSum.total l l
  obtain ⟨m,hm,both⟩ := bb_middle_after w ht (count_add w hl hl ll)
  obtain ⟨tm,jm,_⟩ := both m (bo_inside w)
  obtain ⟨d,hd,nd,cover⟩ := count_common_multiple w hm
  obtain ⟨k,hk,nk,outer⟩ :=
    bv_join w (bv_keep hd nd) (bv_join w cols (all l hl))
  obtain ⟨v,uv,miss,no⟩ := free.2 u bu_seed free.1
  have atV := (bu_span w old live).1 v uv
  obtain ⟨x,pt,poles,vx,fx⟩ :=
    bsim_meet w hA hB mask nh old hk nk v atV (bu_replace free uv miss)
  have past : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p k →
      ¬ Within Q e o p t ∧ ¬ Within Q e o p j := by
    intro p hp pk
    have pm : ¬ Within Q e o p m := fun hit =>
      (outer p hp pk).1 (cover p hp.1 hp.2.1 hit)
    exact ⟨fun q => pm (within_trans w q tm),fun q => pm (within_trans w q jm)⟩
  have small : ∀ p, CountPrime Q e o p → Within Q e o p t → BPoAt Q e o p p x := by
    intro p hp pt'
    rcases cd_decide w hp.1 hk with hit|pk
    · exact poles p hp hit
    exact ((past p hp pk).1 pt').elim
  have late : ∀ c, Within Q e o b c → ¬ SameRow Q c e :=
    fun c bc => (after c (within_trans w ab bc)).2.2
  obtain ⟨s,y,z,hs,range⟩ := bsim_range (i := i) (F := F) (h := h) w hA hB data unit hl late ll
    (fun p hp pk => ⟨(past p hp pk).1,(past p hp pk).2,
      (outer p hp pk).2.1,fun c hc nc bc =>
        (outer p hp pk).2.2 c hc nc (after c (within_trans w ab bc)).1⟩)
    poles small pt
  exact ⟨s,x,y,z,hs,bu_nested uv vx,fx,fun xu => no (bu_nested vx xu),range⟩

#print axioms bsim_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
