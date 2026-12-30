import BPtAccess
import BPtBound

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

/-- Test the position difference on the original scan. -/
def BPtSmall (Q : X → X → Prop) (e o A B h : X) (F G H : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ b, rc_count Q e o b ∧ ∀ c p a n d v x y s,
      rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c →
      BPtGap Q e o A B h F G c p a n d → BKAt Q e o H n p v →
      am_mul Q e o d v x → am_mul Q e o k x y → am_mul Q e o n n s → Box Q e o y s

/-- Any earlier list suffices, including the empty one at depth zero.
    The row under test can be at any depth of this very coefficient. -/
theorem bpt_test (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (list : BVList Q e o A B i F)
    (test : BORepeat Q e o (BUCoeff Q e o A B h) j H) :
    BOFades Q e o (BUCoeff Q e o A B h) j ↔ BPtSmall Q e o A B h F G H := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src test).2
  have small := bcv_first w hA hB mask nh test
  have eq : BOFades Q e o (BUCoeff Q e o A B h) j ↔ BOThin Q e o H :=
    bo_replace w src src (fun x _ _ hx nx => src.2.2 x x _ _ hx nx am_refl) test am_refl
  refine eq.trans ⟨?_,?_⟩
  · intro thin k hk nk
    obtain ⟨b,hb,late⟩ := bpt_all w data small thin hk nk
    exact ⟨b,hb,late A B h F G⟩
  intro check
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨g,two⟩ := plus e e
  have hg := rc_succ (count_one w) two
  apply bpt_one (A:=A) (B:=B) (h:=h) (F:=F) (G:=G) w data small hg (ri_two_live w two)
  intro k hk nk
  obtain ⟨l,hl,late⟩ := check k hk nk
  obtain ⟨r,hr,access⟩ := bpt_access w hA hB mask nh path list
  obtain ⟨b,hb,both⟩ := bb_middle_after w hl hr
  refine ⟨b,hb,?_⟩
  intro c hc nc bc
  obtain ⟨lc,rc,_⟩ := both c bc
  obtain ⟨m,cc⟩ := plus c c
  have hm := count_add w hc hc cc
  obtain ⟨t,mm⟩ := plus m m
  have ht := count_add w hm hm mm
  obtain ⟨p,a,n,d,pt,gap⟩ := access c t hc nc rc ht
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,left,_⟩ := id gap
  obtain ⟨hp,_,hn,_⟩ := left
  obtain ⟨u,_,gd⟩ := cd_mul w hg gap.1
  have tp := ((bds_bound w (.inl hp.1) ht).resolve_right pt)
  obtain ⟨q,hq,_,tq⟩ := tp
  obtain ⟨v,obs⟩ := (bk_at_data w data hn).1 p hp.1 hp.2.1
  obtain ⟨x,dv,_⟩ := am_total w (cd_axis w gap.1) v
  obtain ⟨y,kx,_⟩ := am_total w (cd_axis w hk) x
  obtain ⟨s,_,nn⟩ := cd_mul w hn hn
  exact ⟨p,a,n,d,u,v,x,y,s,gap,gd,bpt_wide w gap cc mm ⟨q,hq,tq⟩ two gd,
    obs,dv,kx,nn,late c p a n d v x y s hc nc lc gap obs dv kx nn⟩

#print axioms BPtSmall
#print axioms bpt_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
