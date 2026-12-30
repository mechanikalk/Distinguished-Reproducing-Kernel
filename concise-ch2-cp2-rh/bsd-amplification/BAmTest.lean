import BAmReading
import BAmAdjust
import BAmAlong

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

/-- Test one actual remaining cell per late ordinate in a fixed progression.
    Its multiplier is now read solely from the jumps of the tested
    row. The same omitted prime and triangle work throughout. -/
theorem bam_test (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (list : BVList Q e o A B i F)
    (test : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (hd : CountPrime Q e o d) (cut : CountDvd Q e o d h)
    (hL : rc_count Q e o a₁) (hM : rc_count Q e o m₁) (nM : ¬ SameRow Q m₁ o)
    (tri : BOTotal Q e o (BAOnes Q e) j r) :
    BOFades Q e o (BUCoeff Q e o A B h) j ↔
      ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
        Within Q e o b c → CongruentCount Q e o m₁ c a₁ → ∃ p a n v g x t s,
          BOrLoss Q e o A B h F G c p a n ∧ BKAt Q e o H n p v ∧
          BAmReading Q e o H d p r g ∧ am_mul Q e o g v x ∧
          am_mul Q e o k x t ∧ am_mul Q e o n n s ∧ Box Q e o t s := by
  have old := (bor_criterion w hA hB mask nh path list test).1
  have law := bu_law w hA hB (((bu_mask w hA hB).2 h mask).1)
  have data := (bo_layer w (bu_data w law) test).2
  have small := bcv_first w hA hB mask nh test
  have hr := (biv_seen w tri (fun _ _ ht _ _ read =>
    count_move w ht (am_rev (ba_triangle_scan w read)))).1
  have adj := bam_adjust (A := A) (B := B) (h := h) (F := F) (G := G) w data small hr
  obtain ⟨l,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hl := rc_succ (count_one w) two
  have nl := ri_two_live w two
  constructor
  · intro fade k hk nk
    obtain ⟨m,hm,lk⟩ := cd_mul w hl hk
    have nm := aq_live w lk nl nk
    obtain ⟨b,hb,late⟩ := old.mp fade m hm nm
    obtain ⟨u,hu,adjust⟩ := adj m hm nm
    obtain ⟨a₁,ha,both⟩ := bb_middle_after w hb hu
    refine ⟨a₁,ha,?_⟩
    intro c hc nc ac _
    obtain ⟨bc,uc,_⟩ := both c ac
    obtain ⟨p,a,n,v,y,t,s,loss,obs,pv,my,nn,good⟩ := late c hc nc bc
    have hp := loss.1
    have hn := loss.2.2.1
    obtain ⟨g,rg⟩ := (an_group w).reversible.onto r p
    have gr := an_swap w rg
    have hg := bpo_diff w (.inl hp.1) (.inl hr) gr
    have hv := (bk_at_data w data hn).2.1 p v hp.1 hp.2.1 obs
    obtain ⟨x,gv,_⟩ := am_total w (am_star_axis w (whole_real w hg)) v
    obtain ⟨z,kx,_⟩ := am_total w (cd_axis w hk) x
    obtain ⟨w₁,mx,_⟩ := am_total w (cd_axis w hm) x
    obtain ⟨_,_,xq,mq,err⟩ := adjust c p a n v g x y s uc loss obs gr gv pv nn
    refine ⟨p,a,n,v,g,x,z,s,loss,obs,(bam_reading w law test hd cut hp loss.2.1).mpr
      ⟨tri,gr⟩,gv,kx,nn,?_⟩
    exact bb_middle_half w two hk lk (whole_mul w hg hv gv) (count_mul w hn hn nn)
      kx mx (fun _ ss => bq_box_diff w good err (ag_distrib w xq mx mq my) ss)
  intro pick
  refine ⟨H,test,bam_along (A := A) (B := B) (h := h) (F := F) (G := G) w data small hL hM nM ?_⟩
  intro k hk nk
  obtain ⟨m,hm,lk⟩ := cd_mul w hl hk
  have nm := aq_live w lk nl nk
  obtain ⟨b,hb,late⟩ := pick m hm nm
  obtain ⟨u,hu,adjust⟩ := adj m hm nm
  obtain ⟨a₁,ha,both⟩ := bb_middle_after w hb hu
  refine ⟨a₁,ha,?_⟩
  intro c hc nc ac ca
  obtain ⟨bc,uc,_⟩ := both c ac
  obtain ⟨p,a,n,v,g,x,t,s,loss,obs,read,gv,mx,nn,good⟩ := late c hc nc bc ca
  have hp := loss.1
  have hn := loss.2.2.1
  have gr := ((bam_reading w law test hd cut hp loss.2.1).mp read).2
  have hv := (bk_at_data w data hn).2.1 p v hp.1 hp.2.1 obs
  obtain ⟨y,pv,_⟩ := am_total w (cd_axis w hp.1) v
  obtain ⟨z,ky,_⟩ := am_total w (cd_axis w hk) y
  obtain ⟨w₁,my,_⟩ := am_total w (cd_axis w hm) y
  obtain ⟨_,_,xq,mq,err⟩ := adjust c p a n v g x y s uc loss obs gr gv pv nn
  refine ⟨p,a,n,v,y,z,s,loss,obs,pv,ky,nn,?_⟩
  exact bb_middle_half w two hk lk (whole_mul w (.inl hp.1) hv pv) (count_mul w hn hn nn)
    ky my (fun _ ss => be_plus w good err (ag_distrib w xq mx mq my) ss)

#print axioms bam_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
