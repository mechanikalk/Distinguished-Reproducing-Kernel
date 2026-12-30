import BPtLocal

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

/-- The earlier list and its actual layer stay fixed. At every
    sufficiently large ordinate a pair occurs beyond any bound.
    No rational extension or smallness premise enters the proof. -/
theorem bpt_access (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (list : BVList Q e o A B i F) :
    ∃ b, rc_count Q e o b ∧ ∀ c t, rc_count Q e o c → ¬ SameRow Q c o →
      Within Q e o b c → rc_count Q e o t →
      ∃ p a n d, ¬ Within Q e o p t ∧ BPtGap Q e o A B h F G c p a n d := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have cols := bsp_marked w hA hB mask nh path list
  obtain ⟨b,hb,away⟩ := bsim_away w list
  obtain ⟨g,hg,ng,late⟩ := bor_rise w hA
  refine ⟨b,hb,?_⟩
  intro c t hc nc bc ht
  obtain ⟨s,cc⟩ := (an_group w).reversible.toProbeSum.total c c
  obtain ⟨q,hq,nq,all⟩ := bv_join w (away c hc nc bc) cols
  obtain ⟨j,hj,first⟩ := bb_middle_after w hg hq
  obtain ⟨u,hu,last⟩ := bb_middle_after w ht (count_add w hc hc cc)
  obtain ⟨m,hm,both⟩ := bb_middle_after w hj hu
  obtain ⟨jm,um,_⟩ := both m (bo_inside w)
  obtain ⟨gm,qm,_⟩ := first m jm
  obtain ⟨tm,sm,_⟩ := last m um
  obtain ⟨l,hl,nl,cover⟩ := count_common_multiple w hm
  have gl := divisor_within w hg nl (cover g hg ng gm)
  obtain ⟨p,x,v,hp,pl,hx,err,null⟩ :=
    bor_offset w hA hB hc hl nl (fun y ly => late y (within_trans w gl ly))
  have pm : ¬ Within Q e o p m := fun hit => pl (cover p hp.1 hp.2.1 hit)
  obtain ⟨miss,col⟩ := all p hp (fun pq => pl (cd_trans w pq (cover q hq nq qm)))
  obtain ⟨a,n,d,gap⟩ := bpt_local w hA hB data one hp col hc nc cc
    (fun ps => pm (within_trans w ps sm)) miss hx err null
  exact ⟨p,a,n,d,fun pt => pm (within_trans w pt tm),gap⟩

#print axioms bpt_access
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
