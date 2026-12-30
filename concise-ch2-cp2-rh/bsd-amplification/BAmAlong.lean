import BOrReturn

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

/-- Localize the reverse estimate to any fixed arithmetic progression.
    A successful observation at each late member controls the double
    totals there. Bounded gaps give the full tail. -/
theorem bam_along (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (small : BCrSmall Q e o H)
    (hL : rc_count Q e o a₁) (hM : rc_count Q e o m₁) (nM : ¬ SameRow Q m₁ o)
    (hit : ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
        Within Q e o b c → CongruentCount Q e o m₁ c a₁ → ∃ p a n v x g z,
          BOrLoss Q e o A B h F G c p a n ∧ BKAt Q e o H n p v ∧
          am_mul Q e o p v x ∧ am_mul Q e o k x g ∧ am_mul Q e o n n z ∧ Box Q e o g z) :
    BOThin Q e o H := by
  apply (bcv_class w data small).mpr
  intro m hm nm
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hd := rc_succ (count_one w) two
  have nd := ri_two_live w two
  obtain ⟨k,hk,dm⟩ := cd_mul w hd hm
  have nk := aq_live w dm nd nm
  obtain ⟨l,hl,dd⟩ := cd_mul w hd hd
  obtain ⟨j,hj,lk⟩ := cd_mul w hl hk
  obtain ⟨b,hb,late⟩ := hit j hj (aq_live w lk (aq_live w dd nd nd) nk)
  obtain ⟨a,ha,err⟩ := bor_error w data small hk nk
  obtain ⟨i,hi,both⟩ := bb_middle_after w hb ha
  refine ⟨a₁,m₁,hL,hM,nM,i,hi,?_⟩
  intro c u y s hc nc ic ca total mu cc
  obtain ⟨bc,ac,_⟩ := both c ic
  obtain ⟨p,r,n,v,x,g,z,loss,obs,pv,jx,nn,box⟩ := late c hc nc bc ca
  obtain ⟨hp,_,hn,div,_⟩ := loss
  have hs := count_mul w hc hc cc
  obtain ⟨R,_,ps⟩ := cd_mul w hp.1 hs
  obtain ⟨V,kv,_⟩ := am_total w (cd_axis w hk) v
  obtain ⟨X,kx,_⟩ := am_total w (cd_axis w hk) x
  have hv := (bk_at_data w data hn).2.1 p v hp.1 hp.2.1 obs
  have bound := (bor_scale w two dd hk lk hp.1 hp.2.1 hn nc div hv pv kv kx jx cc ps nn).2 box
  obtain ⟨t,pu,_⟩ := am_total w (cd_axis w hp.1) u
  obtain ⟨U,ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨T,kt,_⟩ := am_total w (cd_axis w hk) t
  obtain ⟨Y,W,vy,ky,rest⟩ := err c p r n v u t s R hc nc ac hp.1 hp.2.1 hn div obs total pu cc ps
  have hu := bo_signed w (bo_sum_data w data) total
  refine bb_middle_half w two hm dm hu hs mu ku ?_
  intro q ss
  have hq := count_add w hs hs ss
  obtain ⟨_,_,pq⟩ := cd_mul w hp.1 hq
  exact be_drop w hp.1 hp.2.1 hq (whole_mul w (.inl hk) hu ku)
    (packet_commute w ku pu kt) pq
    (be_plus w bound rest (ag_distrib w vy kv ky kt) (ag_distrib w ss ps ps pq))

#print axioms bam_along
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
