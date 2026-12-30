import BOrBalance
import BOrScale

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

/-- A small double total controls the weighted value at every
    column and spacing with a sufficiently large quotient. -/
theorem bor_forward (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (small : BCrSmall Q e o H) (thin : BOThin Q e o H) :
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ c p a n v x g z,
        rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c →
        rc_count Q e o p → ¬ SameRow Q p o → rc_count Q e o n →
        CountDivision Q e o p n c a → BKAt Q e o H n p v →
        am_mul Q e o p v x → am_mul Q e o k x g → am_mul Q e o n n z → Box Q e o g z := by
  intro k hk nk
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hd := rc_succ (count_one w) two
  obtain ⟨j,hj,dk⟩ := cd_mul w hd hk
  have nj := aq_live w dk (ri_two_live w two) nk
  obtain ⟨b,hb,late⟩ := thin j hj nj
  obtain ⟨l,hl,err⟩ := bor_error w data small hj nj
  obtain ⟨i,hi,both⟩ := bb_middle_after w hb hl
  refine ⟨i,hi,?_⟩
  intro c p a n v x g z hc nc ic hp np hn div obs pv kx nn
  obtain ⟨bc,lc,_⟩ := both c ic
  obtain ⟨u,total⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hc
  obtain ⟨s,hs,cc⟩ := cd_mul w hc hc
  obtain ⟨r,hr,ps⟩ := cd_mul w hp hs
  obtain ⟨t,pu,_⟩ := am_total w (cd_axis w hp) u
  obtain ⟨U,ju,_⟩ := am_total w (cd_axis w hj) u
  obtain ⟨V,jv,_⟩ := am_total w (cd_axis w hj) v
  obtain ⟨T,jt,_⟩ := am_total w (cd_axis w hj) t
  obtain ⟨Y,kv,_⟩ := am_total w (cd_axis w hk) v
  obtain ⟨y,u',vy,jy,bound⟩ := err c p a n v u t s r hc nc lc hp np hn div obs total pu cc ps
  have hv := (bk_at_data w data hn).2.1 p v hp np obs
  obtain ⟨D,hD,dd⟩ := cd_mul w hd hd
  obtain ⟨J,hJ,Dk⟩ := cd_mul w hD hk
  obtain ⟨_,Jx,_⟩ := am_total w (cd_axis w hJ) x
  refine (bor_scale w two dd hk Dk hp np hn nc div hv pv kv kx Jx cc ps nn).1 ?_
  refine bb_middle_half w two hk dk hv hr kv jv ?_
  intro _ rr
  exact bq_box_diff w
    (bq_box_mul w (be_self w hp) (late c u U s hc nc bc total ju cc)
      (packet_commute w ju pu jt) ps) bound (ag_distrib w vy jv jy jt) rr

#print axioms bor_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
