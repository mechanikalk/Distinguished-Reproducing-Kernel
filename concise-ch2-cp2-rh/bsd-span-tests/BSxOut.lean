import BSxKeep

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

/-- A bound on the total at this c controls every gap at this c.
    The error cutoff does not use a bound at any other ordinate. -/
theorem bsx_out (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (small : BCrSmall Q e o H)
    (two : IntrinsicSum Q e e j) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (jk : am_mul Q e o j k m) :
    ∃ b, rc_count Q e o b ∧ ∀ c u y s,
      rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c →
      BOTotal Q e o H c u → am_mul Q e o m u y → am_mul Q e o c c s → Box Q e o y s →
      ∀ F p a n d v x g z, BPtGap Q e o A B h F H c p a n d → BKAt Q e o H n p v →
        am_mul Q e o d v x → am_mul Q e o k x g → am_mul Q e o n n z → Box Q e o g z := by
  have hj := rc_succ (count_one w) two
  have hm := count_mul w hj hk jk
  obtain ⟨b,hb,err⟩ := bor_error w data small hm (aq_live w jk (ri_two_live w two) nk)
  refine ⟨b,hb,?_⟩
  intro c u y s hc nc bc total mu cc box F p a n d v x g z gap obs dv kx nn
  obtain ⟨l,plus⟩ := (an_group w).reversible.toProbeSum.total c c
  have dp : Within Q e o d p := ⟨l,count_add w hc hc plus,an_swap w (bpt_exact w gap plus)⟩
  obtain ⟨hd,_,_,_,_,_,_,_,_,_,_,left,_⟩ := gap
  obtain ⟨⟨hp,np,_⟩,_,hn,div,_⟩ := left
  obtain ⟨r,hr,ps⟩ := cd_mul w hp (count_mul w hc hc cc)
  obtain ⟨t,pu,_⟩ := am_total w (cd_axis w hp) u
  obtain ⟨q,mv,_⟩ := am_total w (cd_axis w hm) v
  obtain ⟨T',mt,_⟩ := am_total w (cd_axis w hm) t
  obtain ⟨v',kv,_⟩ := am_total w (cd_axis w hk) v
  obtain ⟨_,_,vy,my,bound⟩ := err c p a n v u t s r hc nc bc hp np hn div obs total pu cc ps
  have hv := (bk_at_data w data hn).2.1 p v hp np obs
  obtain ⟨i,hi,jj⟩ := cd_mul w hj hj
  obtain ⟨l',hl,ik⟩ := cd_mul w hi hk
  obtain ⟨x',pv,_⟩ := am_total w (cd_axis w hp) v
  obtain ⟨_,kx',_⟩ := am_total w (cd_axis w hk) x'
  obtain ⟨_,lx',_⟩ := am_total w (cd_axis w hl) x'
  refine bpt_scale w hd hp np dp (whole_mul w (.inl hk) hv kv) (count_mul w hn hn nn)
    (packet_commute w kv dv kx) (packet_commute w kv pv kx') ?_
  refine (bor_scale w two jj hk ik hp np hn nc div hv pv kv kx' lx' cc ps nn).1 ?_
  refine bb_middle_half w two hk jk hv hr kv mv ?_
  intro _ rr
  exact bq_box_diff w (bq_box_mul w (be_self w hp) box (packet_commute w mu pu mt) ps)
    bound (ag_distrib w vy mv my mt) rr

#print axioms bsx_out
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
