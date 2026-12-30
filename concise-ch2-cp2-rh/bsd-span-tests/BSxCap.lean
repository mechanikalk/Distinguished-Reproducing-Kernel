import BSxTransfer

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

/-- Keep the spacing q distinct from the cap p on the quotients.
    At every endpoint through q p, even the initial terms are
    covered by the same first-sum estimate at scale p. -/
theorem bsx_cap (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (small : BCrSmall Q e o G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ q p z n a c x y,
      rc_count Q e o q → ¬ SameRow Q q o → rc_count Q e o p → Within Q e o b p →
      am_mul Q e o q p z → rc_count Q e o n → Within Q e o n z →
      BKAt Q e o G n q a → BKAt Q e o (BAOnes Q e) n q c →
      am_mul Q e o k a x → am_mul Q e o p c y → Box Q e o x y := by
  obtain ⟨b,hb,bound⟩ := bor_first_bound w data small hk nk
  refine ⟨b,hb,?_⟩
  intro q p z n a c x y hq nq hp bp qp _ nz left right ka pc
  have ones := ba_ones w
  have out := bo_sum_data w (bk_stride w ones hq nq)
  refine left (fun i u => Within Q e o i z → ∀ v r s,
    BKAt Q e o (BAOnes Q e) i q v → am_mul Q e o k u r → am_mul Q e o p v s →
      Box Q e o r s) ?_ ?_ nz c x y right ka pc
  · intro i u io uo _ v r s scan ku pv
    have ro := (am_zero w ku).mpr (.inr uo)
    have so := (am_zero w pv).mpr (.inr (bk_empty w io scan))
    exact ⟨s,rc_null so,bo_inside w,.inl (am_trans ro (am_rev so))⟩
  intro i d u v hi ih id step dz t r s scan kv pt
  have hd := rc_succ hi id
  obtain ⟨_,g,dg,ug⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  obtain ⟨h,dh⟩ := out.1 d hd (roc_live w hi id)
  obtain ⟨l,prev⟩ := bo_exists w out (rc_null am_refl) hi
  obtain ⟨j,_,div,first⟩ := bor_stride_read w data hq nq hd dg
  obtain ⟨_,_,alt,second⟩ := bor_stride_read w ones hq nq hd dh
  have hj := am_trans (ba_triangle_scan w second) (am_rev (residue_unique w hq div alt).1)
  obtain ⟨count,hr,_,m,qj,mr⟩ := div
  have jp := be_order w hq nq count hp qj qp (within_trans w ⟨_,hr,mr⟩ dz)
  obtain ⟨U,ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨V,pl,_⟩ := am_total w (cd_axis w hp) l
  obtain ⟨R,kg,_⟩ := am_total w (cd_axis w hk) g
  obtain ⟨S,ph,_⟩ := am_total w (cd_axis w hp) h
  exact be_plus w (ih (within_trans w ⟨e,count_one w,id⟩ dz) l U V prev ku pl)
    (bound p j g R S hp bp count jp first kg (am_move w ph am_refl hj am_refl))
    (ag_distrib w ug ku kg kv) (ag_distrib w (bk_next w out hi id prev dh scan) pl ph pt)

/-- The same cutoff works for every signed multiplier s covered
    by d when d p is at most the spacing q. The quotient cap p
    can be much larger than the actual last quotient. -/
theorem bsx_stride (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (small : BCrSmall Q e o G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ q p z n a s d m x y t,
      rc_count Q e o q → ¬ SameRow Q q o → rc_count Q e o p → Within Q e o b p →
      am_mul Q e o q p z → rc_count Q e o n → Within Q e o n z →
      BKAt Q e o G n q a → rc_count Q e o d → Box Q e o s d →
      am_mul Q e o d p m → Within Q e o m q →
      am_mul Q e o s a x → am_mul Q e o k x y → am_mul Q e o n n t → Box Q e o y t := by
  obtain ⟨b,hb,all⟩ := bsx_cap w data small hk nk
  refine ⟨b,hb,?_⟩
  intro q p z n a s d m x y t hq nq hp bp qp hn nz obs hd box dp mq sa kx nn
  obtain ⟨u,unit⟩ := (bk_at_data w (ba_ones w) hn).1 q hq nq
  obtain ⟨hu,r,qu,rt⟩ := ba_triangle w hq nq hn nn unit
  obtain ⟨v,ka,_⟩ := am_total w (cd_axis w hk) a
  obtain ⟨l,_,pu⟩ := cd_mul w hp hu
  obtain ⟨j,_,mu⟩ := cd_mul w (count_mul w hd hp dp) hu
  have jr := be_mono w hu mq (aq_comm w mu (cd_axis w hu)) (aq_comm w qu (cd_axis w hu))
  have cap := all q p z n a u v l hq nq hp bp qp hn nz obs unit ka pu
  exact be_extent w (within_trans w jr rt)
    (bq_box_mul w box cap (packet_commute w ka sa kx) (bhc_assoc w dp pu mu))

#print axioms bsx_cap
#print axioms bsx_stride
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
