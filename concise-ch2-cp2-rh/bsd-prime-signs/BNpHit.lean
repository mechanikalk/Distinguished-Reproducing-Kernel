import BNpParts
import BNpPower
import BNpBox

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

/-- Clearing both factors multiplies the original cleared term by
    exactly one more copy of l. The prime power reverses its sign. -/
theorem bnp_pair (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m)
    (hq : rc_count Q e o q) (hl : rc_count Q e o l) (ha : rc_count Q e o a)
    (hz : rc_count Q e o z) (dm : am_mul Q e o d m n) (nq : am_mul Q e o n q l)
    (mq : am_mul Q e o m q r) (dq : am_mul Q e o d q k)
    (yz : am_mul Q e o y z x) (ya : IntrinsicSum Q y a o)
    (ra : am_mul Q e o r a u) (kz : am_mul Q e o k z v)
    (qx : am_mul Q e o q x s) (ls : am_mul Q e o l s b) :
    ∃ c, am_mul Q e o u v c ∧ IntrinsicSum Q b c o := by
  obtain ⟨i,hi,lq⟩ := cd_mul w hl hq
  obtain ⟨j,hj,az⟩ := cd_mul w ha hz
  obtain ⟨c,_,ij⟩ := cd_mul w hi hj
  have dr := bhc_assoc w dm mq nq
  have rk := bhc_assoc w (aq_comm w dr (cd_axis w (count_mul w hm hq mq))) dq lq
  have xj := ad_right w (an_group w) ya yz az am_zero_left
  exact ⟨c,aq_quad w rk az ra kz ij,ag_distrib w xj (am_compose w lq qx ls) ij
    (am_zero_right w (cd_axis w hi))⟩

/-- For each negative entry use one actual rectangular cell. There
    is no selection of a preferred prime or counting of factorizations. -/
theorem bnp_hit (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (fac : BBFactors Q e o F)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hl : rc_count Q e o l) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (slice : BSpSlice Q e o (BSpRough Q e o t F) l n s)
    (part : BNpPart Q e o (BSpRough Q e o t F) l n u)
    (pass : BDsPass Q e o (BNpPart Q e o (BSpRough Q e o t F) l)
      (BNpPart Q e o (BNpFlip Q o (BNpOnly Q e o (BSpRough Q e o t F))) l) n v)
    (ls : am_mul Q e o l s b) (lu : am_mul Q e o l u p) :
    ∃ c, Within Q e o c v ∧ IntrinsicSum Q b c p := by
  have src := bsp_rough_data w data ht nt
  have pos := bnp_part w src hl
  have cost := bnp_part w (bnp_flip w (bnp_only w src)) hl
  obtain ⟨q,x,hq,nq,nx,qx⟩ := slice
  have ho : rc_count Q e o o := rc_null am_refl
  rcases bsp_compare w ho (src.2.1 _ _ hn nn nx) with ⟨a,ha,oa⟩|neg
  · have su := pos.2.2 n n s u hn nn am_refl
      (.inr ⟨q,x,hq,nq,nx,.inl ⟨count_add w ho ha oa,qx⟩⟩) part
    have hv := bnp_box_count w pos cost (fun _ _ _ _ => bnp_count w)
      (fun _ _ _ _ => bnp_count w) hn nn pass
    exact ⟨o,⟨v,hv,((an_group w).reversible.toProbeSum.zero (ra_origin w) v).1⟩,
      (rc_add_zero w am_refl).mpr (am_congr w ls lu am_refl su)⟩
  have uo := pos.2.2 n n u o hn nn am_refl part
    (.inr ⟨q,x,hq,nq,nx,.inr ⟨neg,am_refl⟩⟩)
  obtain ⟨d,m,y,z,hd,_,hm,_,dm,pow,dy,⟨a,ha,_,ya⟩,mz,hz,yz⟩ :=
    bnp_exact w data one fac ht nt hn nn nx neg
  obtain ⟨r,hr,mq⟩ := cd_mul w hm hq
  obtain ⟨k,hk,dq⟩ := cd_mul w hd hq
  obtain ⟨i,_,ra⟩ := cd_mul w hr ha
  obtain ⟨j,_,kz⟩ := cd_mul w hk hz
  obtain ⟨c,ij,bc⟩ := bnp_pair w hm hq hl ha hz dm nq mq dq yz ya ra kz qx ls
  have dr := bhc_assoc w dm mq nq
  have mk := bhc_assoc w (aq_comm w dm (cd_axis w hm)) dq nq
  refine ⟨c,bnp_box_hit w pos cost (fun _ _ _ _ => bnp_count w)
    (fun _ _ _ _ => bnp_count w) hn nn pass hd hm dm ?_ ?_ ij,
    (ag_rows w am_refl am_refl ((am_zero w lu).mpr (.inr uo))).mpr bc⟩
  · exact .inr ⟨r,a,hr,dr,⟨y,.inl ⟨pow,dy⟩,ya⟩,.inl ⟨ha,ra⟩⟩
  exact .inr ⟨k,z,hk,mk,mz,.inl ⟨hz,kz⟩⟩

#print axioms bnp_pair
#print axioms bnp_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
