import BWnRoot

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

theorem bwn_budget_pair (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hb : rc_count Q e o b)
    (xa : Within Q e o x a) (yb : Within Q e o y b)
    (xy : am_mul Q e o x y u) (ab : am_mul Q e o a b v) : Within Q e o u v := by
  obtain ⟨z,_,xb⟩ := cd_mul w hx hb
  exact within_trans w (be_mono w hx yb xy xb)
    (be_mono w hb xa (aq_comm w xb (cd_axis w hb)) (aq_comm w ab (cd_axis w hb)))

theorem bwn_budget_floor (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (hx : rc_count Q e o x)
    (div : CountDivision Q e o i n q r) (ix : am_mul Q e o i x v)
    (vn : Within Q e o v n) : Within Q e o x q := by
  obtain ⟨hq,_,ri,u,iq,ur⟩ := div
  refine (bds_bound w (.inl hx) hq).resolve_left ?_
  intro qx
  obtain ⟨t,qt⟩ := (an_group w).reversible.toProbeSum.total q e
  obtain ⟨y,_,it⟩ := cd_mul w hi (rc_succ hq qt)
  have yi := ag_distrib w qt iq (am_one_right w (cd_axis w hi)) it
  exact read_no_back w ri (be_skip w (an_swap w yi) (an_swap w ur)
    (within_trans w (be_mono w hi (bcv_less w qx qt) it ix) vn))

theorem bwn_budget_initial (w : rw_marked Q e o f M D P)
    (root : BWnRoot Q e o n r) (nr : am_mul Q e o n r a)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (cost : BWnCost Q e o n i x) : Within Q e o x a := by
  obtain ⟨q,t,s,⟨hq,hs,_,v,iq,vs⟩,other,qt⟩ := cost
  have qn := within_trans w (be_mono w hq (be_pos w hi ni)
    (am_one_right w (cd_axis w hq)) (aq_comm w iq (cd_axis w hq))) ⟨s,hs,vs⟩
  exact bwn_budget_pair w hq root.1 qn (bwn_root_mono w other root qn) qt nr

/-- At any spacing at least four times as large, the quotient drops
    by a factor of four and its integer square root by a factor of two. -/
theorem bwn_budget_shrink (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (pp : am_mul Q e o p p m) (mp : am_mul Q e o m p l)
    (hj : rc_count Q e o j) (mj : am_mul Q e o m j b) (bi : Within Q e o b i)
    (left : BWnCost Q e o n j y) (right : BWnCost Q e o n i x)
    (lx : am_mul Q e o l x z) : Within Q e o z y := by
  obtain ⟨a,s,d,div,root,as'⟩ := left
  obtain ⟨q,r,t,⟨hq,ht,_,v,iq,vt⟩,⟨hr,⟨u,rr,uq⟩,_⟩,qr⟩ := right
  have hm := count_mul w hp hp pp
  obtain ⟨c,hc,mq⟩ := cd_mul w hm hq
  obtain ⟨g,_,pr⟩ := cd_mul w hp hr
  obtain ⟨h,_,gg⟩ := cd_mul w (count_mul w hp hr pr) (count_mul w hp hr pr)
  obtain ⟨k,_,bq⟩ := cd_mul w (count_mul w hm hj mj) hq
  have kv := be_mono w hq bi (aq_comm w bq (cd_axis w hq)) (aq_comm w iq (cd_axis w hq))
  have ca := bwn_budget_floor w hj hc div
    (bhc_assoc w (aq_comm w mj (cd_axis w hj)) mq bq) (within_trans w kv ⟨t,ht,vt⟩)
  have gs := root.2.2 g h (count_mul w hp hr pr) gg
    (within_trans w (be_mono w hm uq (aq_quad w pr pr pp rr gg) mq) ca)
  exact bwn_budget_pair w hc root.1 ca gs (aq_quad w mp qr mq pr lx) as'

#print axioms bwn_budget_pair
#print axioms bwn_budget_floor
#print axioms bwn_budget_initial
#print axioms bwn_budget_shrink
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
