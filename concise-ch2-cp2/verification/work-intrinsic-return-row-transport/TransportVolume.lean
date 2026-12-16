import TransportLift

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

def tv_push (Q : X → X → Prop) (e x y v d : X) :=
  ∃ b, ((Q e e ∧ SameRow Q b y) ∨
    (¬ Q e e ∧ ∃ z, Origin Q z ∧ IntrinsicSum Q y b z)) ∧ tf_return Q b x v d

theorem tv_iff (w : rw_marked Q e o f M D P) :
    tv_push Q e x y v d ↔ ∃ b, td_sign Q e o y b ∧ tf_return Q b x v d := by
  constructor
  · rintro ⟨b,h,t⟩
    refine ⟨b,?_,t⟩
    rcases h with h|⟨n,z,oz,yb⟩
    · exact .inl h
    exact .inr ⟨n,(ag_rows w am_refl am_refl ((am_is_zero w).mp oz)).mp yb⟩
  rintro ⟨b,h,t⟩
  refine ⟨b,?_,t⟩
  rcases h with h|⟨n,yb⟩
  · exact .inl h
  exact .inr ⟨n,o,ra_origin w,yb⟩

theorem tv_normal (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y a) (ea : IntrinsicSum Q e a q) (vz : rmv Q e o x y v z) :
    tv_push Q e x y v d ↔ am_mul Q e o q z d := by
  apply Iff.trans (tv_iff w)
  constructor
  · rintro ⟨b,h,t⟩
    exact (tf_normal w h xy ea vz).mp t
  intro h
  obtain ⟨b,g⟩ := td_sign_exists w y
  exact ⟨b,g,(tf_normal w g xy ea vz).mpr h⟩

theorem tv_total (w : rw_marked Q e o f M D P) (x y v : X) :
    ∃ z, tv_push Q e x y v z ∧ ∀ t, tv_push Q e x y v t → SameRow Q t z := by
  obtain ⟨a,xy,_⟩ := ap_total w x y
  obtain ⟨q,rq,ea,_⟩ := ah_sum w am_unit xy.1
  obtain ⟨i,vi⟩ := rmv_total w x y v
  obtain ⟨z,zi,uq⟩ := am_total w rq i
  exact ⟨z,(tv_normal w xy ea vi).mpr zi,fun _ h => uq _ ((tv_normal w xy ea vi).mp h)⟩

/-- Compare a pair of transported variations in a single reading. -/
theorem tv_volume (w : rw_marked Q e o f M D P) (p : ac_compact Q e o x y c) :
    rf_reproduce Q (tv_push Q e x y) v z ↔ am_mul Q e o c v z := by
  obtain ⟨a,h,q,d,s,qq,qd⟩ := p
  have rq := ad_axis w qq
  refine raq_stationary w (raq_link w) (am_closed w qd (am_closed w qq rq)) ?_ ?_
  · intro i
    obtain ⟨j,t,_⟩ := tv_total w x y i
    exact ⟨j,t⟩
  intro i j u t b l iu jt ij bl
  obtain ⟨g,ig⟩ := rmv_total w x y i
  obtain ⟨m,jm⟩ := rmv_total w x y j
  obtain ⟨k,bk,_⟩ := am_total w rq b
  obtain ⟨n,kn,_⟩ := am_total w rq k
  obtain ⟨p,np,_⟩ := am_total w rq n
  have gm := raq_factor w h s i j ig jm ij bk
  have um := wa_scale w gm ((tv_normal w h s ig).mp iu) kn
  have ut := raq_scale_two w um ((tv_normal w h s jm).mp jt) np
  exact wa_compat w ut am_refl am_refl (am_congr w
    (am_compose w qd (am_compose w qq bk kn) np) bl am_refl am_refl)

def tv_forward (Q : X → X → Prop) (e x y z : X) :=
  rf_reproduce Q (tv_push Q e x y) e z

def tv_backward (Q : X → X → Prop) (e x y z : X) :=
  ∃ t n, Origin Q n ∧ IntrinsicSum Q x t n ∧ rf_inverse Q (tv_push Q e t y) e z

theorem tv_compact (w : rw_marked Q e o f M D P) :
    tv_forward Q e x y z ↔ ac_compact Q e o x y z := by
  obtain ⟨a,p,_⟩ := (ac_total w x y).1
  have ra : Aligned Q e a := by
    obtain ⟨_,_,_,_,_,m,n⟩ := p
    exact am_closed w n (am_closed w m (ad_axis w m))
  constructor
  · intro r
    have az := (tv_volume w p).mp r
    exact (ac_move w am_refl am_refl (am_congr w (am_one_right w ra) az am_refl am_refl)).1 p
  intro g
  exact (tv_volume w p).mpr (am_move w (am_one_right w ra) am_refl am_refl (ac_compact_unique w p g))

theorem tv_inverse (w : rw_marked Q e o f M D P) (p : ac_compact Q e o x y a) :
    rf_inverse Q (tv_push Q e x y) e z ↔ ac_recip Q e o a z := by
  constructor
  · rintro (⟨oz,h⟩|h)
    · have az := (tv_volume w p).mp h
      have eq := am_congr w (am_one_right w (ad_axis w az)) az am_refl am_refl
      exact .inl ⟨am_trans eq ((am_is_zero w).mp oz),(am_is_zero w).mp oz⟩
    exact .inr ((tv_volume w p).mp h)
  rintro (⟨ao,zo⟩|h)
  · exact .inl ⟨(am_is_zero w).mpr zo,(tv_volume w p).mpr (.inl ⟨ao,zo⟩)⟩
  exact .inr ((tv_volume w p).mpr h)

theorem tv_partner (w : rw_marked Q e o f M D P) :
    tv_backward Q e x y z ↔ ac_partner Q e o x y z := by
  constructor
  · rintro ⟨t,n,on',xt,h⟩
    obtain ⟨a,p,_⟩ := (ac_total w t y).1
    have neg := (ag_rows w am_refl am_refl ((am_is_zero w).mp on')).mp xt
    exact (ac_dual_iff w neg p).mpr ((tv_inverse w p).mp h)
  intro h
  obtain ⟨t,xt,_⟩ := (an_group w).inverse x
  obtain ⟨a,p,_⟩ := (ac_total w t y).1
  exact ⟨t,o,ra_origin w,xt,(tv_inverse w p).mpr (ac_duality w xt p h)⟩

#print axioms tv_push
#print axioms tv_iff
#print axioms tv_normal
#print axioms tv_total
#print axioms tv_volume
#print axioms tv_forward
#print axioms tv_backward
#print axioms tv_compact
#print axioms tv_inverse
#print axioms tv_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
