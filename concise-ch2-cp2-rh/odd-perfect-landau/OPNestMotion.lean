import OPNestAlmost

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop}

/-- With the witnesses already fixed, reading the original column
    and meeting the two face tests are different conditions. -/
theorem op_nest_motion (w : rw_marked Q e o f M D P)
    (kr : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lr : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (hi : Turn Q e o i) :
    ∀ d b h v (S : X → Prop), IntrinsicSum Q e e d →
      OPRowProduct Q e o S h v → (∀ p, S p → ∃ q, OPNestRead Q e o d b p q) →
      (∀ p, S p → ∃ x n, rc_count Q e o x ∧ Smaller Q e o b x ∧ CountDvd Q e o d x ∧
        OPFirstRow Q e o i x p ∧ OPColumnReturn Q e i x n ∧ ¬ SameRow Q n o) ∧
      (OPNestAvoid Q e o d b S h ↔ ∃ p x A B, S p ∧ rc_count Q e o x ∧ Smaller Q e o b x ∧
        CountDvd Q e o d x ∧ OPFirstRow Q e o i x p ∧ pmv_pair Q A B ∧ A e p ∧
        OPCompactMark Q K x p A ∧ OPPartnerMark Q e o L x A) := by
  intro d b h v S two prod pick
  constructor
  · intro p sp
    obtain ⟨q,hp,hq,x,a,n,hx,bx,dx,xp,xx,ae,pq⟩ := pick p sp
    exact ⟨x,n,hx,bx,dx,(op_first_row_test w hi two hx dx xx ae).mpr ⟨hp,xp,q,hq,pq⟩,
      (op_column_return w hi hx xx ae n).mpr am_refl,roc_live w (count_mul w hx hx xx) ae⟩
  constructor
  · intro avoid
    obtain ⟨p,sp,hp,one,x,a,n,hx,bx,dx,xp,xx,ae,pe⟩ := (op_nest_unit w two prod pick).mp avoid
    have first := (op_first_row_test w hi two hx dx xx ae).mpr ⟨hp,xp,e,one,pe⟩
    obtain ⟨A,B,pair,ep,_⟩ := id first
    have np := am_congr w pe (am_one_right w (cd_axis w hp.1)) am_refl am_refl
    have ret := (op_column_return w hi hx xx ae p).mpr np
    obtain ⟨cm,pm⟩ := op_dual_test w kr lr hi x p A B hx hp.1 pair ep
    exact ⟨p,x,A,B,sp,hx,bx,dx,first,pair,ep,cm.mpr ret,pm.mpr ret⟩
  rintro ⟨p,x,A,B,sp,hx,bx,dx,first,pair,ep,cm,_⟩
  obtain ⟨a,_,xx⟩ := cd_mul w hx hx
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  obtain ⟨hp,xp,_⟩ := (op_first_row_test w hi two hx dx xx ae).mp first
  have ret := (op_dual_test w kr lr hi x p A B hx hp.1 pair ep).1.mp cm
  have np := (op_column_return w hi hx xx ae p).mp ret
  exact (op_nest_unit w two prod pick).mpr ⟨p,sp,hp,count_one w,x,a,n,hx,bx,dx,xp,xx,ae,
    am_move w (am_one_right w (cd_axis w hp.1)) am_refl am_refl (am_rev np)⟩

#print axioms op_nest_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
