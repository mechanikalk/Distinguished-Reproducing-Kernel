import BranchNormalize

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {i i' x' a' : X}

/-- Compare two entire evaluations, allowing all representatives to vary.
    A change of quarter turn matters exactly on the exceptional inputs. -/
theorem branch_direction (w : rw_marked Q e o f M D P)
    (live : ¬ SameRow Q x o) (eq : SameRow Q x x')
    (left : (∃ b r y, ap_value Q e o x x b ∧ ro_positive Q e o r ∧ am_mul Q e o r r b ∧
      IntrinsicSum Q x r y ∧
      ((SameRow Q y o ∧ ∃ s, ro_positive Q e o s ∧ am_mul Q e o s s r ∧ am_mul Q e o i s a) ∨
       (¬ SameRow Q y o ∧ ∃ z p d, am_star Q e o y z ∧ IntrinsicSum Q y z p ∧
         ro_positive Q e o d ∧ am_mul Q e o d d p ∧ am_mul Q e o a d y))))
    (right : (∃ b r y, ap_value Q e o x' x' b ∧ ro_positive Q e o r ∧ am_mul Q e o r r b ∧
      IntrinsicSum Q x' r y ∧
      ((SameRow Q y o ∧ ∃ s, ro_positive Q e o s ∧ am_mul Q e o s s r ∧ am_mul Q e o i' s a') ∨
       (¬ SameRow Q y o ∧ ∃ z p d, am_star Q e o y z ∧ IntrinsicSum Q y z p ∧
         ro_positive Q e o d ∧ am_mul Q e o d d p ∧ am_mul Q e o a' d y)))) :
    SameRow Q a a' ↔ SameRow Q i i' ∨ (am_star Q e o x x → ro_real_square Q e o x) := by
  obtain ⟨b,r,y,xx,hr,rr,xr,first⟩ := left
  obtain ⟨c,s,u,xx',hs,ss,xs,second⟩ := right
  have bc := ap_unique w (ap_compat w xx eq eq am_refl) xx'
  have rs := branch_positive_eq w hr hs rr ss bc
  have yu := (an_group w).single ((ag_rows w eq rs am_refl).mp xr) xs
  have reg := branch_regular w live xx hr rr xr
  rcases first with ⟨yo,t,ht,tt,it⟩|⟨ny,z,p,d,yz,tr,hd,dd,ad⟩
  · rcases second with ⟨_,v,hv,vv,iv⟩|⟨nu,_⟩
    · have tv := branch_positive_eq w ht hv tt vv rs
      have at' := aq_comm w it (ad_axis w tt)
      have av := am_move w (aq_comm w iv (ad_axis w vv)) (am_rev tv) am_refl am_refl
      have test := am_cancel w ht.2 at' av
      refine ⟨fun h => .inl (test.mpr h),?_⟩
      rintro (same|good)
      · exact test.mp same
      exact (reg.mpr good yo).elim
    exact (nu (am_trans (am_rev yu) yo)).elim
  rcases second with ⟨uo,_⟩|⟨_,v,q,k,uv,tr',hk,kk,ak⟩
  · exact (ny (am_trans yu uo)).elim
  have zv := am_star_congr w yz uv yu
  have pq := (an_group w).single ((ag_rows w yu zv am_refl).mp tr) tr'
  have dk := branch_positive_eq w hd hk dd kk pq
  have at' := aq_comm w ad (ad_axis w dd)
  have av := am_move w (aq_comm w ak (ad_axis w kk)) (am_rev dk) am_refl am_refl
  exact ⟨fun _ => .inr (reg.mp ny),fun _ => (am_cancel w hd.2 at' av).mpr yu⟩

/-- At the opposite unit the normalization reproduces the quarter turn
    itself, so the comparison actually detects changes of orientation. -/
theorem branch_turn_normal (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ai : Aligned Q e i) :
    (∃ b r y, ap_value Q e o n n b ∧ ro_positive Q e o r ∧ am_mul Q e o r r b ∧
      IntrinsicSum Q n r y ∧
      ((SameRow Q y o ∧ ∃ s, ro_positive Q e o s ∧ am_mul Q e o s s r ∧ am_mul Q e o i s i) ∨
       (¬ SameRow Q y o ∧ ∃ z p d, am_star Q e o y z ∧ IntrinsicSum Q y z p ∧
         ro_positive Q e o d ∧ am_mul Q e o d d p ∧ am_mul Q e o i d y))) := by
  obtain ⟨u,ne⟩ := (an_group w).reversible.toProbeSum.total n e
  have no := (ag_rows w am_refl am_refl ((an_group w).comm ne en)).mp ne
  have nn := (an_left w en).mpr no
  have axis := (an_axis w en).1
  have diag := aq_norm w (ap_scalar w am_unit) (am_one_right w axis)
    (an_self w en) nn am_one_left
  exact ⟨e,e,o,diag,ro_unit w,am_one_left,no,
    .inl ⟨am_refl,e,ro_unit w,am_one_left,am_one_right w ai⟩⟩

#print axioms branch_direction
#print axioms branch_turn_normal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
