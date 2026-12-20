import AbcSpanUniform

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

/-- The powers in the dilated interval are always available at
    m = d^d c^l with allowance m. The last clause concerns the
    separate test using one fixed factor per distinct prime. -/
def AbcSpacingLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (AbcUniform Q e o ↔ AbcSpanAll Q e o) ∧
  ∀ k, rc_count Q e o k →
    ∃ l d, IntrinsicSum Q k e l ∧ IntrinsicSum Q l e d ∧
      (∀ a b c n r, AbcPoint Q e o a b c n r →
        (AbcPowerSpan Q e o a b c l r → AbcPowerRoom Q e o a b c k l r) ∧
        (AbcPowerRoom Q e o a b c k l r → AbcEstimate Q e o c r k e) ∧
        ∃ u v m x y z, rpow_at Q e o l l u ∧ rpow_at Q e o c k v ∧
          am_mul Q e o u v m ∧ rc_count Q e o m ∧ (¬ SameRow Q m o) ∧
          am_mul Q e o m a x ∧ am_mul Q e o m b y ∧ am_mul Q e o m c z ∧
          AbcPowerSpan Q e o x y z l m) ∧
      ∀ F, rc_count Q e o F → (¬ SameRow Q F o) →
        ∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧
          ∀ a b c n r, AbcPoint Q e o a b c n r →
            AbcSpanTest Q e o a b c r l d F → AbcEstimate Q e o c r k H

theorem abc_spacing_laws (w : rw_marked Q e o f M D P) : AbcSpacingLaws Q e o := by
  refine ⟨abc_span_iff w,?_⟩
  intro k hk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,kl⟩ := plus k e
  obtain ⟨d,ld⟩ := plus l e
  have hl := rc_succ hk kl
  refine ⟨l,d,kl,ld,?_,fun _ => abc_span_uniform w hk kl ld⟩
  intro a b c n r point
  obtain ⟨hc,nc,_,_,hr,_⟩ := abc_positive w point
  refine ⟨abc_span_unscaled w hk kl hr,?_,?_⟩
  · rintro room X' Y Z ⟨ck,⟨L,kL,rL⟩,eY⟩
    have rl := rpow_move w rL am_refl ((an_group w).single kL kl)
      (am_congr w (show am_mul Q e o e Y Y from am_one_left) eY am_refl am_refl)
    exact abc_span_room w point hk kl hr room ck rl
  obtain ⟨u,ll,hu,nu,_⟩ := abc_power w hl (roc_live w hk kl) hl
  obtain ⟨v,ck,hv,nv,_⟩ := abc_power w hc nc hk
  obtain ⟨m,hm,uv⟩ := cd_mul w hu hv
  obtain ⟨x,_,ma⟩ := cd_mul w hm point.1
  obtain ⟨y,_,mb⟩ := cd_mul w hm point.2.1
  obtain ⟨z,_,mc⟩ := cd_mul w hm hc
  exact ⟨u,v,m,x,y,z,ll,ck,uv,hm,aq_live w uv nu nv,ma,mb,mc,
    abc_span_source w point.1 point.2.2.1 point.2.1 point.2.2.2.2.2.1 hk kl ll ck uv ma mb mc⟩

#print axioms AbcSpacingLaws
#print axioms abc_spacing_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
