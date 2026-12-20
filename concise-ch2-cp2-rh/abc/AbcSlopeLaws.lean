import AbcSlopeActual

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

/-- The three counts use the same divisibility comparisons and
    coprime sum. The last count has neither a height cutoff nor a
    parameter depending on any of the three remaining factors. -/
def AbcSlopeLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ x y z Y, rc_count Q e o x → rc_count Q e o y → rc_count Q e o z → rc_count Q e o Y →
    ∃ p q L, am_mul Q e o x y p ∧ am_mul Q e o p z q ∧ am_mul Q e o Y Y L ∧
      ∀ W, rc_count Q e o W → (¬ SameRow Q W o) →
        ∃ H, am_mul Q e o W q H ∧
          (Within Q e o L H → AbcAtMost Q e o W (AbcSlopeBox Q e o Y x y z))) ∧
  (∀ x y z B, rc_count Q e o x → rc_count Q e o y → rc_count Q e o z →
    (¬ SameRow Q z o) → rc_count Q e o B → Smaller Q e o e B →
      ∃ d, AbcDigits Q e o B z d ∧ AbcAtMost Q e o d (AbcSlopeLinear Q e o B x y z)) ∧
  ∀ k, rc_count Q e o k → ∃ l, IntrinsicSum Q k e l ∧
    (∀ a b c n r u v, AbcPoint Q e o a b c n r →
      rpow_at Q e o r l u → rpow_at Q e o c k v → Smaller Q e o u v →
      ∃ x y z, AbcSlopeException Q e o k l x y z a b c ∧
        ∀ i j d, AbcSlopeException Q e o k l i j d a b c →
          SameRow Q x i ∧ SameRow Q y j ∧ SameRow Q z d) ∧
    ∀ x y z, AbcAtMost Q e o k (AbcSlopeException Q e o k l x y z)

theorem abc_slope_laws (w : rw_marked Q e o f M D P) : AbcSlopeLaws Q e o := by
  refine ⟨?_,fun _ _ _ _ => abc_slope_linear w,?_⟩
  · intro x y z Y hx hy hz hY
    obtain ⟨p,hp,xy⟩ := cd_mul w hx hy
    obtain ⟨q,hq,pz⟩ := cd_mul w hp hz
    obtain ⟨L,_,YY⟩ := cd_mul w hY hY
    refine ⟨p,q,L,xy,pz,YY,?_⟩
    intro W hW nW
    obtain ⟨H,_,Wq⟩ := cd_mul w hW hq
    exact ⟨H,Wq,abc_slope_box w hx hy hz xy pz hY hW nW YY Wq⟩
  intro k hk
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  exact ⟨l,kl,fun _ _ _ _ _ _ _ => abc_slope_cover w,fun _ _ _ => abc_slope_exceptions w hk kl⟩

#print axioms AbcSlopeLaws
#print axioms abc_slope_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
