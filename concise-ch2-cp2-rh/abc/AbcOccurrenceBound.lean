import AbcOccurrenceData
import AbcOccurrenceLift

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

/-- Test the actual contributions to n, with no radical in this test.
    The coefficient is chosen before the pair and all products. -/
def AbcOccurrenceBound (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧ ∀ a b c t n,
      rc_count Q e o a → rc_count Q e o b → (¬ SameRow Q a o) → (¬ SameRow Q b o) →
      CountCoprime Q e o a b → IntrinsicSum Q a b c → am_mul Q e o a b t →
      am_mul Q e o t c n →
      ∃ g x y z v, AbcOccurrenceMotion Q e o n g ∧ (¬ SameRow Q g o) ∧
        rpow_at Q e o g k x ∧ rpow_at Q e o t k y ∧
        am_mul Q e o c y z ∧ am_mul Q e o H z v ∧ Within Q e o x v

/-- A small positive motion at exponent k+1 suffices at k because
    every such motion is divisible by the repeated part. -/
theorem abc_occurrence_backward (w : rw_marked Q e o f M D P)
    (bound : AbcOccurrenceBound Q e o) : AbcUniform Q e o := by
  intro k hk _
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  have hl := rc_succ hk kl
  obtain ⟨H,hH,nH,all⟩ := bound l hl (roc_live w hk kl)
  refine ⟨H,hH,nH,?_⟩
  rintro a b c n r x y z point ⟨ck,⟨L,kL,rL⟩,Hy⟩
  obtain ⟨hc,_,hn,nn,_⟩ := abc_positive w point
  have parts := point
  obtain ⟨ha,hb,na,nb,cop,sum,⟨t,ab,tc⟩,rad⟩ := parts
  obtain ⟨g,A,B,C,V,move,ng,gl,tl,cB,HC,AV⟩ := all a b c t n ha hb na nb cop sum ab tc
  obtain ⟨u,hu,nu,ru,_⟩ := abc_repeat w hn nn rad
  obtain ⟨i,ul,_⟩ := abc_power w hu nu hl
  obtain ⟨v,_,Hc⟩ := cd_mul w hH hc
  have rl := rpow_move w rL am_refl ((an_group w).single kL kl) am_refl
  have ug := divisor_within w hu ng (abc_occurrence_forced w rad hu ru move)
  exact (abc_occurrence_lift w point ab tc hu ru kl hH Hc ck rl Hy ul tl
    (am_compose w Hc cB HC)).mpr (within_trans w (abc_power_mono w hu move.1 ug ul gl) AV)

#print axioms AbcOccurrenceBound
#print axioms abc_occurrence_backward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
