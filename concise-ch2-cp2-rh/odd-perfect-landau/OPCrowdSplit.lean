import OPCrowdRows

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

variable {S A B : X → Prop}

/-- Split a finite family by any two alternatives supplied at
    each mark. No choice of representatives outside the family
    is needed, and each row is counted on just one side. -/
theorem op_crowd_split (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o S i u) (pick : ∀ r, S r → A r ∨ B r) :
    ∃ R T j k x y, IntrinsicSum Q j k i ∧ OPRowProduct Q e o R j x ∧
      OPRowProduct Q e o T k y ∧ (∀ r, R r → S r ∧ A r) ∧ (∀ r, T r → S r ∧ B r) := by
  refine op_row_induct prod (fun U i _ => (∀ r, U r → A r ∨ B r) →
    ∃ R T j k x y, IntrinsicSum Q j k i ∧ OPRowProduct Q e o R j x ∧
      OPRowProduct Q e o T k y ∧ (∀ r, R r → U r ∧ A r) ∧ (∀ r, T r → U r ∧ B r))
    ?_ ?_ pick
  · intro U i _ empty io _ _
    have blank : OPRowProduct Q e o U o e := fun R start _ => start _ _ _ empty am_refl am_refl
    exact ⟨U,U,o,o,e,e,(rc_add_zero w am_refl).mpr (am_rev io),blank,blank,
      fun r hit => (empty r hit).elim,fun r hit => (empty r hit).elim⟩
  intro U V a i l v z hit ha drop _ ih il _ pick
  obtain ⟨R,T,j,k,x,y,jk,first,second,left,right⟩ :=
    ih (fun r vr => pick r ((drop r).mp vr).1)
  rcases pick a hit with ca|cb
  · obtain ⟨m,jm⟩ := (an_group w).reversible.toProbeSum.total j e
    obtain ⟨s,_,ax⟩ := cd_mul w ha (op_row_counts w first).2
    obtain ⟨R',part,sub⟩ := op_crowd_insert (A := fun r => U r ∧ A r) first ha ⟨hit,ca⟩
      (fun r hr => ⟨⟨((drop r).mp (left r hr).1).1,(left r hr).2⟩,
        ((drop r).mp (left r hr).1).2⟩) jm ax
    exact ⟨R',T,m,k,s,y,an_swap w ((rc_add_step w jm (an_swap w jk)).mpr il),part,second,sub,
      fun r hr => ⟨((drop r).mp (right r hr).1).1,(right r hr).2⟩⟩
  obtain ⟨m,km⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨s,_,ay⟩ := cd_mul w ha (op_row_counts w second).2
  obtain ⟨T',part,sub⟩ := op_crowd_insert (A := fun r => U r ∧ B r) second ha ⟨hit,cb⟩
    (fun r hr => ⟨⟨((drop r).mp (right r hr).1).1,(right r hr).2⟩,
      ((drop r).mp (right r hr).1).2⟩) km ay
  exact ⟨R,T',j,m,x,s,(rc_add_step w km jk).mpr il,first,part,
    fun r hr => ⟨((drop r).mp (left r hr).1).1,(left r hr).2⟩,sub⟩

#print axioms op_crowd_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
