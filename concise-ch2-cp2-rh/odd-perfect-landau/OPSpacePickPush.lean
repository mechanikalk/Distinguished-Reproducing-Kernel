import OPSpacePickSize

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

variable {S R : X → Prop} {A : X → X → Prop}

/-- A positive row count supplies a counted pivot and its
    complement. The complement removes the whole pivot row. -/
theorem op_space_pick_head (prod : OPRowProduct Q e o S n u) (nn : ¬ SameRow Q n o) :
    ∃ (p : X) (C : X → Prop) (m v : X), S p ∧ rc_count Q e o p ∧ (∀ q, C q ↔ S q ∧ ¬ SameRow Q q p) ∧
      OPRowProduct Q e o C m v ∧ IntrinsicSum Q m e n := by
  refine op_row_induct prod (fun B n _ => (¬ SameRow Q n o) →
    ∃ (p : X) (C : X → Prop) (m v : X), B p ∧ rc_count Q e o p ∧ (∀ q, C q ↔ B q ∧ ¬ SameRow Q q p) ∧
      OPRowProduct Q e o C m v ∧ IntrinsicSum Q m e n) ?_ ?_ nn
  · exact fun _ _ _ _ no _ nn => (nn no).elim
  exact fun _ C p m _ v _ hit hp drop rest _ mn _ _ => ⟨p,C,m,v,hit,hp,drop,rest,mn⟩

/-- Add the pivot to an independent family away from its neighbors.
    Each representative retained in the pivot row must pass the same
    comparison against the selected family. -/
theorem op_space_pick_push (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (sp : S p) (ie : IntrinsicSum Q i e h)
    (rows : OPRowProduct Q e o R i u)
    (keep : ∀ q, R q → S q ∧ (¬ SameRow Q q p) ∧ ¬ ∃ c, A p c ∧ A q c)
    (free : ∀ q r c, R q → R r → (¬ SameRow Q q r) → A q c → ¬ A r c) :
    ∃ B v, OPRowProduct Q e o B h v ∧ (∀ q, B q → S q) ∧
      ∀ q r c, B q → B r → (¬ SameRow Q q r) → A q c → ¬ A r c := by
  let B : X → Prop := fun s => R s ∨ (SameRow Q s p ∧ S s ∧
    ∀ r c, R r → A s c → ¬ A r c)
  have hit : B p := .inr ⟨am_refl,sp,fun r c rr pc rc => (keep r rr).2.2 ⟨c,pc,rc⟩⟩
  have drop : ∀ q, R q ↔ B q ∧ ¬ SameRow Q q p := by
    intro q
    refine ⟨fun rq => ⟨.inl rq,(keep q rq).2.1⟩,?_⟩
    rintro ⟨rq|⟨qp,_⟩,diff⟩
    · exact rq
    exact (diff qp).elim
  obtain ⟨v,_,pu⟩ := cd_mul w hp (op_row_counts w rows).2
  refine ⟨B,v,op_row_push hp hit drop rows ie pu,
    fun q bq => bq.elim (fun rq => (keep q rq).1) (fun new => new.2.1),?_⟩
  intro q r c bq br diff qc rc
  rcases bq with rq|⟨qp,_,left⟩
  · rcases br with rr|⟨_,_,right⟩
    · exact free q r c rq rr diff qc rc
    exact right q c rq rc qc
  rcases br with rr|⟨rp,_⟩
  · exact left r c rr qc rc
  exact diff (am_trans qp (am_rev rp))

#print axioms op_space_pick_head
#print axioms op_space_pick_push
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
