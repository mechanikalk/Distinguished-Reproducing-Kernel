import OPFocusMany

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


/-- In particular the supplying prime cannot have predecessor
    a power of two. The witness includes the odd prime in that
    predecessor and the actual full power supplying p. -/
theorem op_focus_cube {K : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hK : rc_count Q e o K) :
    ∃ L, rc_count Q e o L ∧ ∀ n c s p a y x, DivisorRead Q e o n c s →
      (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o L n →
      CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
      am_mul Q e o p a y → am_mul Q e o K y x → Within Q e o n x →
      ∃ r k A i b m g h, CountPrime Q e o r ∧ rpow_at Q e o r k A ∧
        am_mul Q e o A m n ∧ (¬ CountDvd Q e o r m) ∧ DivisorRead Q e o A i b ∧
        CountDvd Q e o p b ∧ IntrinsicSum Q g e r ∧ CountPrime Q e o h ∧
        (¬ CountDvd Q e o d h) ∧ CountDvd Q e o h g ∧ ∀ j, ¬ rpow_at Q e o d j g := by
  obtain ⟨L,_,_,_,hL,_,_,he,all⟩ :=
    op_focus_many w two three four hK (rc_null (show SameRow Q o o from am_refl))
  refine ⟨L,hL,?_⟩
  intro n c s p a y x read odd perfect high hp pn pp pa ky nx
  obtain ⟨m,_,_,_,_,_,hm,pm,pfree,_,_,_,_,_,focus⟩ :=
    all n c s p a y x read odd perfect high hp pn pp pa ky nx
  obtain ⟨r,k,A,i,b,u,_,_,j,_,_,_,C,_,_,_,hr,rm,pow,power,au,free,base,hj,pj,
    _,_,_,_,_,_,_,_,_,_,_,_,rows,_⟩ := focus
  obtain ⟨g,_,ge⟩ := (rc_cases hr.1).resolve_left hr.2.1
  obtain ⟨h,hh,oh,hg,none⟩ := op_focus_predecessor w two (roc_live w (rc_null am_refl) he) rows ge
  have hu := (count_read_counts w base.2).1
  obtain ⟨v,_,up⟩ := cd_mul w hu hp.1
  have av := op_reassociate w au up (aq_comm w pm (cd_axis w hm))
  have rp : ¬ CountDvd Q e o r p := by
    rintro ⟨q,hq,rq⟩
    have eq := (hp.2.2.2 r q hr.1 hq rq).resolve_left hr.2.2.1
    exact pfree (cd_move w rm (am_congr w (am_one_right w (cd_axis w hr.1)) rq am_refl
      (am_rev eq)) am_refl)
  exact ⟨r,k,A,i,b,v,g,h,hr,pow,av,fun rv => (count_euclid w hr hu hp.1 up rv).elim free rp,
    power,⟨j,hj,pj⟩,ge,hh,oh,hg,none⟩

#print axioms op_focus_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
