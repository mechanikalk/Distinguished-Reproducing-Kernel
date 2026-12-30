import BGReturn
import BMLaw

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


/-- One anchor exchange suffices. The reference is free in the
    comparison, with both an attained and an excluded row exhibited. -/
def BMResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BGResult Q e o K L ∧ ∀ i, Turn Q e o i →
    ∃ n p q c j k W, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧ IntrinsicSum Q e i p ∧
      PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
      hs_cube Q e o n c ∧ BSDCubic Q e o K L i p n c ∧
      am_mul Q e o n n j ∧ am_mul Q e o q j k ∧ IntrinsicSum Q W n o ∧
      BJPoint Q e o c W o ∧ BJPoint Q e o c n j ∧
      (∃ y V r t m R, BGPair Q e o n c W k n j y V r t m R) ∧
      (∀ x U, BJPoint Q e o c x U → ¬ SameRow Q U o →
        ∃ y V r t m R, BGPair Q e o n c W k x U y V r t m R) ∧
      (∃ C, HVSequence Q e o i p C) ∧
      ∀ C, HVSequence Q e o i p C →
        BMLaw Q e o K L i p n q c W j k C ∧
        ∃ s, Aligned Q e s ∧ BSDOrderOne Q o C s ∧
          ∀ x U y V r t m R, BGPair Q e o n c W k x U y V r t m R →
            BMFit Q e o C s e n x y r t R ∧ ¬ ∃ v, BMFit Q e o C o e n x y r t v

theorem bm_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BMResult Q e o K L := by
  have old := bg_result w kc lc
  refine ⟨old,?_⟩
  intro i hi
  obtain ⟨n,p,q,c,j,k,W,two,prime,ei,hp,pn,en,cube,curve,nn,qj,Wn,_,_,_,_,_,_,
    anchor,_,last,_,one,_,_,_,_,existsC,graphs⟩ := old.2 i hi
  have pairs := fun x U => bg_anchor (x:=x) (U:=U) w kc lc hi hp pn two en curve nn qj Wn
  have live := ri_two_live w two
  refine ⟨n,p,q,c,j,k,W,two,prime,ei,hp,pn,en,cube,curve,nn,qj,Wn,anchor,last,
    pairs n j last (aq_live w nn live live),pairs,existsC,?_⟩
  intro C seq
  obtain ⟨s,qs,order,_⟩ := graphs C seq
  have rs := az_diff_axis w (an_sum_axis w am_unit (ad_axis w nn) en) (am_null w) qs
  refine ⟨bm_law (W:=W) (k:=k) w kc lc hi hp pn two en curve ei seq one,s,rs,order,?_⟩
  intro x U y V r t m R pair
  have fit := fun {s v} (axis : Aligned Q e s) => bm_fit (v:=v) w kc lc hi hp pn seq en
    axis am_unit (am_one_live w) (ad_axis w nn) live two curve pair
  refine ⟨(fit rs).mpr ⟨qs,am_refl⟩,?_⟩
  rintro ⟨v,zero⟩
  have qo := ((fit (v:=v) (am_null w)).mp zero).1
  exact (count_prime_three w two (an_swap w en)).2.1 ((rc_add_zero w am_refl).mp qo)

/-- The locked input. Record the result only after constructing it. -/
theorem bm_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BMResult Q e o K L ∧ hs_member K L (BMResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bm_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BMResult
#print axioms bm_result
#print axioms bm_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
