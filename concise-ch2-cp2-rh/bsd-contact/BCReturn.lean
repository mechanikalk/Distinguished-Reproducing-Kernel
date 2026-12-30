import BCRecover
import BCSix
import BPReturn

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


/-- Compare the same trace and the same member. Supply both an actual
    failure of sufficiency for the first square test and arbitrarily many successes of
    the second. The source criterion is also stated before point incidence. -/
def BCResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BPResult Q e o K L ∧
  ∀ i, Turn Q e o i → ∃ n p q c j,
    IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧ IntrinsicSum Q e i p ∧
    PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
    hs_cube Q e o n c ∧ BSDCubic Q e o K L i p n c ∧ am_mul Q e o n n j ∧
    (∀ z b t T, ZRational Q e o z → IntrinsicSum Q e b z → IntrinsicSum Q z n t →
      BPTrace Q e o K L i p z T → (BPFromContact Q e o c z ↔
        (¬ SameRow Q t o ∧ BPSquare Q e o t) ∧ BCSecond Q e o b T)) ∧
    (∀ z y b T, ZRational Q e o z → ZRational Q e o y → FibrePoint Q e o c z y →
      IntrinsicSum Q e b z → BPTrace Q e o K L i p z T →
      (BPFromContact Q e o c z ↔ BCSecond Q e o b T)) ∧
    ZRational Q e o n ∧ ZRational Q e o j ∧ FibrePoint Q e o c n j ∧
    BPTrace Q e o K L i p n j ∧ BPSquare Q e o j ∧ ¬ BCSecond Q e o e j ∧
    ¬ BPFromContact Q e o c n ∧
    ∀ (I : X → Prop) (H : (X → X → Prop) → X → Prop), IndexSum Q o I H →
      (∀ x, I x → ZRational Q e o x) →
      ∃ z y b T, BPVisit Q e o n q c z y ∧ ZRational Q e o z ∧ ZRational Q e o y ∧
        FibrePoint Q e o c z y ∧ BPFromContact Q e o c z ∧
        IntrinsicSum Q e b z ∧ BPTrace Q e o K L i p z T ∧ BCSecond Q e o b T ∧
        ∀ u, I u → ¬ SameRow Q z u ∧ ¬ SameRow Q T u

theorem bc_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BCResult Q e o K L := by
  have base := bp_result w kc lc
  refine ⟨base,?_⟩
  intro i hi
  obtain ⟨n,p,q,c,j,k,_,two,prime,ei,hp,pn,en,cube,curve,_,nn,qj,_,_,_,npt,_,_,inf,_⟩ :=
    base.2 i hi
  have rn := zr_whole w (.inl prime.1)
  have rj := zr_mul w rn rn nn
  have add := an_swap w (az_rotate w two en ((ri_double w two).mp nn))
  have read : BPTrace Q e o K L i p n j :=
    ⟨e,two,(hj_trace w kc lc hi hp pn am_one_left en).mpr add⟩
  have fail : ¬ BCSecond Q e o e j := by
    rintro ⟨B,s,S,rB,BB,eb,ss,a,ra,aa⟩
    exact bc_unit_test w two en nn rB BB eb ss ra aa
  refine ⟨n,p,q,c,j,two,prime,ei,hp,pn,en,cube,curve,nn,
    fun _ _ _ _ => bc_raw w kc lc hi hp pn two en curve nn qj,
    fun _ _ _ _ => bc_iff w kc lc hi hp pn two en curve nn qj,
    rn,rj,npt,read,⟨n,rn,nn⟩,fail,
    fun source => fail ((bc_iff w kc lc hi hp pn two en curve nn qj rn rj npt two read).mp source),?_⟩
  intro I H sum rat
  obtain ⟨z,y,T,visit,rz,ry,pt,src,tr,_,_,_,miss⟩ := inf.2 I H sum rat
  obtain ⟨b,eb⟩ := (an_group w).reversible.onto e z
  exact ⟨z,y,b,T,visit,rz,ry,pt,src,eb,tr,
    (bc_iff w kc lc hi hp pn two en curve nn qj rz ry pt eb tr).mp src,miss⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bc_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BCResult Q e o K L ∧ hs_member K L (BCResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bc_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BCResult
#print axioms bc_result
#print axioms bc_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
