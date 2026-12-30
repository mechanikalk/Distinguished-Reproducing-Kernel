import BQSelect
import BQPrime
import BQExchange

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


/-- One reference on the same graph for every realization, tested by
    the exchange of two rational families, the first trace change,
    and the measured count. We also locate the critical reductions. -/
def BQResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BHResult Q e o K L ∧ ∀ i, Turn Q e o i →
    ∃ n p q c j k W, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧ IntrinsicSum Q e i p ∧
      PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
      hs_cube Q e o n c ∧ BSDCubic Q e o K L i p n c ∧
      am_mul Q e o n n j ∧ am_mul Q e o q j k ∧ IntrinsicSum Q W n o ∧
      BHOne Q e o n j c W ∧ BQCount Q e o n c q ∧ BQCritical Q e o n c ∧
      (∀ a, CountPrime Q e o a → BQPrime Q e o i n q c a) ∧
      (∃ C, HVSequence Q e o i p C) ∧
      ∀ C, HVSequence Q e o i p C →
        BDLaw Q e o K L i p c j C ∧
        (∃ x y z, BDRoots Q e o K L C j x y z ∧ BQArea Q e o n q z o C ∧
          BSDOrderOne Q o C z ∧ ¬ BIShift Q e o C z e o ∧
          ∀ a b, CountPrime Q e o a → BQCount Q e o a c b →
            (SameRow Q b q ↔ SameRow Q a n) ∧
            (BIShift Q e o (HVNext Q e o (HVId e o) a) z e b ↔ SameRow Q a n)) ∧
        ∀ s, Aligned Q e s →
          (BSDOrderOne Q o C s ↔ BIShift Q e o C s e q) ∧
          ∀ d g, Aligned Q e d → ¬ SameRow Q d o → Aligned Q e g → ¬ SameRow Q g o →
            (BQExchange Q e o n j c W k C s d g ↔ BSDOrderOne Q o C s)

theorem bq_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BQResult Q e o K L := by
  have old := bh_result w kc lc
  refine ⟨old,?_⟩
  intro i hi
  obtain ⟨n,p,q,c,j,k,W,two,prime,ei,hp,pn,en,cube,curve,nn,qj,Wn,gen,_,reach,existsC,laws⟩ :=
    old.2 i hi
  have first := (bsd_chord w kc lc hi hp pn two curve am_unit en).mpr (.inr (.inl am_refl))
  have all := fun a (ha : CountPrime Q e o a) => bq_prime w hi prime two en cube first ha
  have critical := (all n prime).1.mpr (.inl am_refl)
  refine ⟨n,p,q,c,j,k,W,two,prime,ei,hp,pn,en,cube,curve,nn,qj,Wn,gen,
    bq_two w two en nn cube,critical,all,existsC,?_⟩
  intro C seq
  obtain ⟨law,x,y,z,roots,qz,order,_⟩ := laws C seq
  have area := bq_order w hi hp pn seq (bd_axis w roots.1).2.2.2 en qz qz
  have nq := roc_live w prime.1 (an_swap w en)
  have live := (bq_distinguish w area nq
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) q).2).2
  refine ⟨law,⟨x,y,z,roots,area,order,live,
    fun _ _ => bq_select w prime two en nn cube first gen.2.1.2.2 qz⟩,?_⟩
  intro s rs
  refine ⟨?_,fun _ _ rd nd rg ng =>
    bq_exchange w kc lc hi hp pn two en curve nn qj Wn gen reach seq rs rd nd rg ng⟩
  exact (bm_zero w hi hp pn seq en rs).trans
    ((bq_opposite w qz).trans (area.2.1 s rs).symm)

/-- The locked input. Record the result only after constructing it. -/
theorem bq_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BQResult Q e o K L ∧ hs_member K L (BQResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bq_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BQResult
#print axioms bq_result
#print axioms bq_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
