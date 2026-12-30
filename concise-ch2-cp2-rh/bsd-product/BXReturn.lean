import BXAdvance
import BXMultiply
import BXLeast
import BXSecond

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


/-- Two descriptions of the same coefficient row. One uses full
    powers, the other can advance only one prime at a time. -/
def BXCoefficients (Q : X → X → Prop) (e o c n q : X) : Prop :=
  BXRule Q e o c (BXProduct Q e o c) ∧
  (∀ x y, BXProduct Q e o c x y ↔ ∀ F, BXRule Q e o c F → F x y) ∧
  (∀ x, rc_count Q e o x → ¬ SameRow Q x o → ∃ y, BXProduct Q e o c x y) ∧
  (∀ x y, BXProduct Q e o c x y →
    rc_count Q e o x ∧ ¬ SameRow Q x o ∧ Box Q e o y x ∧
    (CountDvd Q e o n x ∨ CountDvd Q e o q x → SameRow Q y o) ∧
    ∀ a b, SameRow Q x a → (BXProduct Q e o c a b ↔ SameRow Q y b)) ∧
  ∀ x y z u v t, BXProduct Q e o c x u → BXProduct Q e o c y v → CountCoprime Q e o x y →
    am_mul Q e o x y z → am_mul Q e o u v t → BXProduct Q e o c z t

theorem bx_coefficients (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (all : ∀ p, CountPrime Q e o p → BQPrime Q e o i n q c p) : BXCoefficients Q e o c n q := by
  have rule := bx_rule w all
  have three := count_prime_three w two (an_swap w en)
  have hn := (all n prime).1.mpr (.inl am_refl)
  have hq := (all q three).1.mpr (.inr am_refl)
  refine ⟨rule,fun _ _ => ⟨fun prod _ ok => bx_least w all rule ok prod,
    fun pass => pass _ rule⟩,fun _ => bx_exists w all,?_,fun _ _ _ _ _ _ => bx_multiply w⟩
  intro x y prod
  obtain ⟨hx,nx⟩ := bx_input w prod
  exact ⟨hx,nx,bx_box w all prod,fun div =>
    div.elim (bx_blank w prod prime hn) (bx_blank w prod three hq),
    fun _ _ xa => ⟨fun next => bx_unique w all (bx_move w prod xa am_refl) next,
      fun yb => bx_move w prod xa yb⟩⟩

/-- Retain the exchange and point count tests for exactly the same
    graph and curve used to read all the products. -/
def BXResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BHResult Q e o K L ∧ ∀ i, Turn Q e o i →
    ∃ n p q c j k W, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧ IntrinsicSum Q e i p ∧
      PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
      hs_cube Q e o n c ∧ BSDCubic Q e o K L i p n c ∧
      am_mul Q e o n n j ∧ am_mul Q e o q j k ∧ IntrinsicSum Q W n o ∧
      BHOne Q e o n j c W ∧ BQCount Q e o n c q ∧ BQCritical Q e o n c ∧
      (∀ a, CountPrime Q e o a → BQPrime Q e o i n q c a) ∧
      BXCoefficients Q e o c n q ∧
      (∃ C, HVSequence Q e o i p C) ∧
      ∀ C, HVSequence Q e o i p C →
        BDLaw Q e o K L i p c j C ∧
        (∃ x y z, BDRoots Q e o K L C j x y z ∧ BQArea Q e o n q z o C ∧
          BXSecond Q e o c n j z ∧ BSDOrderOne Q o C z ∧ ¬ BIShift Q e o C z e o ∧
          ∀ a b, CountPrime Q e o a → BQCount Q e o a c b →
            (SameRow Q b q ↔ SameRow Q a n) ∧
            (BIShift Q e o (HVNext Q e o (HVId e o) a) z e b ↔ SameRow Q a n)) ∧
        ∀ s, Aligned Q e s →
          (BSDOrderOne Q o C s ↔ BIShift Q e o C s e q) ∧
          ∀ d g, Aligned Q e d → ¬ SameRow Q d o → Aligned Q e g → ¬ SameRow Q g o →
            (BQExchange Q e o n j c W k C s d g ↔ BSDOrderOne Q o C s)

theorem bx_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BXResult Q e o K L := by
  have old := bq_result w kc lc
  refine ⟨old.1,?_⟩
  intro i hi
  obtain ⟨n,p,q,c,j,k,W,two,prime,ei,hp,pn,en,cube,curve,nn,qj,Wn,gen,read,bad,all,existsC,laws⟩ :=
    old.2 i hi
  have coeff := bx_coefficients w prime two en all
  refine ⟨n,p,q,c,j,k,W,two,prime,ei,hp,pn,en,cube,curve,nn,qj,Wn,gen,read,bad,all,
    coeff,existsC,?_⟩
  intro C seq
  obtain ⟨law,⟨x,y,z,roots,area,order,rest⟩,test⟩ := laws C seq
  have qz := (bm_zero w hi hp pn seq en (bd_axis w roots.1).2.2.2).mp order
  exact ⟨law,⟨x,y,z,roots,area,bx_second w two prime en nn qz bad coeff.1,order,rest⟩,test⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bx_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BXResult Q e o K L ∧ hs_member K L (BXResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bx_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BXCoefficients
#print axioms bx_coefficients
#print axioms BXResult
#print axioms bx_result
#print axioms bx_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
