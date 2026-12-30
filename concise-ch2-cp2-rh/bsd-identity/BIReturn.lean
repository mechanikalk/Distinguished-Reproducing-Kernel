import BISplit
import BILocal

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


/-- One and two readings on the same recovered order. The first
    clause after the turn covers every realization. At the chosen
    prime, realize the comparison before supplying any cell. -/
def BIResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BSDResult Q e o K L ∧ ∀ i, Turn Q e o i →
    (∀ q C, HVSequence Q e o i q C → BILaw Q e o q C ∧
      ∀ (W : X → X → X → (X → X → X → Prop) → Prop) (α : Type)
        (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
        (A B : X → X → (α → X) → (α → X) → Prop),
        HVCopy Q e o K L i q C W I F ι A B →
          ∀ J H N, HQTwin Q e o I F ι A J H N →
            BIBalance Q e o i K L C H (HKJoin ι ι A A o o) N) ∧
    (∀ p n C, PrimeEquation Q e o i p → NormAt Q e o p n →
      HVSequence Q e o i p C → BILocal Q e o n C) ∧
    ∃ p n, IntrinsicSum Q e i p ∧ PrimeEquation Q e o i p ∧
      IntrinsicSum Q e e n ∧ NormAt Q e o p n ∧ (∃ C, HVSequence Q e o i p C) ∧
      ∀ C, HVSequence Q e o i p C →
        ∃ (W : X → X → X → (X → X → X → Prop) → Prop) (α : Type)
          (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
          (A B : X → X → (α → X) → (α → X) → Prop), ∃ J H N,
          HVCopy Q e o K L i p C W I F ι A B ∧ HQTwin Q e o I F ι A J H N ∧
          BIBalance Q e o i K L C H (HKJoin ι ι A A o o) N ∧
          ∀ x y a z, ap_value Q e o x y a → am_mul Q e o a a z →
            (∃ h, Aligned Q e h ∧ am_mul Q e o i h a) ∧
            (BSDHidden Q K L x y ↔ BIOrderTwo Q e o C z) ∧
            ∀ h, Aligned Q e h → am_mul Q e o i h a →
              (BSDHidden Q K L x y ↔ BIRankTwo Q e o i z H (HKJoin ι ι A A o o) N) ∧
              (BSDHidden Q K L x y ↔
                BISplit Q e o i n K L C H (HKJoin ι ι A A o o) N x y a z h)

theorem bi_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BIResult Q e o K L := by
  have old := bsd_result w kc lc
  refine ⟨old,?_⟩
  intro i hi
  obtain ⟨_,_,n,p,q,_,two,_,ei,hp,pn,_,_,_,_,_,_,_,_,link,_,exists',graphs,_⟩ :=
    old.2.2.2.2 i hi
  refine ⟨?_,fun _ _ _ => bi_local w hi,p,n,ei,hp,two,pn,exists',?_⟩
  · intro r C seq
    refine ⟨bi_law w hi kc lc seq,?_⟩
    intro W α I F ι A B copy J H N twin
    exact bi_balance w hi kc lc seq twin (bsd_balance w hi kc lc seq copy twin)
  intro C seq
  obtain ⟨W,α,I,F,ι,A,B,J,H,N,copy,twin,bal,_⟩ := graphs C seq
  have law := bi_law w hi kc lc seq
  have balance := bi_balance w hi kc lc seq twin bal
  refine ⟨W,α,I,F,ι,A,B,J,H,N,copy,twin,balance,?_⟩
  intro x y a z xy aa
  have here := (link x y a z xy aa).1
  have order := (here.2.2.1 C seq).trans (law z (am_closed w aa xy.1)).1
  refine ⟨here.2.2.2.1,order,?_⟩
  intro h rh ih
  have rank := order.trans (balance.1 h a z rh ih aa).2.1
  exact ⟨rank,bi_split w hi seq pn twin.1 twin.2.2.2.1 law balance
    (fun _ _ _ _ u v => (link _ _ _ _ u v).1) xy aa rh ih,
    fun split => rank.mpr split.2.2.2.2.1⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bi_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BIResult Q e o K L ∧ hs_member K L (BIResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bi_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BIResult
#print axioms bi_result
#print axioms bi_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
