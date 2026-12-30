import BSDOrder
import BSDDescent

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


/-- Every nonempty order has a realization, and every realization with
    the specified midpoint comparison satisfies the same rank test. -/
def BSDFamily (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X) : Prop :=
  ∀ q C, HVSequence Q e o i q C →
    ((q = e ∧ C = HVId e o) ∨
      ∃ (W : X → X → X → (X → X → X → Prop) → Prop) (α : Type)
        (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
        (A B : X → X → (α → X) → (α → X) → Prop),
        HVCopy Q e o K L i q C W I F ι A B) ∧
    ∀ (W : X → X → X → (X → X → X → Prop) → Prop) (α : Type)
      (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
      (A B : X → X → (α → X) → (α → X) → Prop),
      HVCopy Q e o K L i q C W I F ι A B →
        (∃ J H N, HQTwin Q e o I F ι A J H N) ∧
        ∀ J H N, HQTwin Q e o I F ι A J H N →
          BSDBalance Q e o i q C I F ι A H N

theorem bsd_family (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : BSDFamily Q e o K L i := by
  intro q C seq
  refine ⟨hv_copy w hi kc lc seq,?_⟩
  intro W α I F ι A B copy
  exact ⟨hq_twin w copy.1,fun _ _ _ => bsd_balance w hi kc lc seq copy⟩

/-- One graph and one test fixed before we vary the argument. -/
def BSDGraph (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p : X) (C : X → X → X → X → X → X → X → X → X → X → Prop) : Prop :=
  ∃ (W : X → X → X → (X → X → X → Prop) → Prop) (α : Type)
    (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A B : X → X → (α → X) → (α → X) → Prop), ∃ J H N,
      HVCopy Q e o K L i p C W I F ι A B ∧ HQTwin Q e o I F ι A J H N ∧
      BSDBalance Q e o i p C I F ι A H N ∧
      ∀ x y a z h, ap_value Q e o x y a → am_mul Q e o a a z →
        Aligned Q e h → am_mul Q e o i h a →
          let rank := BSDRankOne Q e o H (HKJoin ι ι A A o o) N h
          (BSDHidden Q K L x y ↔ rank) ∧
          ∀ k l, K x y k → L x y l →
            let lost := UnitField Q e o k ∧ UnitField Q e o l ∧ ¬ UnitField Q e o a
            (lost ↔ rank) ∧ (lost ↔ BSDOrderOne Q o C z)

theorem bsd_graph (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p)
    (fam : BSDFamily Q e o K L i)
    {C : X → X → X → X → X → X → X → X → X → X → Prop}
    (seq : HVSequence Q e o i p C)
    (link : ∀ x y a z, ap_value Q e o x y a → am_mul Q e o a a z →
      (BSDHidden Q K L x y ↔ BSDOrderOne Q o C z)) :
    BSDGraph Q e o K L i p C := by
  obtain ⟨exists',all⟩ := fam p C seq
  rcases exists' with ⟨rfl,_⟩|⟨W,α,I,F,ι,A,B,copy⟩
  · exact (hp.2.2.1 (associate_self w hi _)).elim
  obtain ⟨⟨J,H,N,twin⟩,test⟩ := all W α I F ι A B copy
  have both := test J H N twin
  refine ⟨W,α,I,F,ι,A,B,J,H,N,copy,twin,both,?_⟩
  intro x y a z h xy aa rh ih rank
  have order := link x y a z xy aa
  have read := order.trans (both h a z rh ih aa).1
  refine ⟨read,?_⟩
  intro k l xk xl lost
  have fields := (bsd_descent w kc lc xy xk xl).2.symm
  exact ⟨fields.trans read,fields.trans order⟩

#print axioms BSDFamily
#print axioms bsd_family
#print axioms BSDGraph
#print axioms bsd_graph
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
