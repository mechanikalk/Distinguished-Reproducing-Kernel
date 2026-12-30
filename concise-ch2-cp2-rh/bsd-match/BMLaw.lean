import BMFit
import BMRank
import BMRule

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


variable {g h A B C' D' E F G H J R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Fix one realization for all reference rows, points and shifts.
    Compare the measured exchange with rank and order separately. -/
def BMLaw (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p n q c W j k : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) : Prop :=
  ∃ (T : X → X → X → (X → X → X → Prop) → Prop) (α : Type)
    (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A B : X → X → (α → X) → (α → X) → Prop), ∃ J H N,
      HVCopy Q e o K L i p C T I F ι A B ∧ HQTwin Q e o I F ι A J H N ∧
      ∀ s, Aligned Q e s →
        (BSDOrderOne Q o C s ↔ IntrinsicSum Q q s o) ∧
        (BSDOrderOne Q o C s ↔ BMRank Q e o i s H (HKJoin ι ι A A o o) N) ∧
        ∀ d g, Aligned Q e d → ¬ SameRow Q d o → Aligned Q e g → ¬ SameRow Q g o →
          ∀ x U y V r t m R, BGPair Q e o n c W k x U y V r t m R →
            let fit := ∃ v, BMFit Q e o C s d g x y r t v
            (∀ v, BMFit Q e o C s d g x y r t v ↔ IntrinsicSum Q q s o ∧ SameRow Q v R) ∧
            (fit ↔ BSDOrderOne Q o C s) ∧
            (fit ↔ BMRank Q e o i s H (HKJoin ι ι A A o o) N) ∧
            (fit → ∀ u, Aligned Q e u → ¬ SameRow Q u o → BGOne Q e o n j c (BJGap Q e o C s u))

theorem bm_law (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (ei : IntrinsicSum Q e i p) (seq : HVSequence Q e o i p C)
    (one : BGOne Q e o n j c (BJTrace Q e o K L i p)) :
    BMLaw Q e o K L i p n q c W j k C := by
  obtain ⟨exists',all⟩ := bsd_family w kc lc hi p C seq
  rcases exists' with ⟨rfl,_⟩|⟨T,α,I,F,ι,A,B,copy⟩
  · exact (hp.2.2.1 (associate_self w hi _)).elim
  obtain ⟨⟨J,H,N,twin⟩,test⟩ := all T α I F ι A B copy
  refine ⟨T,α,I,F,ι,A,B,J,H,N,copy,twin,?_⟩
  intro s rs
  have zero := bm_zero w hi hp pn seq en rs
  have rank := bm_rank w kc lc hi hp pn seq en rs two ei (test J H N twin)
  refine ⟨zero,rank,?_⟩
  intro d g rd nd rg ng x U y V r t m R pair fit
  have order := bm_order w kc lc hi hp pn seq en rs rd nd rg ng two curve pair
  exact ⟨fun v => bm_fit (v:=v) w kc lc hi hp pn seq en rs rd nd rg ng two curve pair,order,order.trans rank,
    fun h u ru nu => bm_one w kc lc hi hp pn seq en ru nu (zero.mp (order.mp h)) one⟩

#print axioms BMLaw
#print axioms bm_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
