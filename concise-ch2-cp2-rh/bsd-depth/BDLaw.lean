import BDSigned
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


variable {g h A B C' D' E F G H J R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- All comparisons use a single graph, independent of the choice
    of complementary rows. The rank measurement and the double on
    the curve can each be compared directly to the two diagonals. -/
def BDLaw (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p c j : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) : Prop :=
  ∃ (T : X → X → X → (X → X → X → Prop) → Prop) (α : Type)
    (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A B : X → X → (α → X) → (α → X) → Prop), ∃ J H N,
      HVCopy Q e o K L i p C T I F ι A B ∧ HQTwin Q e o I F ι A J H N ∧
      ∀ x y u z, BDRead Q e o x y u z →
        (∃ a U, Casimir Q e o x a ∧ IntrinsicSum Q a e z ∧
          am_mul Q e o j u U ∧ IntrinsicSum Q U a o) ∧
        (∀ r, IntrinsicSum Q u r e → ∀ t a, HVAt Q C z z t a ↔
          am_mul Q e o j r t ∧ SameRow Q a e) ∧
        (BDKeep K L e x ∧ BDKeep K L e y ↔ BSDOrderOne Q o C z) ∧
        (BSDOrderOne Q o C z ↔ BMRank Q e o i z H (HKJoin ι ι A A o o) N) ∧
        (∃ a h, IntrinsicSum Q y a x ∧ am_mul Q e o a a z ∧
          Aligned Q e h ∧ am_mul Q e o i h a ∧
          ∀ m Y, BDExpansion Q e o C x m Y ↔
            BSDRankOne Q e o H (HKJoin ι ι A A o o) N h ∧ am_mul Q e o j a m ∧ SameRow Q Y j) ∧
        (∀ d, IntrinsicSum Q x x d →
          (BDKeep K L e x ∧ BDKeep K L e y ↔ FibrePoint Q e o c d o ∧ ¬ UnitField Q e o d))

theorem bd_law (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (ei : IntrinsicSum Q e i p) (curve : BSDCubic Q e o K L i p n c)
    (law : BMLaw Q e o K L i p n q c W j k C) :
    BDLaw Q e o K L i p c j C := by
  obtain ⟨T,α,I,F,ι,A,B,J,H,N,copy,twin,all⟩ := law
  refine ⟨T,α,I,F,ι,A,B,J,H,N,copy,twin,?_⟩
  intro x y u z read
  obtain ⟨U,ju,_⟩ := am_total w (am_closed w nn (ad_axis w nn)) u
  obtain ⟨a,cas,ae,ua⟩ := bd_casimir w two nn read ju
  have axis := bd_axis w read
  have order := (bd_both w kc lc axis.1 read.1).trans
    ((bd_six w read).symm.trans (bd_order w hi hp pn seq two en nn read).symm)
  obtain ⟨d,yd,dd⟩ := read.2.2
  have jun := bsd_junction w kc lc hi two ei hp pn en (ap_scalar w (ad_axis w dd)) dd
  obtain ⟨h,rh,ih⟩ := jun.2.2.2.1
  have balance := bsd_balance w hi kc lc seq copy twin
  exact ⟨⟨a,U,cas,ae,ju,ua⟩,fun _ ur _ _ => bd_trace w hi hp pn seq two en nn read ur,
    order,(all z axis.2.2.2).2.1,
    ⟨d,h,yd,dd,rh,ih,fun _ _ => bd_signed w hi hp pn seq two en nn balance read yd dd rh ih⟩,
    fun _ xx =>
      order.trans (bd_cubic w kc lc hi hp pn seq two en curve read xx)⟩

#print axioms BDLaw
#print axioms bd_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
