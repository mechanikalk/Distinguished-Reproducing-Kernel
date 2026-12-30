import BMShift
import BSDReturn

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


variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {ι : α} {A : X → X → (α → X) → (α → X) → Prop}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}

/-- At least one sign has a one-dimensional observation. The Gram
    test still fixes its sign before comparing the retained states. -/
def BMRank (Q : X → X → Prop) (e o i s : X) {β : Type}
    (G : (β → X → Prop) → X → Prop) (R : (β → X) → (β → X) → Prop)
    (Y : (X × (β → X)) × (X × (β → X))) : Prop :=
  ∃ h a, Aligned Q e h ∧ am_mul Q e o i h a ∧ am_mul Q e o a a s ∧
    BSDRankOne Q e o G R Y h

/-- Recover a sign even when only an aligned reference row has
    been supplied. The separated cell gives an actual witness. -/
theorem bm_rank (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (en : IntrinsicSum Q e n q)
    (rs : Aligned Q e s)
    (two : IntrinsicSum Q e e n) (ei : IntrinsicSum Q e i p)
    (balance : BSDBalance Q e o i p C I F ι A H N) :
    BSDOrderOne Q o C s ↔ BMRank Q e o i s H (HKJoin ι ι A A o o) N := by
  constructor
  · intro order
    obtain ⟨x,y,_,_,_,_,_,hit,_⟩ := bsd_one_cell w kc lc
    obtain ⟨a,xy,_⟩ := ap_total w x y
    obtain ⟨z,aa,_⟩ := am_total w xy.1 a
    have jun := bsd_junction w kc lc hi two ei hp pn en xy aa
    obtain ⟨h,rh,ih⟩ := jun.2.2.2.1
    have qz := (bm_zero w hi hp pn seq en (am_closed w aa xy.1)).mp ((jun.2.2.1 C seq).mp hit)
    have qs := (bm_zero w hi hp pn seq en rs).mp order
    have sq := am_move w aa am_refl am_refl ((an_group w).cancel qz qs am_refl)
    exact ⟨h,a,rh,ih,sq,(balance h a s rh ih sq).1.mp order⟩
  rintro ⟨h,a,rh,ih,aa,rank⟩
  exact (balance h a s rh ih aa).1.mpr rank

#print axioms BMRank
#print axioms bm_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
