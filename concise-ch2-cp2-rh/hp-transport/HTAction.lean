import HTRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

variable {A B C E G J N P' S : X × (α → X)}
variable {U V W Y Z : (X × (α → X)) × (X × (α → X))}

/-- Compare every choice of output names. -/
def HTAgree (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (A B C E : X × (α → X)) : Prop :=
  ∀ a b, HTRead Q e o F A B a → HTRead Q e o F C E b → SameRow Q a b

/-- Match both columns against every original observation. -/
def HTBack (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (B C : X × (α → X)) : Prop :=
  Aligned Q e B.1 ∧ Aligned Q e C.1 ∧
    ∀ φ ρ, R φ ρ → HTAgree Q e o F C (e,φ) B (e,ρ)

/-- Return through the complete collection of reverse columns. -/
def HTForth (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (A E : X × (α → X)) : Prop :=
  Aligned Q e A.1 ∧ Aligned Q e E.1 ∧
    ∀ B C, HTBack Q e o F R B C → HTAgree Q e o F E B A C

/-- Keep input and response together. The two column transports act
    in opposite directions and exchange their slots. -/
def HTAction (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop)
    (U V : (X × (α → X)) × (X × (α → X))) : Prop :=
  HTForth Q e o F R U.1 V.2 ∧ HTBack Q e o F R U.2 V.1

def HTValid (Q : X → X → Prop) (e : X) {α : Type}
    (U : (X × (α → X)) × (X × (α → X))) : Prop :=
  Aligned Q e U.1.1 ∧ Aligned Q e U.2.1

def HTPair (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (U V : (X × (α → X)) × (X × (α → X))) (t : X) : Prop :=
  ∃ a b, HTRead Q e o F U.1 V.1 a ∧ HTRead Q e o F U.2 V.2 b ∧ IntrinsicSum Q a b t

/-- Test the adjoint against the entire graph. -/
def HTTest (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop)
    (U V : (X × (α → X)) × (X × (α → X))) : Prop :=
  HTValid Q e U ∧ HTValid Q e V ∧ ∀ W Y, HTAction Q e o F R W Y →
    ∀ a b, HTPair Q e o F V W a → HTPair Q e o F U Y b → SameRow Q a b

theorem ht_flip (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ra : Aligned Q e A.1) (rb : Aligned Q e B.1)
    (rc : Aligned Q e C.1) (re : Aligned Q e E.1)
    (p : HTAgree Q e o F A B C E) : HTAgree Q e o F E C B A := by
  intro x y ec ba
  obtain ⟨a,ab⟩ := ht_read_total (A:=A) (B:=B) w idx ra rb
  obtain ⟨c,ce⟩ := ht_read_total (A:=C) (B:=E) w idx rc re
  exact am_star_congr w (ht_read_star w idx ce ec) (ht_read_star w idx ab ba)
    (am_rev (p a c ab ce))

theorem ht_original (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (mem : R φ ρ) : HTForth Q e o F R (e,φ) (e,ρ) :=
  ⟨am_unit,am_unit,fun _ _ back =>
    ht_flip w idx back.2.1 am_unit back.1 am_unit (back.2.2 φ ρ mem)⟩

theorem ht_null_column (w : rw_marked Q e o f M D P)
    (ra : SameRow Q A.1 o) (rc : SameRow Q C.1 o) :
    HTAgree Q e o F A B C E := by
  intro _ _ x y
  exact am_trans (ht_read_zero w x (.inl ra)) (am_rev (ht_read_zero w y (.inl rc)))

theorem ht_pair_total (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ru : HTValid Q e U) (rv : HTValid Q e V) : ∃ a, HTPair Q e o F U V a := by
  obtain ⟨a,xy⟩ := ht_read_total (A:=U.1) (B:=V.1) w idx ru.1 rv.1
  obtain ⟨b,rs⟩ := ht_read_total (A:=U.2) (B:=V.2) w idx ru.2 rv.2
  obtain ⟨t,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨t,a,b,xy,rs,ab⟩

theorem ht_pair_star (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (x : HTPair Q e o F U V a) (y : HTPair Q e o F V U b) : am_star Q e o a b := by
  obtain ⟨_,_,l,r,p⟩ := x
  obtain ⟨_,_,m,n,q⟩ := y
  exact ap_star_add w (ht_read_star w idx l m) (ht_read_star w idx r n) p q

#print axioms HTAgree
#print axioms HTBack
#print axioms HTForth
#print axioms HTAction
#print axioms HTValid
#print axioms HTPair
#print axioms HTTest
#print axioms ht_flip
#print axioms ht_original
#print axioms ht_null_column
#print axioms ht_pair_total
#print axioms ht_pair_star
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
