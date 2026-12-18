import RHContactFixed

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

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}

/-- On the same plane, with the same prime and reference, both a fixed
    deletion and a nontrivial pair of exchanged deletions exist. -/
def ReflectionExamples (Q : X → X → Prop) (e o p A : X) (K L : X → X → X → Prop) : Prop :=
  ∃ B C E, Aligned Q e B ∧ ¬ SameRow Q B A ∧ Aligned Q e C ∧ ¬ SameRow Q C A ∧
    Aligned Q e E ∧ ¬ SameRow Q E A ∧ Reflects Q e o p A B B ∧
    Reflects Q e o p A C E ∧ Reflects Q e o p A E C ∧ C ≠ E ∧
    MixedTransport Q (DeletionAction Q e o p A C) (DeletionAction Q e o p A E) K L ∧
    ¬ Reflects Q e o p A C C ∧ ¬ Reflects Q e o p A E E

theorem reflection_examples (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (rA : Aligned Q e A) (nA : ¬ SameRow Q A o) :
    ReflectionExamples Q e o p A K L := by
  have rp := gaussian_axis w hp.1
  have np := hp.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,fail,pass⟩ := read_examples w pin k' l' hi hp
  have ri := turn_axis w hi
  obtain ⟨_,_,ij,_⟩ := am_star_total w ri
  have ni := reciprocal_live w (turn_star w hi ij).2
  obtain ⟨B,rB,dB,first⟩ := realize_deletion w pin rp np rA nA ri ni
  obtain ⟨C,rC,dC,second⟩ := realize_deletion w pin rp np rA nA rp np
  have bb := (contact_diagonal w pin k' l' ri first).2.mpr
    ((graph_center w k' l' ri first).mp pass)
  have cc : ¬ Reflects Q e o p A C C := fun h => fail
    ((graph_center w k' l' rp second).mpr ((contact_diagonal w pin k' l' rp second).2.mp h))
  obtain ⟨E,_,_,_,_,_,rE,dE,_,_,_,_,_,_,ce,ec,_,only,all,_,fixed,_⟩ :=
    reflection_laws w pin k' l' np pn rA nA rC dC
  have ne : C ≠ E := fun eq => cc (fixed.mp eq)
  exact ⟨B,C,E,rB,dB,rC,dC,rE,dE,bb,ce,ec,ne,all,cc,fun ee => ne ((only E rE).mp ee).symm⟩

#print axioms reflection_examples
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
