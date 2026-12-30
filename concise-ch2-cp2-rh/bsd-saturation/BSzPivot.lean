import BInReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B h n d i k l u x : X} {C : X → Prop}

/-- A chord with the old point exchanges a generator in the first
    family for one on the other side of the next threshold. -/
def BSzFlip (Q : X → X → Prop) (e o A B n k l : X) (C : X → Prop) (u x : X) : Prop :=
  ∃ z, BULine Q e o A B x u z ∧ BPoFamily Q e o A B n k z ∧
    (BPoFamily Q e o A B n l z ↔ ¬ BPoFamily Q e o A B n l x) ∧
    BUFree Q e o A B C z ∧
    ∀ a, BUSpan Q e o A B C x a ↔ BUSpan Q e o A B C z a

theorem bsz_pivot_flip (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hk : Whole Q e o k) (ek : BPEven Q e o n k) (nk : am_mul Q e o n k l)
    (old : BUClosed Q e o A B C) (cu : C u) (pu : BPoFamily Q e o A B n k u)
    (out : ¬ BPoFamily Q e o A B n l u)
    (px : BPoFamily Q e o A B n k x) (free : BUFree Q e o A B C x) :
    BSzFlip Q e o A B n k l C u x := by
  have ne : ¬ SameRow Q x u := fun xu => free.1 (old.2.1 u x cu (am_rev xu))
  obtain ⟨a,pt⟩ := px.1
  obtain ⟨b,other⟩ := pu.1
  obtain ⟨z,_,_,_,chord⟩ := bcu_secant w hA hB pt other ne
  have line := (bcu_lines w chord).1
  have pz := (bpo_closed w two prime hA hB hk ek).2.2 x u z px pu line
  have cross := bin_cross w two prime hA hB hk ek nk px pu ne line
  obtain ⟨fresh,same⟩ := bcu_exchange w old free cu chord
  exact ⟨z,line,pz,⟨fun hit yes => out ((cross.mp hit).mp yes),
    fun no => cross.mpr ⟨fun hit => (no hit).elim,fun hit => (out hit).elim⟩⟩,fresh,same⟩

/-- In the span of an arbitrary free extension, the two new positions
    generate the same intermediate extension of the original family. -/
def BSzPair (Q : X → X → Prop) (e o A B n k l : X) (C : X → Prop) (u x : X) : Prop :=
  ∃ z y, BUSpan Q e o A B C x z ∧ BUSpan Q e o A B C x y ∧
    BPoFamily Q e o A B n l z ∧ BPoFamily Q e o A B n k y ∧
    ¬ BPoFamily Q e o A B n l y ∧ BULine Q e o A B z u y ∧
    BUFree Q e o A B C z ∧ BUFree Q e o A B C y ∧
    ∀ a, BUSpan Q e o A B C z a ↔ BUSpan Q e o A B C y a

def BSzPivot (Q : X → X → Prop) (e o A B n k l : X) (C : X → Prop) (u : X) : Prop :=
  (∀ x, BPoFamily Q e o A B n k x → BUFree Q e o A B C x →
    BSzFlip Q e o A B n k l C u x) ∧
  ∀ x, BULive Q e o A B x → BUFree Q e o A B C x → BSzPair Q e o A B n k l C u x

/-- First reach the deeper threshold over the given family. The old
    representative then gives a free point at its exact layer. -/
theorem bsz_pivot (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (pow : rpow_at Q e o n i d)
    (nd : am_mul Q e o n d k) (nk : am_mul Q e o n k l)
    (old : BUClosed Q e o A B C) (cu : C u) (pu : BPoFamily Q e o A B n k u)
    (out : ¬ BPoFamily Q e o A B n l u) : BSzPivot Q e o A B n k l C u := by
  have hd := (tally_input w ((multiplicity_power w prime pow n).1 am_refl)).1
  have hk : Whole Q e o k := .inl (count_mul w prime.1 hd nd)
  have ek : BPEven Q e o n k := ⟨d,.inl hd,nd⟩
  refine ⟨fun _ => bsz_pivot_flip w two prime hA hB hk ek nk old cu pu out,?_⟩
  intro x live free
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨q,nq,_,_,reach⟩ := bin_reach w two prime hA hB mask nh (rpow_succ pow ij nd)
  obtain ⟨z,pz,xz,fz⟩ := reach.2 C x old live free
  have zl : BPoFamily Q e o A B n l z := by
    obtain ⟨v,b,a,qz,rest⟩ := pz.2
    exact ⟨pz.1,v,b,a,am_move w qz (am_congr w nq nk am_refl am_refl) am_refl am_refl,rest⟩
  have zk : BPoFamily Q e o A B n k z := ⟨zl.1,bin_layer_sub w prime hk nk zl.2⟩
  obtain ⟨y,line,py,cross,fy,same⟩ := bsz_pivot_flip w two prime hA hB hk ek nk old cu pu out zk fz
  exact ⟨z,y,xz,bu_nested xz ((same y).mpr bu_seed),zl,py,fun hit => (cross.mp hit) zl,
    line,fz,fy,same⟩

#print axioms BSzFlip
#print axioms bsz_pivot_flip
#print axioms BSzPair
#print axioms BSzPivot
#print axioms bsz_pivot
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
