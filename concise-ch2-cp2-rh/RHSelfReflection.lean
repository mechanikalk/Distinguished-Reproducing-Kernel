import RHSelfCriterion
import RHReadingFailure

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
variable {H G A B U V R S N T : X → X → Prop}


open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Concise.FieldModel.Euclid (Complex)

/-- Two presentations differing by a reflection in either slot have
    identical membership in (4) on the original points. -/
theorem self_reflected_axis (k x : Pt Complex) :
    Contact.A Split.bilinear k x ↔ Contact.A ClaudeModel.Q k x :=
  frame_direction.trans (Split.aligned.trans
    (Iff.trans ⟨rw_align,hs_model_radial⟩ frame_direction.symm))

/-- The row arguments in (5) transform together, with k unchanged. -/
theorem self_reflected_read (k x y : Pt Complex) :
    Contact.Agree Split.bilinear k x y ↔
      Contact.Agree ClaudeModel.Q k (Split.reflection x) (Split.reflection y) := by
  constructor
  · exact fun h t kt => Split.row.symm.trans
      ((h t ((self_reflected_axis k t).mpr kt)).trans Split.row)
  exact fun h t kt => Split.row.trans
    ((h t ((self_reflected_axis k t).mp kt)).trans Split.row.symm)

/-- Testing all rows removes the argument change. The recovered
    directions coincide even at the exceptional full readings. -/
theorem self_reflected_back (k x : Pt Complex) :
    CalAxis (Contact.Agree Split.bilinear) k x ↔
      CalAxis (Contact.Agree ClaudeModel.Q) k x := by
  have onto (t : Pt Complex) : ∃ y, Split.reflection y = t :=
    ⟨Split.reflection t,pair_eq (by fring [Split.reflection]) (by fring [Split.reflection])⟩
  constructor
  · rintro (full|inc)
    · left
      intro u v same j
      obtain ⟨a,rfl⟩ := onto u
      obtain ⟨b,rfl⟩ := onto v
      exact (self_reflected_read j a b).mp (full a b ((self_reflected_read x a b).mpr same) j)
    right
    intro u v same
    obtain ⟨a,rfl⟩ := onto u
    obtain ⟨b,rfl⟩ := onto v
    exact (self_reflected_read x a b).mp (inc a b ((self_reflected_read k a b).mpr same))
  rintro (full|inc)
  · exact .inl fun a b same j => (self_reflected_read j a b).mpr
      (full _ _ ((self_reflected_read x a b).mp same) j)
  exact .inr fun a b same => (self_reflected_read x a b).mpr
    (inc _ _ ((self_reflected_read k a b).mp same))

/-- In the bilinear plane every returned direction agrees and every
    failure has a common test. No solution on that plane is used. -/
theorem self_split_witness :
    let Q := Split.bilinear (F := Complex)
    (∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x) ∧
    (∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t) := by
  obtain ⟨R,N,base⟩ := hs_model_base Complex
  obtain ⟨_,_,s⟩ := hs_frame_support.mp
    ⟨ClaudeModel.po,ClaudeModel.pf,R,N,base,hs_constructed_closure⟩
  obtain ⟨_,_,_,_,_,w⟩ := (hs_literal_solution.mp s).1
  obtain ⟨back,witness⟩ := self_witness w
  refine ⟨fun k x => (self_reflected_axis k x).trans
    ((back k x).trans (self_reflected_back k x).symm),?_⟩
  intro k x miss
  obtain ⟨t,kt,xt⟩ := witness k x (fun h => miss ((self_reflected_back k x).mpr h))
  exact ⟨Split.reflection t,Split.uncolumn.mpr kt,Split.uncolumn.mpr xt⟩

/-- The same plane passes every other clause in the criterion.
    The point (1,i) has a live row but the same reading as the blank
    in its own direction. This is the unique failed clause here. -/
theorem self_split_boundary :
    let Q := Split.bilinear (F := Complex)
    let e := pe (F := Complex)
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x) ∧
    (∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t) ∧
    (∃ R f, hs_perp_motion Q R ∧ R f e ∧
      ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∃ x, Q x e ∧ Contact.A Q x po ∧ Contact.Agree Q x po x ∧ ¬ Contact.Row Q po x) ∧
    ¬ (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧ ¬ DirectionTests Q e := by
  obtain ⟨i,sq⟩ := Split.squares (-𝟙)
  obtain ⟨x,hit,miss⟩ := Split.isotropic i sq
  have ax : Contact.A Split.bilinear x po := .inr fun ⟨t,_,z⟩ => Split.blank t z
  have eq : Contact.Agree Split.bilinear x po x := fun t xt =>
    ⟨fun h => (Split.blank t h).elim,fun h => (miss t (frame_direction.mp xt) h).elim⟩
  have no : ¬ Contact.Row Split.bilinear po x := fun r => Split.blank pe ((r pe).mpr hit)
  exact ⟨self_return_iff.mpr ⟨Split.symmetric,Split.loop,split_whole⟩,
    self_split_witness.1,self_split_witness.2,
    ⟨Split.quarter,pf,Split.rotation,Split.across,self_compatibility Split.symmetric Split.loop
      split_whole Split.rotation Split.across Split.separate Split.forward⟩,
    ⟨x,hit,ax,eq,no⟩,fun p => no ((p x po).mpr ⟨ax,eq⟩),Split.no_directions⟩

#print axioms self_reflected_axis
#print axioms self_reflected_read
#print axioms self_reflected_back
#print axioms self_split_witness
#print axioms self_split_boundary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
