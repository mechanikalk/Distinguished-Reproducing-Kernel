import NativeStateSymmetryLaws

/-! Every stage can start again. The inductive closure takes no numerical index and does not require equality of predicates from their pointwise equivalence. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Next (Q P : X → X → Prop) :=
  ∃ e f o, Start Q e f o ∧
    (P = KernelEdges (Build Q e f o) ∨ P = KernelEdges (Residue (Build Q e f o)) ∨
      ∃ A, Projected (Mask Q e o) e f o A ∧
        (P = Flow.Contact A ∨ P = KernelEdges (Reconstitute A)))

def Repeats (Q P : X → X → Prop) :=
  ∀ R : (X → X → Prop) → Prop, R Q → (∀ U V, R U → Next U V → R V) → R P

theorem step_returns (h : Next Q P) :
    Equivalent Q P ∧ ReturnLaws Q ∧ ReturnLaws P := by
  obtain ⟨e,f,o,s,r⟩ := h
  have t := start_iff.mp s
  have u := t.realizes.2
  have a : Equivalent Q P := by
    rcases r with rfl|rfl|⟨A,v,rfl|rfl⟩
    · exact u
    · exact fun x y => (u x y).trans (residue_edges _ x y)
    · exact (channel_unit ⟨_,_,t⟩ (s.projects.mp v)).1
    · have z := read_solution t.realizes (s.projects.mp v)
      exact fun x y => (u x y).trans (z.2.1.edges x y)
  exact ⟨a,laws_iff.mpr (has_start.mpr ⟨_,_,_,s⟩),
    laws_iff.mpr (has_start.mpr ⟨_,_,_,s.under a⟩)⟩

theorem repeated_return (h : Admissible Q) (v : Repeats Q P) :
    Equivalent Q P ∧ ReturnLaws P := by
  refine v (fun U => Equivalent Q U ∧ ReturnLaws U)
    ⟨fun _ _ => Iff.rfl,laws_iff.mpr h⟩ ?_
  intro U V a t
  have r := step_returns t
  exact ⟨fun x y => (a.1 x y).trans (r.1 x y),r.2.2⟩

theorem Repeats.extend (v : Repeats Q P) (t : Next P U) : Repeats Q U :=
  fun _ a g => g _ _ (v _ a g) t

theorem always_moves (h : Admissible Q) (t : Repeats Q P) :
    ∃ e f o, Start P e f o ∧
    Repeats Q (KernelEdges (Build P e f o)) ∧
    Repeats Q (KernelEdges (Residue (Build P e f o))) ∧
    (∀ A, Flow.Channel P e A →
      Repeats Q (Flow.Contact A) ∧ Repeats Q (KernelEdges (Reconstitute A))) := by
  obtain ⟨e,f,o,j⟩ := (repeated_return h t).2.exists_state
  have s := j.1
  exact ⟨e,f,o,s,t.extend ⟨_,_,_,s,.inl rfl⟩,t.extend ⟨_,_,_,s,.inr (.inl rfl)⟩,
    fun _ v => ⟨t.extend ⟨_,_,_,s,.inr (.inr ⟨_,s.projects.mpr v,.inl rfl⟩)⟩,
      t.extend ⟨_,_,_,s,.inr (.inr ⟨_,s.projects.mpr v,.inr rfl⟩)⟩⟩⟩

theorem repeat_iff :
    Admissible Q ↔ ∀ P, Repeats Q P → Equivalent Q P ∧ ReturnLaws P :=
  ⟨fun h _ => repeated_return h,fun t => laws_iff.mp (t Q (fun _ h _ => h)).2⟩

#print axioms Next
#print axioms Repeats
#print axioms step_returns
#print axioms repeated_return
#print axioms Repeats.extend
#print axioms always_moves
#print axioms repeat_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
