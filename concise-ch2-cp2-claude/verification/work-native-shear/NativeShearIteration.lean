import NativeShearClosure

/-! Allow changes of mark between steps. The second sign uses the pole-sensitive incidence test. Neither the iteration nor its generating steps have a numeric index. -/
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
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def ColumnStep (Q P : X → X → Prop) :=
  ∃ e f o K, Reconstructs Q e f o K ∧
    (P = KernelEdges K ∨ P = TableEdges (ReverseValue Q e K) ∨
     ∃ A, OneColumn Q e f A ∧
       (P = Flow.Contact A ∨ P = KernelEdges (FromColumn A) ∨ P = TableEdges (ColumnPartner A)))

def ColumnSteps (Q P : X → X → Prop) :=
  ∀ B : (X → X → Prop) → Prop, B Q → (∀ U V, B U → ColumnStep U V → B V) → B P

theorem Reconstructs.other_edges (h : Reconstructs Q e f o K) :
    Equivalent Q (TableEdges (ReverseValue Q e K)) := by
  have s := (direct_dual.mp h).1
  have a := table_edges s.1.spine s.from_contact ((commute_abelian s.1.spine).mp s.2.1) false
  exact fun x y => (a x y).trans (h.both.2.2.table x y).symm

theorem step_edges (h : ColumnStep Q P) : Equivalent Q P := by
  obtain ⟨e,f,o,K,k,t⟩ := h
  rcases t with rfl|rfl|⟨A,v,rfl|rfl|rfl⟩
  · exact k.both.1
  · exact k.other_edges
  · exact (column_recovery k v).1
  · exact fun x y => (k.both.1 x y).trans ((from_column k v).edges x y).symm
  exact fun x y => (k.other_edges x y).trans ((column_recovery k v).2.2.2.2.2.1.table x y).symm

theorem steps_edges (h : ColumnSteps Q P) : Equivalent Q P :=
  h (Equivalent Q) (fun _ _ => Iff.rfl) fun _ _ g t x y => (g x y).trans (step_edges t x y)

theorem step_again (h : ColumnSteps Q P) (t : ColumnStep P U) : ColumnSteps Q U :=
  fun _ a g => g _ _ (h _ a g) t

theorem restart_columns (h : Reconstructs Q e f o K) (m : ColumnSteps Q P) :
    ColumnState P e f o K ∧ ColumnSteps Q (KernelEdges K) ∧
      ColumnSteps Q (TableEdges (ReverseValue P e K)) ∧
    ∀ A, OneColumn P e f A → ColumnSteps Q (Flow.Contact A) ∧
      ColumnSteps Q (KernelEdges (FromColumn A)) ∧ ColumnSteps Q (TableEdges (ColumnPartner A)) := by
  have r := h.under (steps_edges m)
  exact ⟨column_state.mpr r,step_again m ⟨_,_,_,_,r,.inl rfl⟩,
    step_again m ⟨_,_,_,_,r,.inr (.inl rfl)⟩,fun _ v =>
    ⟨step_again m ⟨_,_,_,_,r,.inr (.inr ⟨_,v,.inl rfl⟩)⟩,
     step_again m ⟨_,_,_,_,r,.inr (.inr ⟨_,v,.inr (.inl rfl)⟩)⟩,
     step_again m ⟨_,_,_,_,r,.inr (.inr ⟨_,v,.inr (.inr rfl)⟩)⟩⟩⟩

#print axioms ColumnStep
#print axioms ColumnSteps
#print axioms Reconstructs.other_edges
#print axioms step_edges
#print axioms steps_edges
#print axioms step_again
#print axioms restart_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
