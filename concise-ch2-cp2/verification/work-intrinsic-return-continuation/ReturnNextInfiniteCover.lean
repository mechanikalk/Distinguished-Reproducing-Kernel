import ReturnNextInfiniteCodes

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {S T : X → Prop}

/-- A natural pairing is constructible independently of the model.
    Follow the diagonal traversal of Coding inside core Nat. -/
theorem nx_inf_packing :
    ∃ (pack : Nat → Nat → Nat) (unpack : Nat → Nat × Nat),
      ∀ a b, unpack (pack a b) = (a,b) := by
  let diag := Nat.rec (motive := fun _ => Nat) 0 (fun n d => d+n+1)
  let next := fun p : Nat × Nat => match p with
    | (a,0) => (0,a+1)
    | (a,b+1) => (a+1,b)
  let read := Nat.rec (motive := fun _ => Nat × Nat) (0,0) (fun _ t => next t)
  have walk (n i j : Nat) (h : read n = (0,j+i)) : read (n+i) = (i,j) := by
    induction i generalizing j with
    | zero => exact h
    | succ i ih =>
      have t : read n = (0,j+1+i) := h.trans
        (congrArg (fun a => (0,a)) (Nat.succ_add j i).symm)
      exact congrArg next (ih (j+1) t)
  have start (n : Nat) : read (diag n) = (0,n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have t := walk (diag n) n 0 (ih.trans
        (congrArg (fun a => (0,a)) (Nat.zero_add n).symm))
      exact congrArg next t
  exact ⟨fun a b => diag (b+a)+a,read,fun a b => walk _ a b (start (b+a))⟩


/-- In a countable presentation the finite test is equivalent to
    existence of a single infinite, exhaustive history from each
    nonempty finite starting state. -/
theorem nx_inf_iff (r : ReturnsAt K e f o)
    (put : Nat → X) (idx : X → Nat) (back : ∀ x, put (idx x)=x) :
    sy_table K ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) →
      ∃ A : Nat → X → Prop, A 0=S ∧ (∀ x, ∃ n, A n x) ∧
        ∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1)) := by
  obtain ⟨pack,unpack,undo⟩ := nx_inf_packing
  constructor
  · intro test S fs live
    have eq (a b : X) : a=b ∨ a≠b := by
      cases Nat.decEq (idx a) (idx b) with
      | isTrue h => exact .inl ((back a).symm.trans ((congrArg put h).trans (back b)))
      | isFalse h => exact .inr (fun g => h (congrArg idx g))
    have inv (x : X × X) :
        (put (unpack (pack (idx x.1) (idx x.2))).1,
         put (unpack (pack (idx x.1) (idx x.2))).2)=x := by
      rw [undo]
      exact Prod.ext (back x.1) (back x.2)
    obtain ⟨C,codes⟩ := nx_inf_codes_of put (fun x => ⟨idx x,back x⟩)
      (fun x => pack (idx x.1) (idx x.2)) (fun n => (put (unpack n).1,put (unpack n).2))
      inv unpack (fun a b => ⟨_,undo a b⟩)
    obtain ⟨A,start,grow⟩ := nx_inf_chain r test eq codes put fs live
    exact ⟨A,start,fun x => ⟨idx x+1,Eq.mp (congrArg (A (idx x+1)) (back x)) (grow (idx x)).2.2⟩,
      fun n => ⟨(grow n).1,(grow n).2.1⟩⟩
  intro histories
  apply (sy_table_growth r).mpr
  intro S fs live
  obtain ⟨A,start,_,grow⟩ := histories S fs live
  exact ⟨A 1,start ▸ (grow 0).2⟩

/-- Every finite substate of an exhaustive history is contained
    in one stage and in all later stages. -/
theorem nx_inf_capture (A : Nat → X → Prop) (cover : ∀ x, ∃ n, A n x)
    (grow : ∀ n, cl_larger K (A n) (A (n+1))) (fs : Batch S) :
    ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x := by
  have stays {m n : Nat} (lt : m ≤ n) (x : X) (h : A m x) : A n x := by
    induction lt with
    | refl => exact h
    | step _ ih => exact (grow _).2.1 _ (.inl ih)
  obtain ⟨U,fin,eq⟩ := fs
  have run : ∃ m, ∀ n, m ≤ n → ∀ x, U x → A n x := by
    refine fin (fun V => ∃ m, ∀ n, m ≤ n → ∀ x, V x → A n x)
      ⟨0,fun _ _ _ bad => bad.elim⟩ ?_
    rintro V a ⟨m,all⟩
    obtain ⟨j,h⟩ := cover a
    refine ⟨m+j,?_⟩
    rintro n lt x (hx|rfl)
    · exact all n (Nat.le_trans (Nat.le_add_right m j) lt) _ hx
    exact stays (Nat.le_trans (Nat.le_add_left j m) lt) _ h
  obtain ⟨m,all⟩ := run
  exact ⟨m,fun n lt x sx => all n lt x ((eq x).mp sx)⟩

#print axioms nx_inf_packing
#print axioms nx_inf_iff
#print axioms nx_inf_capture
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
