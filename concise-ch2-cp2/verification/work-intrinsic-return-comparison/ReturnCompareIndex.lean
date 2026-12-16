import ReturnCompareBase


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- The unit already occurs on the diagonal of the constant row.
    Thus each iterate is a diagonal value, and consecutive iterates
    strictly increase by the diagonal growth theorem. -/
theorem rv_indices (r : ReturnsAt K e f o) :
    ∃ I : Nat → X → Prop, lim_sequence I ∧ I 0 e ∧
      (∀ n x, I n x → rv_tick K x) ∧ (∀ x, rv_tick K x → ∃ n, I n x) ∧
      (∀ n m x, I n x → I m x → n=m) ∧
      ∀ n x y, I n x → (I (n+1) y ↔ K x x y) := by
  have p := r.spine
  have anc := (Release.geometry r).2.1
  have pin := datum_functional r.datum
  let I := Nat.rec (motive := fun _ => X → Prop) (fun x => x=e)
    (fun _ old y => ∃ x, old x ∧ K x x y)
  have first : I 0 e := rfl
  have seq : lim_sequence I := by
    intro n
    induction n with
    | zero => exact ⟨e,first,fun _ h => h⟩
    | succ n ih =>
      obtain ⟨x,ix,only⟩ := ih
      obtain ⟨y,_,xy,_⟩ := Release.rises r x
      refine ⟨y,⟨x,ix,xy⟩,?_⟩
      rintro z ⟨a,ia,az⟩
      obtain rfl := only a ia
      exact pin _ _ _ _ az xy
  have step (n : Nat) (x y : X) (ix : I n x) : I (n+1) y ↔ K x x y := by
    refine ⟨?_,fun k => ⟨x,ix,k⟩⟩
    rintro ⟨a,ia,ay⟩
    obtain ⟨_,_,only⟩ := seq n
    exact (only a ia).trans (only x ix).symm ▸ ay
  have prior (n : Nat) (x : X) (ix : I n x) : ∃ a, K a a x := by
    cases n with
    | zero => exact ⟨o,(show x=e from ix).symm ▸ r.1.1 o⟩
    | succ n =>
      obtain ⟨a,_,ax⟩ := ix
      exact ⟨a,ax⟩
  have rise (n : Nat) (x y : X) (ix : I n x) (iy : I (n+1) y) :
      NormLess (Links K) e x y := by
    obtain ⟨a,ax⟩ := prior n x ix
    obtain ⟨b,c,ab,bc,_,_,lt⟩ := Release.rises r a
    have bx := pin _ _ _ _ ab ax
    have cy := pin _ _ _ _ (bx ▸ bc : K x x c) ((step n x y ix).mp iy)
    exact bx ▸ cy ▸ lt
  have climb {n m : Nat} (lt : n < m) :
      ∀ x y, I n x → I m y → NormLess (Links K) e x y := by
    change n+1 ≤ m at lt
    induction lt with
    | refl => exact rise n
    | @step j _ ih =>
      intro x y ix iy
      obtain ⟨z,iz,_⟩ := seq j
      exact norm_strict_left p anc (ih x z ix iz)
        ((norm_test p anc _ _).mp (rise j z y iz iy).1)
  refine ⟨I,seq,first,?_,?_,?_,step⟩
  · intro n x ix
    induction n generalizing x with
    | zero =>
      intro V base _
      exact (show x=e from ix).symm ▸ base o e r.1.1
    | succ n ih =>
      obtain ⟨a,ia,ax⟩ := ix
      intro V base next
      exact next a x (ih a ia V base next) ax
  · intro x tick
    apply tick (fun z => ∃ n, I n z)
    · exact fun _ b row => ⟨0,((datum_sound r.datum).constant b row).2⟩
    rintro a b ⟨n,ia⟩ ab
    exact ⟨n+1,a,ia,ab⟩
  intro n m x ix jx
  exact Nat.le_antisymm
    (Nat.le_of_not_gt fun lt => (climb lt x x jx ix).2 rfl)
    (Nat.le_of_not_gt fun lt => (climb lt x x ix jx).2 rfl)

#print axioms rv_indices
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
