import ReturnInteriorFixed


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

variable {S T U : X → Prop}

/-- The input states may be infinite or stationary. It suffices to
    visit every name at least once along a single chain. -/
theorem it_history (r : ReturnsAt K e f o) (nb : ¬ Origin (Links K) b)
    (be : Range.Precedes K b e) (A : Nat → X → Prop) (cover : ∀ x, ∃ n, A n x)
    (step : ∀ n, it_step K (it_below K b) (A n) (A (n+1))) : it_law K := by
  have stays {i j : Nat} (le : i ≤ j) {x : X} (hx : A i x) : A j x := by
    induction le with
    | refl => exact hx
    | step _ ih => exact (step _).1 _ (.inl ih)
  apply it_fixed.mpr
  refine cl_exact.mpr ⟨datum_full r.datum,it_three r nb be ?_⟩
  intro x y
  obtain ⟨i,ie⟩ := cover e
  obtain ⟨j,jx⟩ := cover x
  obtain ⟨k,ky⟩ := cover y
  exact ⟨_,_,stays (Nat.le_trans (Nat.le_add_right i j) (Nat.le_add_right (i+j) k)) ie,
    stays (Nat.le_trans (Nat.le_add_left j i) (Nat.le_add_right (i+j) k)) jx,
    stays (Nat.le_add_left k (i+j)) ky,step (i+j+k)⟩

theorem it_two_steps (r : ReturnsAt K e f o)
    (one : cl_larger K S T) (two : cl_larger K T U) :
    cl_larger K S U ∧ ∀ b, it_step K (it_below K b) S U := by
  have sub := two.2.1
  have old (x) (xt : T x) := sub x (.inl xt)
  constructor
  · obtain ⟨_,keep,y,top,fresh,F,get,only,sep,read⟩ := one
    refine ⟨two.1,fun x hx => old x (keep x hx),y,top,fresh,F,get,only,sep,?_⟩
    intro i a hit
    obtain ⟨l,m,ta,out,s,t,ts,tt,rest⟩ := read i a hit
    exact ⟨l,m,old a ta,out,s,t,old s ts,old t tt,rest⟩
  intro b
  obtain ⟨keep,copy⟩ := it_install r one b
  refine ⟨fun x hx => sub x (keep x hx),?_⟩
  intro c seen
  obtain ⟨a,h,s,t,ta,th,ts,tt,tc,rest⟩ := copy c seen
  exact ⟨a,h,s,t,sub a ta,sub h th,sub s ts,sub t tt,sub c tc,rest⟩

/-- Sampling every second state retains exhaustive coverage.
    The same sequence works simultaneously for all open balls. -/
theorem it_even (r : ReturnsAt K e f o) (A : Nat → X → Prop)
    (cover : ∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x)
    (steps : ∀ n, cl_larger K (A n) (A (n+1))) :
    ∃ B : Nat → X → Prop, B 0 = A 0 ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → B n x) ∧
      ∀ n, cl_larger K (B n) (B (n+1)) ∧ ∀ b, it_step K (it_below K b) (B n) (B (n+1)) := by
  let idx : Nat → Nat := fun n => 2*n
  have high (n : Nat) : n ≤ idx n := by
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih => exact Nat.le.step (Nat.succ_le_succ ih)
  refine ⟨fun n => A (idx n),rfl,?_,fun n =>
    it_two_steps r (steps (idx n)) (steps (idx n+1))⟩
  intro S fs
  obtain ⟨m,rest⟩ := cover S fs
  exact ⟨m,fun n ge => rest _ (Nat.le_trans ge (high n))⟩

#print axioms it_history
#print axioms it_two_steps
#print axioms it_even
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
