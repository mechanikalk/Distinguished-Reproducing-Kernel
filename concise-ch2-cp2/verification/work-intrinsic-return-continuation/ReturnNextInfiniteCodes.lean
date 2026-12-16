import ReturnNextInfiniteStep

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

/-- Encode consecutive entries by the head and tail projections of
    a pairing. Only existence of codes for finite prefixes is needed. -/
theorem nx_inf_prefix (unpack : Nat → Nat × Nat)
    (onto : ∀ a b, ∃ n, unpack n = (a,b)) :
    ∃ read : Nat → Nat → Nat, ∀ m (P : Nat → Nat → Prop),
      (∀ i, ∃ j, P i j) → ∃ n, ∀ i, i<m → P i (read n i) := by
  let R := Nat.rec (motive := fun _ => Nat → Nat) (fun n => (unpack n).1)
    (fun _ tail n => tail (unpack n).2)
  refine ⟨fun n i => R i n,?_⟩
  intro m
  induction m with
  | zero => exact fun _ _ => ⟨0,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ m ih =>
    intro P supply
    obtain ⟨j,h⟩ := supply 0
    obtain ⟨k,g⟩ := ih (fun i => P (i+1)) (fun _ => supply _)
    obtain ⟨n,eq⟩ := onto j k
    refine ⟨n,?_⟩
    intro i lt
    cases i with
    | zero =>
      change P 0 (unpack n).1
      rw [eq]
      exact h
    | succ i =>
      change P (i+1) (R i (unpack n).2)
      rw [eq]
      exact g i (Nat.lt_of_succ_lt_succ lt)

theorem nx_inf_codes_of (put : Nat → X) (onto : ∀ x, ∃ n, put n=x)
    (key : X × X → Nat) (get : Nat → X × X) (back : ∀ x, get (key x)=x)
    (unpack : Nat → Nat × Nat) (both : ∀ a b, ∃ n, unpack n = (a,b)) :
    ∃ C, nx_inf_codes X C := by
  obtain ⟨read,all⟩ := nx_inf_prefix unpack both
  refine ⟨fun n i => put (read n (key i)),?_⟩
  rintro I ⟨U,fin,eq⟩ F supply
  have bound : ∃ m, ∀ i, U i → key i < m := by
    refine fin (fun S => ∃ m, ∀ i, S i → key i < m) ⟨0,fun _ bad => bad.elim⟩ ?_
    rintro S a ⟨m,h⟩
    refine ⟨m+(key a+1),?_⟩
    rintro i (si|rfl)
    · exact Nat.lt_of_lt_of_le (h i si) (Nat.le_add_right _ _)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _)
  obtain ⟨m,limit⟩ := bound
  let P := fun k j => key (get k)=k → I (get k) → F (get k) (put j)
  have total (k) : ∃ j, P k j := by
    rcases Release.search fin (fun i => key i=k)
        (fun i _ => match Nat.decEq (key i) k with | .isTrue h => .inl h | .isFalse h => .inr h) with ⟨i,ui,ik⟩|no
    · have mem : I (get k) := ik ▸ ((back i).symm ▸ (eq i).mpr ui : I (get (key i)))
      obtain ⟨x,fx⟩ := supply _ mem
      obtain ⟨j,rfl⟩ := onto x
      exact ⟨j,fun _ _ => fx⟩
    exact ⟨0,fun yes mem => (no _ ((eq _).mp mem) yes).elim⟩
  obtain ⟨n,ok⟩ := all m P total
  refine ⟨n,?_⟩
  intro i hi
  have h := ok (key i) (limit i ((eq i).mp hi))
  unfold P at h
  rw [back i] at h
  exact h rfl hi

#print axioms nx_inf_prefix
#print axioms nx_inf_codes_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
