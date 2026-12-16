import GapEntry

/- Freeze a live observation at the first positive bit. All outputs are
   drawn from the original stream. No new choices of points are used. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral)
open PencilMoves (drawn_axis product_axis)

def stopAt (bits : Nat → Bool) : Nat → Nat :=
  Nat.rec 0 (fun n k => if bits k then k else n.succ)

theorem stop_cases (bits : Nat → Bool) (n : Nat) :
    stopAt bits n = n ∨ bits (stopAt bits n) = true := by
  cases n with
  | zero => exact .inl rfl
  | succ n =>
    change (if bits (stopAt bits n) then stopAt bits n else n.succ) = _ ∨
      bits (if bits (stopAt bits n) then stopAt bits n else n.succ) = true
    cases w : bits (stopAt bits n) with
    | false => exact .inl rfl
    | true => exact .inr w

theorem stop_fixed {bits : Nat → Bool} {n m : Nat} (yes : bits (stopAt bits n) = true)
    (le : n ≤ m) : stopAt bits m = stopAt bits n := by
  induction le with
  | refl => rfl
  | @step j lt ih =>
    change (if bits (stopAt bits j) then stopAt bits j else j.succ) = _
    rw [ih,yes]
    rfl

theorem stop_lower {bits : Nat → Bool} {n m : Nat} (free : stopAt bits n = n)
    (le : n ≤ m) : n ≤ stopAt bits m := by
  induction le with
  | refl => exact Nat.le_of_eq free.symm
  | @step j lt ih =>
    change n ≤ (if bits (stopAt bits j) then stopAt bits j else j.succ)
    cases bits (stopAt bits j) with
    | true => exact ih
    | false => exact Nat.le.step lt

theorem stopped_rapid (h : Three Q e f i) {U : Nat → X}
    (fast : PointRapid Q e f i U) (bits : Nat → Bool) :
    PointRapid Q e f i (fun n => U (stopAt bits n)) := by
  obtain ⟨C,enc,near⟩ := fast
  have ord := Basis.order_iff (Basis.basic_of_three h)
  refine ⟨fun n => C (stopAt bits n),fun n => enc _,?_⟩
  intro n l m hl hm
  have le := (ord _ _).mp hl
  have me := (ord _ _).mp hm
  rcases stop_cases bits n with free|yes
  · exact near n _ _ ((ord _ _).mpr (stop_lower free le)) ((ord _ _).mpr (stop_lower free me))
  · change NativeIncidenceDiagram.PointNear Q e f (C (stopAt bits l)) (C (stopAt bits m)) n
    rw [stop_fixed yes le,stop_fixed yes me]
    exact h.self_near _ _

theorem rapid_separation (h : Three Q e f i) {U : Nat → X}
    (fast : PointRapidTo Q e f i U x) (other : PointTends Q e f i U y) :
    Radial Q e x ∧ x=y := by
  obtain ⟨_,p,r,_,tests⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,enc,_⟩ := fast.1
  refine tests.separate p ho (zero_rapid h ho) fast other ?_
  intro n
  obtain ⟨t,_,draw⟩ := enc n
  exact drawn_axis r ⟨t,draw⟩

theorem stopped_output (h : Three Q e f i) {U : Nat → X}
    (live : PointRapidTo Q e f i U x) (bits : Nat → Bool) :
    ∃ y, PointRapidTo Q e f i (fun n => U (stopAt bits n)) y ∧
      Radial Q e y ∧ ((∀ n, bits n = false) → y=x) ∧
      (∀ n, bits n = true → y = U (stopAt bits n)) := by
  have fast := stopped_rapid h live.1 bits
  obtain ⟨y,lim⟩ := h.point.limits.finish fast
  have hit (n : Nat) (yes : bits n = true) : y = U (stopAt bits n) := by
    have keep : bits (stopAt bits n) = true := (stop_cases bits n).elim
      (fun eq => (congrArg bits eq).trans yes) id
    refine (rapid_separation h ⟨fast,lim⟩ ?_).2
    exact fun _ _ => ⟨n,fun m le => .inl (congrArg U (stop_fixed keep
      ((Basis.order_iff (Basis.basic_of_three h) n m).mp le)))⟩
  refine ⟨y,⟨fast,lim⟩,(rapid_separation h ⟨fast,lim⟩ lim).1,?_,hit⟩
  · intro never
    have free (n : Nat) : stopAt bits n = n := (stop_cases bits n).resolve_right
      (fun yes => Bool.noConfusion ((never _).symm.trans yes))
    refine (rapid_separation h ⟨fast,lim⟩ ?_).2
    intro c pos
    obtain ⟨N,tail⟩ := live.2 c pos
    refine ⟨N,?_⟩
    intro n le
    change U (stopAt bits n) = x ∨ NativeIncidenceDiagram.PointWithin Q e f i (U (stopAt bits n)) x c
    rw [free n]
    exact tail n le

theorem stopped_reading (h : Three Q e f i) {U : Nat → X}
    (live : PointRapidTo Q e f i U x) (apart : ∀ n, U n ≠ x) (bits : Nat → Bool) :
    ∃ y, PointRapidTo Q e f i (fun n => U (stopAt bits n)) y ∧
      Radial Q e y ∧ (y=x ↔ ∀ n, bits n = false) ∧
      (∀ n, bits n = true → y = U (stopAt bits n)) := by
  obtain ⟨y,run,ry,free,hit⟩ := stopped_output h live bits
  refine ⟨y,run,ry,⟨?_,free⟩,hit⟩
  intro eq n
  cases ob : bits n with
  | false => rfl
  | true => exact False.elim (apart _ ((hit n ob).symm.trans eq))

theorem limit_wlpo (h : Three Q e f i) {U : Nat → X}
    (live : PointRapidTo Q e f i U x) (apart : ∀ n, U n ≠ x) (bits : Nat → Bool) :
    (∀ n, bits n = false) ∨ ¬ (∀ n, bits n = false) := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,_,ry,test,_⟩ := stopped_reading h live apart bits
  have rx := (rapid_separation h live live.2).1
  exact (p.axis_split r ry rx).imp test.mp (fun ne hz => ne (test.mpr hz))

#print axioms stopAt
#print axioms stop_cases
#print axioms stop_fixed
#print axioms stop_lower
#print axioms stopped_rapid
#print axioms rapid_separation
#print axioms stopped_output
#print axioms stopped_reading
#print axioms limit_wlpo
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
