import JointEntry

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
variable {e f o : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn PolarCode Ordered Positive ScriptSign
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

local notation "V" => (Rc × Rc)
local notation "W" => (Rc × Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "mul" => polar_code_mul
local notation "add" => polar_code_add
local notation "neg" => polar_code_neg
local notation "star" => polar_code_star

variable {c : Bool}

/-- Each step records both the verified unit reading and the fact
    that it survives in every nonempty radial fixed state. -/
def fold_record (K : X → X → X → Prop) (n : Nat) (P : Prop) : Prop :=
  Nat.rec (motive := fun _ => Prop) P (fun _ A => Range.Early K (VerifiedBit K A)) n

/-- Read back through any number of layers. No return assumption
    is available at this stage. -/
theorem fold_read (n : Nat) (P : Prop) (h : fold_record K n P) : P := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨_,_,bit,unit,_⟩ := h
    obtain ⟨_,label,u⟩ := bit.2.mpr unit
    exact ih (label.2.mpr u)

/-- At a returned table there is no loss in the other direction. -/
theorem fold_write (r : ReturnsAt K e f o) (n : Nat) (P : Prop) (hp : P) :
    fold_record K n P := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    exact (Range.early_iff r _).mpr ((r.source.verified _).mpr ih)

theorem fold_iff (r : ReturnsAt K e f o) (n : Nat) (P : Prop) :
    fold_record K n P ↔ P := ⟨fold_read n P,fold_write r n P⟩

/-- Retrieve all twelve conjuncts of the original three-part Start
    separately. Exact agreement with Build is the thirteenth claim. -/
theorem fold_source (n : Nat) :
    let Q := Links K
    let R := fold_record K n
    ReturnsAt K e f o ↔
      R (Origin Q o) ∧ R (¬ Origin Q e) ∧
      R (∀ a x, Radial Q e a → Q a x → Q x a) ∧ R (DistinctAxis Q e) ∧
      R (Detects Q e f) ∧ R (ExchangeAxes Q e f) ∧ R (Homogeneous Q e) ∧
      R (∃ M, Slide Q f M ∧ M o e) ∧ R (∀ x, ∃ a, Radial Q e a ∧ NativeIncidencePlane.Same Q e a x) ∧
      R (WeakPivotMoves Q e o) ∧ R (Commute Q) ∧ R (ContactUnit Q e) ∧
      R (Agree K (Build Q e f o)) := by
  intro Q R
  constructor
  · intro r
    have m : RealizesTable Q e f o K := ⟨r.datum,datum_links r.datum⟩
    obtain ⟨⟨s,c,t⟩,ag⟩ := start_realizes.mp m
    have put := fold_write r n
    exact ⟨put _ s.origin,put _ s.unit,put _ (fun _ _ h a => s.reverse h a),
      put _ s.axis,put _ s.detect,put _ s.exchange,put _ s.orbits,put _ s.slide,
      put _ s.read,put _ s.move,put _ c,put _ t,put _ ag⟩
  rintro ⟨a,b,c,d,g,h,i,j,k,l,m,u,v⟩
  have read (p : Prop) (hp : R p) : p := fold_read n p hp
  have start : Start Q e f o :=
    ⟨⟨read _ a,read _ b,fun {_ _} => read _ c _ _,read (DistinctAxis Q e) d,read (Detects Q e f) g,read (ExchangeAxes Q e f) h,
      read _ i,read _ j,read _ k,read _ l⟩,read _ m,read _ u⟩
  exact datum_returns_at (start_realizes.mpr ⟨start,read _ v⟩).1

theorem fold_start (n : Nat) :
    ReturnsAt K e f o ↔ fold_record K n (Start (Links K) e f o) ∧
      fold_record K n (Agree K (Build (Links K) e f o)) := by
  constructor
  · intro r
    have m : RealizesTable (Links K) e f o K := ⟨r.datum,datum_links r.datum⟩
    obtain ⟨st,ag⟩ := start_realizes.mp m
    exact ⟨fold_write r n _ st,fold_write r n _ ag⟩
  rintro ⟨st,ag⟩
  have h := (start_realizes (Q:=Links K) (K:=K) (e:=e) (f:=f) (o:=o)).mpr
    ⟨fold_read n _ st,fold_read n _ ag⟩
  exact datum_returns_at h.1

/-- The recovery rule itself may be recorded and read back on
    exactly the same table, to any finite depth. -/
theorem fold_rules (r : ReturnsAt K e f o) (n : Nat) :
    fold_record K n (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P) ∧
    fold_record K n (∀ m : Nat, ReturnsAt K e f o ↔
      fold_record K m (Start (Links K) e f o) ∧
      fold_record K m (Agree K (Build (Links K) e f o))) :=
  ⟨fold_write r n _ (fold_iff r),fold_write r n _ fold_start⟩
/-- The six simultaneous tests can be recorded separately, and
    reassembled into both conclusions without a return hypothesis. -/
theorem fold_selection (n : Nat) :
    let R := fold_record K n
    (ReturnsAt K e f o ∧ script_sign_history K) ↔
      R (DiagonalClosed (Links K) K e f o) ∧
      R (∀ a b, K e e a → K e e b → a=b) ∧
      R (joint_bound K e f o) ∧ R (¬ Temperature.Decays K e f 1 1) ∧
      R (positive_four K e f o) ∧
      R (∀ x, ∃ (i j : Nat) (w : X), 0 < j ∧ j+j < i+i+1 ∧
        Temperature.Response K e f x (i+i+1) (j+j) w) := by
  intro R
  constructor
  · intro h
    obtain ⟨a,b,d,f,g,u⟩ := joint_selection.mp h
    have put := fold_write h.1 n
    exact ⟨put _ a,put _ b,put _ d,put _ f,put _ g,put _ u⟩
  rintro ⟨a,b,d,t,g,u⟩
  exact joint_selection.mpr ⟨fold_read n _ a,fold_read n _ b,fold_read n _ d,
    fold_read n _ t,fold_read n _ g,fold_read n _ u⟩

/-- An unconditional witness for the original presentation and the
    recovery rules at all finite depths. No script premise is needed. -/
theorem fold_exists :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ script_sign_history K ∧ ¬ Repeat.Law K e f o ∧
      ∀ n, fold_record K n (Start (Links K) e f o) ∧
        fold_record K n (Agree K (Build (Links K) e f o)) ∧
        fold_record K n (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P) ∧
        fold_record K n (∀ m : Nat, ReturnsAt K e f o ↔
          fold_record K m (Start (Links K) e f o) ∧
          fold_record K m (Agree K (Build (Links K) e f o))) := by
  obtain ⟨X,K,e,f,o,_,_,r,hist,miss⟩ := joint_exists
  refine ⟨X,K,e,f,o,r,hist,miss,?_⟩
  intro n
  obtain ⟨s,k⟩ := (fold_start n).mp r
  exact ⟨s,k,fold_rules r n⟩

#print axioms fold_record
#print axioms fold_read
#print axioms fold_write
#print axioms fold_iff
#print axioms fold_source
#print axioms fold_start
#print axioms fold_rules
#print axioms fold_selection
#print axioms fold_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
