import ReturnRigidGrowth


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

theorem rr_binary :
    rr_datum Q ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e) :=
  rr_equiv.trans dc_binary

/-- A single missing comparison pins the exceptional point across all
    reference choices, without asking that the two units agree. -/
theorem rr_unique (h : rb_constraints Q e o) (gap : ¬ Q a b) :
    Origin Q o ∧ (∀ y, Origin Q y ↔ y=o) ∧
    ∀ v w, rb_constraints Q v w → w=o := by
  have p : ¬ ∀ x y, Q x y := fun full => gap (full a b)
  obtain ⟨z,fix⟩ := rr_origin h ((rr_distinct h).mp p)
  have one (y : X) : Origin Q y ↔ y=o := by
    refine ⟨fun ny => (fix y).mp ?_,fun eq => eq.symm ▸ z⟩
    intro M N m v yv t
    exact ⟨fun hit => (ny t hit).elim,fun hit => ((sc_origin m yv).mp ny t hit).elim⟩
  exact ⟨z,one,fun _ w r => (one w).mp (rr_origin r ((rr_distinct r).mp p)).1⟩

/-- The growth test is on the original binary relation alone.
    The forward proof uses the stages of the recovered compact table. -/
theorem rr_strict :
    rr_datum Q ↔ ∃ e o, rb_constraints Q e o ∧
      ∃ S : Nat → X → Prop, S 0 o ∧ ∀ n,
        (∀ x, S n x → S (n+1) x) ∧
        ∃ y t, S (n+1) y ∧ Q y t ∧ ∀ x, S n x → ¬ Q x t := by
  constructor
  · rintro ⟨p,e,o,h⟩
    exact ⟨e,o,h,(rr_extension h).mp p⟩
  rintro ⟨e,o,h,s⟩
  exact ⟨(rr_extension h).mpr s,e,o,h⟩

theorem rr_readback (h : rb_constraints Q e o) (neq : e≠o) (n : Nat) (x : X) :
    let A := Dual Q e true
    let B := dc_rebuild Q e
    (rr_trace A o n x ↔ rr_trace B o n x) ∧
    (Growth.Stage A n x ↔ Growth.Stage B n x) := by
  obtain ⟨g,c⟩ := rr_previous h neq
  obtain ⟨_,l,_,_,agree⟩ := dc_outcome g c
  have b := (dc_exact g c).1
  induction n generalizing x with
  | zero =>
    exact ⟨Iff.rfl,fun z y hit => z y ((l _ _).mp ((b _ _).mpr hit)),
      fun z y hit => z y ((b _ _).mp ((l _ _).mpr hit))⟩
  | succ n ih =>
    exact ⟨exists_congr (fun a => and_congr (ih a).1 (agree _ _ _)),
      or_congr (ih x).2 (exists_congr fun a => exists_congr fun d =>
        and_congr (ih a).2 (and_congr (ih d).2 (agree _ _ _)))⟩

/-- Reading the table from the interior preserves every recorded
    comparison in every finite stage and gives the same diagonal index. -/
theorem rr_history (h : rb_constraints Q e o) (neq : e≠o) (n : Nat) :
    let A := Dual Q e true
    let B := dc_rebuild Q e
    (∀ x y z, Growth.Seen A (Growth.Stage A n) x y z ↔
      Growth.Seen B (Growth.Stage B n) x y z) ∧
    ∃ x y t, rr_trace B o n x ∧ rr_trace B o (n+1) y ∧
      Growth.Seen B (Growth.Stage B (n+1)) x x y ∧ Q y t ∧
      (∀ a, Growth.Stage B n a → ¬ Q a t) ∧
      (∀ m z, rr_trace B o m z → (Q z t ↔ m=n+1)) := by
  obtain ⟨g,c⟩ := rr_previous h neq
  obtain ⟨_,_,_,_,agree⟩ := dc_outcome g c
  have same (i : Nat) (a b d : X) :
      Growth.Seen (Dual Q e true) (Growth.Stage (Dual Q e true) i) a b d ↔
      Growth.Seen (dc_rebuild Q e) (Growth.Stage (dc_rebuild Q e) i) a b d :=
    and_congr (rr_readback h neq i a).2 (and_congr (rr_readback h neq i b).2
      (and_congr (rr_readback h neq i d).2 (agree a b d)))
  obtain ⟨_,_,x,y,t,hx,hy,_,seen,_,yt,off,test⟩ := rr_growth h neq n
  exact ⟨same n,x,y,t,(rr_readback h neq n x).1.mp hx,
    (rr_readback h neq (n+1) y).1.mp hy,(same (n+1) x x y).mp seen,yt,
    fun a ha => off a ((rr_readback h neq n a).2.mpr ha),
    fun m z hz => test m z ((rr_readback h neq m z).1.mpr hz)⟩

#print axioms rr_binary
#print axioms rr_unique
#print axioms rr_strict
#print axioms rr_readback
#print axioms rr_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
