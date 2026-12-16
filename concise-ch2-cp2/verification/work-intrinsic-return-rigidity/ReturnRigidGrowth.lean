import ReturnRigidIndex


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

/-- All earlier comparisons are retained. The next diagonal row is
    a new observable even relative to the whole preceding stage. -/
theorem rr_growth (h : rb_constraints Q e o) (neq : e≠o) (n : Nat) :
    let K := Dual Q e true
    let S := Growth.Stage K
    (∀ m, m ≤ n → ∀ x y z, Growth.Seen K (S m) x y z → Growth.Seen K (S (n+1)) x y z) ∧
    (∀ x y z, S n x → S n y → S n z →
      (Growth.Seen K (S (n+1)) x y z ↔ Growth.Seen K (S n) x y z)) ∧
    ∃ x y t, rr_trace K o n x ∧ rr_trace K o (n+1) y ∧ S n x ∧
      Growth.Seen K (S (n+1)) x x y ∧ ¬ Range.Hull K (S n) y ∧
      Q y t ∧ (∀ a, S n a → ¬ Q a t) ∧
      (∀ m z, rr_trace K o m z → (Q z t ↔ m=n+1)) := by
  obtain ⟨g,c⟩ := rr_previous h neq
  have k := (dc_outcome g c).1
  have z := rr_support g c
  obtain ⟨x,hx,_⟩ := rr_value g c n
  obtain ⟨y,_,xy,_⟩ := (ir_read g c).2 x x
  have hy : rr_trace (Dual Q e true) o (n+1) y := ⟨x,hx,xy⟩
  have sx := (rr_max k z n hx).1
  obtain ⟨t,yt,off⟩ := rr_probe h neq n hy
  refine ⟨?_,(ir_growth k n).1,x,y,t,hx,hy,sx,⟨.inl sx,.inl sx,(rr_max k z _ hy).1,xy⟩,
    rr_outside k z n hy,yt,off,fun _ _ hz => rr_index h neq hz hy yt⟩
  rintro m le a b v ⟨sa,sb,sv,ab⟩
  exact ⟨.inl (rr_stage_le le sa),.inl (rr_stage_le le sb),.inl (rr_stage_le le sv),ab⟩

/-- Existence of a strictly extending sequence of observed rows can
    replace nonuniversality. The whole sequence is constructed as a
    relation, including the observations that distinguish its steps. -/
theorem rr_extension (h : rb_constraints Q e o) :
    (¬ ∀ x y, Q x y) ↔
    ∃ S : Nat → X → Prop, S 0 o ∧ ∀ n,
      (∀ x, S n x → S (n+1) x) ∧
      ∃ y t, S (n+1) y ∧ Q y t ∧ ∀ x, S n x → ¬ Q x t := by
  constructor
  · intro proper
    have neq := (rr_distinct h).mp proper
    obtain ⟨g,c⟩ := rr_previous h neq
    refine ⟨Growth.Stage (Dual Q e true),rr_support g c,?_⟩
    intro n
    obtain ⟨_,_,_,y,t,_,_,_,seen,_,yt,off,_⟩ := rr_growth h neq n
    exact ⟨fun _ hx => .inl hx,y,t,seen.2.2.1,yt,off⟩
  rintro ⟨S,so,step⟩ full
  obtain ⟨_,_,t,_,_,off⟩ := step 0
  exact off o so (full o t)

/-- Nonuniversality forces a countably infinite incidence pattern.
    All pairs of witnesses for two different indices are separated. -/
theorem rr_matching (h : rb_constraints Q e o) :
    (¬ ∀ x y, Q x y) ↔
    ∃ A B : Nat → X → Prop,
      (∀ n, ∃ x t, A n x ∧ B n t) ∧
      (∀ n x y, A n x → A n y → x=y) ∧
      ∀ n m x t, A n x → B m t → (Q x t ↔ n=m) := by
  constructor
  · intro proper
    have neq := (rr_distinct h).mp proper
    obtain ⟨g,c⟩ := rr_previous h neq
    let A := fun n : Nat => rr_trace (Dual Q e true) o (n+1)
    refine ⟨A,fun m t => ∃ y, A m y ∧ Q y t,?_,?_,?_⟩
    · intro n
      obtain ⟨x,hx,_⟩ := rr_value g c (n+1)
      obtain ⟨t,xt,_⟩ := rr_probe h neq n hx
      exact ⟨x,t,hx,x,hx,xt⟩
    · intro n x y hx hy
      obtain ⟨_,_,pin⟩ := rr_value g c (n+1)
      exact (pin _ hx).trans (pin _ hy).symm
    rintro n m x t hx ⟨y,hy,yt⟩
    exact (rr_index h neq hx hy yt).trans ⟨Nat.succ.inj,congrArg Nat.succ⟩
  rintro ⟨A,B,both,_,test⟩ full
  obtain ⟨x,_,ax,_⟩ := both 0
  obtain ⟨_,t,_,bt⟩ := both 1
  exact Nat.noConfusion ((test _ _ _ _ ax bt).mp (full x t))

#print axioms rr_growth
#print axioms rr_extension
#print axioms rr_matching
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
