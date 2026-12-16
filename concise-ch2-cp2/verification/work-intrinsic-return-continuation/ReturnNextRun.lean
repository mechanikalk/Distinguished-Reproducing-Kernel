import ReturnNextStage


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

variable {L : X → X → X → Prop} {S T U V : X → Prop}
variable {put : Nat → X} {C : Nat → X × X → X}

/-- Construct both updates in one step. Their union keeps the
    original bound and has witnesses for both sets of labels. -/
def nx_next (K L : X → X → X → Prop) (e : X) (put : Nat → X)
    (C : Nat → X × X → X) (S : X → Prop) (p x : X) :=
  nx_inf_next K C S p x ∨ nx_inf_next K C (nx_prepare K L e put S) p x

theorem nx_advance (du : Partners K L e f o) (h : nx_return K L)
    (onto : ∀ x, ∃ n, put n=x) (split : ∀ a b : X, a=b ∨ a≠b) (codes : nx_inf_codes X C)
    (fs : Batch S) (live : ∃ z, S z) (p : X) :
    let T := nx_next K L e put C S p
    cl_larger K S T ∧ nx_stage K L S T ∧ T p := by
  have r := datum_returns_at du.1
  have test := (sy_table_iff r).mpr ((nx_full du).mp h)
  obtain ⟨ordinary,pt⟩ := nx_inf_step r test split codes fs live p
  obtain ⟨fu,inc⟩ := nx_prepared du onto fs
  obtain ⟨extra,_⟩ := nx_inf_step r test split codes fu ⟨e,.inl (.inr rfl)⟩ p
  exact ⟨nx_larger ordinary extra.1,nx_install du (fun _ s => .inl (.inl s))
    inc extra (fun _ g => .inr g),.inl pt⟩

/-- The enumeration schedules one additional point at each stage.
    All output and comparison requirements are met at the next stage. -/
theorem nx_run (du : Partners K L e f o) (h : nx_return K L)
    (idx : X → Nat) (back : ∀ x, put (idx x)=x) (fs : Batch S) (live : ∃ z, S z) :
    ∃ A : Nat → X → Prop, A 0=S ∧ (∀ x, ∃ n, A n x) ∧
      ∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1)) ∧ nx_stage K L (A n) (A (n+1)) := by
  obtain ⟨pack,unpack,undo⟩ := nx_inf_packing
  have onto (x : X) : ∃ n, put n=x := ⟨idx x,back x⟩
  have split (a b : X) : a=b ∨ a≠b := by
    cases Nat.decEq (idx a) (idx b) with
    | isTrue q => exact .inl ((back a).symm.trans ((congrArg put q).trans (back b)))
    | isFalse q => exact .inr (fun g => q (congrArg idx g))
  have inv (x : X × X) :
      (put (unpack (pack (idx x.1) (idx x.2))).1,
       put (unpack (pack (idx x.1) (idx x.2))).2)=x := by
    rw [undo]
    exact Prod.ext (back x.1) (back x.2)
  obtain ⟨D,codes⟩ := nx_inf_codes_of put onto
    (fun x => pack (idx x.1) (idx x.2)) (fun n => (put (unpack n).1,put (unpack n).2))
    inv unpack (fun a b => ⟨_,undo a b⟩)
  let A := Nat.rec (motive := fun _ => X → Prop) S
    (fun n U => nx_next K L e put D U (put n))
  have each (n) : Batch (A n) ∧ ∃ z, A n z := by
    induction n with
    | zero => exact ⟨fs,live⟩
    | succ n ih =>
      have advance := nx_advance du h onto split codes ih.1 ih.2 (put n)
      exact ⟨advance.1.1,_,advance.2.2⟩
  have step (n) := nx_advance du h onto split codes (each n).1 (each n).2 (put n)
  exact ⟨A,rfl,fun x => ⟨idx x+1,Eq.mp (congrArg (A (idx x+1)) (back x)) (step (idx x)).2.2⟩,
    fun n => ⟨(each n).1,(step n).1,(step n).2.1⟩⟩

#print axioms nx_next
#print axioms nx_advance
#print axioms nx_run
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
