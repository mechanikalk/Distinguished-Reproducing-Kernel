import RowObservation
import RowAreaObserve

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

theorem rax_literal (w : rw_marked Q e o f M D P) :
    Concise.ContactInput.observe Q e K L ↔ rax_observe Q e K L := by
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let blank (x : X) := ∀ t, ¬ Q x t
  let along (x y : X) := row x y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let same (k x y : X) := ∀ t, along k t → (Q x t ↔ Q y t)
  let quiet (k y : X) := ∀ t, along k t → ¬ Q y t
  let step (x y u : X) := ∀ k, quiet k y → same k x u
  let test (B : X → X → Prop) :=
    (∀ x y u, step x y u → B x y → B u y) ∧
    (∀ x y v, step y x v → B x y → B x v) ∧
    ∀ x y, B x x → B y y
  let link (x y u v : X) := ∀ B, test B → B x y → B u v
  let read (T : X → X → Prop) (x z : X) :=
    ∀ k u v, T x u → T k v → link z k u v
  let cycle (Z : X → X → X → X → Prop) (x t : X) :=
    ∃ k i u v, Q i k ∧ Q u k ∧ Z x k i u ∧ Z t k u v ∧ row v i
  let action (Z : X → X → X → X → Prop) (x y v z : X) :=
    ∃ u, Z x y v u ∧ read (Z x y) u z
  let inverse (T : X → X → Prop) (z : X) :=
    (blank z ∧ read T e z) ∨ read T z e
  let allowed (Z : X → X → X → X → Prop) :=
    ∀ o, blank o →
    ((∀ x y v, ∃ u, Z x y v u) ∧
     (∀ k x a y v u b, ¬ blank k → Z x y v u → Z a y v b →
       same k x a → same k u b) ∧
     (∀ y v u, Z o y v u → row u v) ∧
     (∀ x y v k u t, Z x y v u → Z y x k t → (Q u k ↔ Q v t))) ∧
     ∀ n z, cycle Z e n → Z n e e z → blank z

  have same_iff (k x y : X) : same k x y ↔ Same Q k x y := rw_same w.1
  have quiet_iff (k x : X) : quiet k x ↔ sx_quiet Q k x := by
    constructor
    · exact fun p z g => p z (rw_line.mpr (rw_align g))
    intro p z hz xz
    obtain ⟨u,hu,xu⟩ := rw_hit w.1 hz xz
    exact p u hu xu
  have step_iff (x y u : X) : step x y u ↔ ev_step Q x y u :=
    ⟨fun p k q => (same_iff _ _ _).mp (p k ((quiet_iff _ _).mpr q)),
     fun p k q => (same_iff _ _ _).mpr (p k ((quiet_iff _ _).mp q))⟩
  have test_iff (B : X → X → Prop) : test B ↔ ev_test Q B := by
    constructor
    · intro p
      exact ⟨fun i j k h => p.1 i j k ((step_iff _ _ _).mpr h),
        fun i j k h => p.2.1 i j k ((step_iff _ _ _).mpr h),p.2.2⟩
    intro p
    exact ⟨fun i j k h => p.1 i j k ((step_iff _ _ _).mp h),
      fun i j k h => p.2.1 i j k ((step_iff _ _ _).mp h),p.2.2⟩
  have edges (x y u v : X) : link x y u v ↔ ev_link Q x y u v :=
    ⟨fun p B h => p B ((test_iff _).mpr h),fun p B h => p B ((test_iff _).mp h)⟩
  have probes {T U : X → X → Prop} (d : ∀ i j, T i j ↔ U i j) (x z : X) :
      read T x z ↔ rf_reproduce Q U x z := by
    constructor
    · intro h k i j a b
      exact (edges _ _ _ _).mp (h k i j ((d _ _).mpr a) ((d _ _).mpr b))
    intro h k i j a b
    exact (edges _ _ _ _).mpr (h ((d _ _).mp a) ((d _ _).mp b))
  have active (Z : X → X → X → X → Prop) (x y v z : X) :
      action Z x y v z ↔ rf_action Q Z x y v z := by
    have p := probes (T := Z x y) (U := Z x y) (fun _ _ => Iff.rfl)
    constructor
    · rintro ⟨u,h,j⟩
      exact ⟨u,h,fun a b => (p u z).mp j a b⟩
    rintro ⟨u,h,j⟩
    exact ⟨u,h,(p u z).mpr j⟩
  have opposite (Z : X → X → X → X → Prop) (x y z : X) :
      (∃ t, cycle Z x t ∧ inverse (action Z t y) z) ↔ rf_partner Q Z e x y z := by
    constructor
    · rintro ⟨t,c,i⟩
      refine ⟨t,c,?_⟩
      have p := probes (active Z t y)
      rcases i with ⟨b,h⟩|h
      · exact .inl ⟨b,fun j k => (p e z).mp h j k⟩
      exact .inr (fun j k => (p z e).mp h j k)
    rintro ⟨t,c,i⟩
    refine ⟨t,c,?_⟩
    have p := probes (active Z t y)
    rcases i with ⟨b,h⟩|h
    · exact .inl ⟨b,(p e z).mpr h⟩
    exact .inr ((p z e).mpr h)
  have accept (Z : X → X → X → X → Prop) : allowed Z ↔ rax_admits Q e Z := by
    constructor
    · intro h u b
      obtain ⟨⟨t,g,m,j⟩,c⟩ := h u b
      exact ⟨⟨t,fun a l r i => (same_iff _ _ _).mp
        (g _ _ _ _ _ _ _ a l r ((same_iff _ _ _).mpr i)),fun i => m _ _ _ i,
        fun p q => j _ _ _ _ _ _ p q⟩,c⟩
    intro h u b
    obtain ⟨⟨t,g,m,j⟩,c⟩ := h u b
    exact ⟨⟨t,fun _ _ _ _ _ _ _ a l r i => (same_iff _ _ _).mpr
      (g a l r ((same_iff _ _ _).mp i)),fun _ _ _ i => m i,
      fun _ _ _ _ _ _ p q => j p q⟩,c⟩
  constructor
  · rintro ⟨Z,t,k,l⟩
    exact ⟨Z,(accept Z).mp t,fun x y z => (k x y z).trans (probes (active Z x y) e z),
      fun x y z => (l x y z).trans (opposite Z x y z)⟩
  rintro ⟨Z,t,k,l⟩
  exact ⟨Z,(accept Z).mpr t,fun x y z => (k x y z).trans (probes (active Z x y) e z).symm,
    fun x y z => (l x y z).trans (opposite Z x y z).symm⟩

#print axioms rax_literal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
