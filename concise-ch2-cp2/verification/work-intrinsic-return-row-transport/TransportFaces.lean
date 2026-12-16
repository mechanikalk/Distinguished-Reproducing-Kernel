import TransportLiteral
import TransportVolume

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

open Concise.ContactInput

theorem tl_faces (w : rw_marked Q e o f M D P) :
    Concise.ContactInput.readings Q e K L ↔
      (∀ x y z, K x y z ↔ tv_forward Q e x y z) ∧
      (∀ x y z, L x y z ↔ tv_backward Q e x y z) := by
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
  let opposite (x t : X) := ∃ n, blank n ∧ shiftBy Q x t n
  let push (x y v d : X) :=
    ∃ b, ((Q e e ∧ row b y) ∨ (¬ Q e e ∧ opposite y b)) ∧ variation Q b x v d
  let back (T : X → X → Prop) (z : X) := (blank z ∧ read T e z) ∨ read T z e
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
  have shift (x y i j : X) : push x y i j ↔ tv_push Q e x y i j := by
    constructor
    · rintro ⟨b,s,t⟩
      refine ⟨b,?_,(tl_variation w).mp t⟩
      rcases s with s|⟨a,n,o',m⟩
      · exact .inl s
      exact .inr ⟨a,n,o',(tl_add w).mp m⟩
    rintro ⟨b,s,t⟩
    refine ⟨b,?_,(tl_variation w).mpr t⟩
    rcases s with s|⟨a,n,o',m⟩
    · exact .inl s
    exact .inr ⟨a,n,o',(tl_add w).mpr m⟩
  have rev (x y z : X) : back (push x y) z ↔ rf_inverse Q (tv_push Q e x y) e z := by
    have h := probes (shift x y)
    constructor
    · rintro (⟨oz,r⟩|r)
      · exact .inl ⟨oz,(h e z).mp r⟩
      exact .inr ((h z e).mp r)
    rintro (⟨oz,r⟩|r)
    · exact .inl ⟨oz,(h e z).mpr r⟩
    exact .inr ((h z e).mpr r)
  have inv (x y z : X) : (∃ t, opposite x t ∧ back (push t y) z) ↔
      tv_backward Q e x y z := by
    constructor
    · rintro ⟨t,⟨n,o',p⟩,h⟩
      exact ⟨t,n,o',(tl_add w).mp p,(rev _ _ _).mp h⟩
    rintro ⟨t,n,o',p,h⟩
    exact ⟨t,⟨n,o',(tl_add w).mpr p⟩,(rev _ _ _).mpr h⟩
  constructor
  · rintro ⟨k,l⟩
    exact ⟨fun x y z => (k x y z).trans (probes (shift x y) e z),
      fun x y z => (l x y z).trans (inv x y z)⟩
  rintro ⟨k,l⟩
  exact ⟨fun x y z => (k x y z).trans (probes (shift x y) e z).symm,
    fun x y z => (l x y z).trans (inv x y z).symm⟩

theorem tl_formula (w : rw_marked Q e o f M D P) :
    Concise.ContactInput.readings Q e K L ↔
      (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
      (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  apply Iff.trans (tl_faces w)
  constructor
  · rintro ⟨k,l⟩
    exact ⟨fun x y z => (k x y z).trans (tv_compact w),
      fun x y z => (l x y z).trans (tv_partner w)⟩
  rintro ⟨k,l⟩
  exact ⟨fun x y z => (k x y z).trans (tv_compact w).symm,
    fun x y z => (l x y z).trans (tv_partner w).symm⟩

theorem tl_compute (h : rows Q) :
    ∃ e o f M D P, rw_marked Q e o f M D P ∧
      (∀ K L, Concise.ContactInput.readings Q e K L ↔
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z)) ∧
      (∀ x y, (∃ z, tv_forward Q e x y z ∧ ∀ t, tv_forward Q e x y t → SameRow Q t z) ∧
        (∃ z, tv_backward Q e x y z ∧ ∀ t, tv_backward Q e x y t → SameRow Q t z)) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  refine ⟨e,o,f,M,D,P,w,fun _ _ => tl_formula w,?_⟩
  intro x y
  obtain ⟨⟨z,p,r⟩,⟨t,s,u⟩⟩ := ac_total w x y
  exact ⟨⟨z,(tv_compact w).mpr p,fun _ g => r _ ((tv_compact w).mp g)⟩,
    ⟨t,(tv_partner w).mpr s,fun _ g => u _ ((tv_partner w).mp g)⟩⟩

#print axioms tl_faces
#print axioms tl_formula
#print axioms tl_compute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
