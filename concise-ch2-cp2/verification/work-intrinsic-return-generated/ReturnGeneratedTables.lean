import ReturnGeneratedValues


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


open Concise.FieldModel
variable {G H : Type} [Base G] [Base H]
variable {P : G → X → Prop} {a₁ a₂ a₃ : G}
variable {C D' : Y → Y → Y → Prop}

/-- On a generated pair of inputs both outputs are also generated,
    and their comparison is forced by the unique scalar comparison. -/
theorem ge_output (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (sign : Bool)
    (m : ge_match Q e f o R E F O T)
    (u : Agree K (Dual Q e sign)) (v : Agree C (Dual R E sign))
    (xi : T x I) (yj : T y J) : ∃ z w, K x y z ∧ C I J w ∧ T z w := by
  have eq := ge_match_agreement h s t m (ge_pair_match h s k t)
  obtain ⟨α,i,i'⟩ := (eq _ _).mp xi
  obtain ⟨β,j,j'⟩ := (eq _ _).mp yj
  obtain ⟨z,l⟩ := ge_total h s (ge_label sign α β)
  obtain ⟨w,l'⟩ := ge_total k t (ge_label sign α β)
  exact ⟨z,w,(u x y z).mpr (ge_evaluate h s sign i j l),
    (v I J w).mpr (ge_evaluate k t sign i' j' l'),(eq _ _).mpr ⟨_,l,l'⟩⟩

theorem ge_carry (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (sign : Bool)
    (m : ge_match Q e f o R E F O T)
    (u : Agree K (Dual Q e sign)) (v : Agree C (Dual R E sign)) :
    ir_carry T K C := by
  have eq := ge_match_agreement h s t m (ge_pair_match h s k t)
  intro x y z i j w xi yj zw
  obtain ⟨α,a,a'⟩ := (eq _ _).mp xi
  obtain ⟨β,b,b'⟩ := (eq _ _).mp yj
  obtain ⟨γ,c,c'⟩ := (eq _ _).mp zw
  constructor
  · intro p
    have l := (ge_value_iff h s sign a b).mp ((u _ _ _).mp p)
    have r := ge_read_inj h s c l
    exact (v _ _ _).mpr (ge_evaluate k t sign a' b' (r ▸ c'))
  intro p
  have l := (ge_value_iff k t sign a' b').mp ((v _ _ _).mp p)
  have r := ge_read_inj k t c' l
  exact (u _ _ _).mpr (ge_evaluate h s sign a b (r ▸ c))

theorem ge_tables (h : rf_law Q e o) (s : Start Q e f o) (u : rf_observe Q e K L)
    (k : rf_law R E O) (t : Start R E F O) (v : rf_observe R E C D') :
    ∃ T, ge_match Q e f o R E F O T ∧
      (∀ W, ge_match Q e f o R E F O W → ∀ x y, T x y ↔ W x y) ∧
      ir_carry T K C ∧ ir_carry T L D' ∧
      (∀ {x y i j}, T x i → T y j →
        (∃ z w, K x y z ∧ C i j w ∧ T z w) ∧
        (∃ z w, L x y z ∧ D' i j w ∧ T z w)) := by
  obtain ⟨a,b⟩ := ((rf_signed h).2.2.2.2 _ _).mp u
  obtain ⟨c,d⟩ := ((rf_signed k).2.2.2.2 _ _).mp v
  have m := ge_pair_match h s k t
  exact ⟨_,m,fun _ w => ge_match_agreement h s t m w,
    ge_carry h s k t true m a c,ge_carry h s k t false m b d,
    fun i j => ⟨ge_output h s k t true m a c i j,ge_output h s k t false m b d i j⟩⟩

#print axioms ge_output
#print axioms ge_carry
#print axioms ge_tables
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
