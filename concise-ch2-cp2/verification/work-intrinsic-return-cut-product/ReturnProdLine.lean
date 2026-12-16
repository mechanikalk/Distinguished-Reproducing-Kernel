import ReturnProdSix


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
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- The two sets of genuine diagonal readings agree exactly, even
    though their inputs need different squared radii. -/
theorem pm_same_values (h : rf_law (Links K) e o) (r : ReturnsAt K e f o)
    (obs : rf_observe (Links K) e K L) (d : X) :
    (∃ x, K x x d) ↔ ∃ y, UnitInterior (Links K) y ∧ L y y d := by
  have partner := ((rf_seen (rf_forward h).1).mp obs).2
  exact (Temperature.ball_range r d).trans
    (exists_congr fun y => and_congr Iff.rfl (partner y y d).symm)

/-- Taking just the differences of the readings and iterating is
    sufficient. Quantify over all difference-closed predicates, so
    there is no imported notion of generation by an additive group. -/
theorem pm_diagonal_line (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L) (x : X) :
    (Adjoint (Links K) e f x x ↔
      ∀ U : X → Prop, (∀ i j k, U i → U k → Plus (Links K) e f i j k → U j) →
        (∀ y b, K y y b → U b) → U x) ∧
    (Adjoint (Links K) e f x x ↔
      ∀ U : X → Prop, (∀ i j k, U i → U k → Plus (Links K) e f i j k → U j) →
        (∀ y b, UnitInterior (Links K) y → L y y b → U b) → U x) := by
  have p := s.1.spine
  let V := fun z => Adjoint (Links K) e f z z
  have diff : ∀ i j k, V i → V k → Plus (Links K) e f i j k → V j :=
    fun _ _ _ a b c => norm_fixed_gap p a b c
  have compact : ∀ y b, K y y b → V b :=
    fun _ _ cell => norm_square_fixed p (Temperature.diagonal r cell).1
  have interior : ∀ y b, UnitInterior (Links K) y → L y y b → V b := by
    intro y b inside cell
    obtain ⟨z,kz⟩ := (pm_same_values h r obs b).mpr ⟨y,inside,cell⟩
    exact compact z b kz
  exact ⟨⟨fun fx _ sub c => pm_diagonal_span h s r obs sub (.inl c) x fx,
    fun all => all V diff compact⟩,⟨fun fx _ sub c => pm_diagonal_span h s r obs sub (.inr c) x fx,
    fun all => all V diff interior⟩⟩

theorem pm_fold_line (p : rf_solution Q e K L) (h : rf_law (Links K) e o)
    (s : Start (Links K) e f o) (r : ReturnsAt K e f o) (n m : Nat) :
    fold_record K n (fold_record L m (
      (∀ d, (∃ x, K x x d) ↔ ∃ y, UnitInterior (Links K) y ∧ L y y d) ∧
      (∀ U : X → Prop, (∀ i j k, U i → U k → Plus (Links K) e f i j k → U j) →
        ((∀ x b, K x x b → U b) ∨ (∀ x b, UnitInterior (Links K) x → L x x b → U b)) →
          ∀ x, Adjoint (Links K) e f x x → U x) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp p))
  obtain ⟨_,_,k,l⟩ := (rf_selection (rf_exist.mpr ⟨_,_,_,(rf_again p).1⟩)).mp (rf_again p).1
  have obs : rf_observe (Links K) e K L := (rf_seen (rf_forward h).1).mpr ⟨k,l⟩
  apply (fold n _).1.mpr
  apply (fold m _).2.mpr
  exact ⟨pm_same_values h r obs,fun _ sub side => pm_diagonal_span h s r obs sub side,fold⟩

#print axioms pm_same_values
#print axioms pm_diagonal_line
#print axioms pm_fold_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
