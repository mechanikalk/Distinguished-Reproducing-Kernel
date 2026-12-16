import ReturnInducedStrict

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

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}

open Concise.FiniteGrid

/-- The same proposition can be read through both levels of the restriction.
Every occurrence of a type parameter in that proposition is retained. -/
theorem idc_four (h : rf_solution Q e K L) (k : rf_solution R E C D')
    (n m i j : Nat) (P : Prop) :
    fold_record K n (fold_record L m (fold_record C i (fold_record D' j P))) ↔ P :=
  ⟨fun a => fold_read j _ (fold_read i _ (fold_read m _ (fold_read n _ a))),
    fun p => cf_register _ (cf_register P p _ _ _ _ _ k i j) _ _ _ _ _ h n m⟩

/-- A closed, finite incidence question, asked first in the whole plane and
then in the subplane, has different answers. Either pair of tables can record
the whole assertion including the reading rule, at arbitrary depths. -/
theorem idc_recorded_gap :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) (U : X → Prop) (a : U e),
      let R := idc_rel Q U
      let A := idc_table K U
      let B := idc_table L U
      rf_solution Q e K L ∧ rf_solution R ⟨e,a⟩ A B ∧ (∃ x, ¬ U x) ∧
      ∀ n m i j,
        fold_record K n (fold_record L m (fold_record A i (fold_record B j (
          Concise.ContactInput.datum Q ∧ Concise.ContactInput.datum R ∧
          test Q ∧ ¬ test R ∧
          (∀ (p q : Nat), ¬ fold_record A p (fold_record B q (test R))) ∧
          (∀ (p q : Nat), fold_record A p (fold_record B q (test Q))) ∧
          (∀ (p q r s : Nat) (P : Prop),
            fold_record A p (fold_record B q (fold_record K r (fold_record L s P))) ↔ P))))) := by
  obtain ⟨X,K,L,e,f,o,S,h,hit,yes⟩ := large_history
  obtain ⟨u,v,_,_,a,_,_,⟨x,_,_,_,_,_,_,bad,_⟩,miss,_⟩ := idc_strict h yes hit
  have j := h.2.2.2.1
  refine ⟨X,Links K,e,K,L,idc_core (Links K) e f o,idc_unit _ _ _ _,j,a,⟨x,bad⟩,?_⟩
  intro n m p q
  exact (idc_four j a n m p q _).mpr ⟨u,v,yes,miss,
    fun i l r => miss (fold_read l _ (fold_read i _ r)),
    cf_register _ yes _ _ _ _ _ a,idc_four a j⟩

#print axioms idc_four
#print axioms idc_recorded_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
