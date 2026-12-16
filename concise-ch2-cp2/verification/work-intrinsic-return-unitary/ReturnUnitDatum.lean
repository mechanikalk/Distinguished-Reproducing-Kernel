import ReturnUnitCentral
import ReturnUnitRestore
import ReturnUnitLocal

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

/-- The product comparison is made on the given incidence Q, before
choosing a reference, displacement or column motion. For the latter we
ask that an input has only one output row and that one edge survives. -/
def uc_datum (Q : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧
  (∀ H J, sc_pair Q H H → sc_pair Q J J → co_overlap Q H J) ∧
  ∃ e o D M, LineMotion Q D ∧
    (∀ x y z, D x y → D x z → SameRow Q y z) ∧
    (∃ x y u v, D x u ∧ D y v ∧ Q x y ∧ Q u v) ∧
    uc_base (ProbeHit Q D) e o M

/-- The statement with all witnesses fixed. First recover the column
symmetry, then transport the product tests, then derive all the returns. -/
theorem uc_marked (sym : ∀ x y, Q x y → Q y x) :
    ((∀ H J, sc_pair Q H H → sc_pair Q J J → co_overlap Q H J) ∧
      LineMotion Q D ∧ (∀ x y z, D x y → D x z → SameRow Q y z) ∧
      (∃ x y u v, D x u ∧ D y v ∧ Q x y ∧ Q u v) ∧
      uc_base (ProbeHit Q D) e o M) ↔
    sc_pair Q D D ∧ mt_process (ProbeHit Q D) e o M := by
  constructor
  · rintro ⟨test,l,rows,keep,g⟩
    have d := uc_local sym l rows keep g
    exact ⟨d,uc_equivalent.mp ((uc_before sym d g).mp test)⟩
  rintro ⟨d,t⟩
  have h := uc_equivalent.mpr t
  have g := h.1
  obtain ⟨_,_,_,_,_,trial⟩ := g.2.2.2.2
  obtain ⟨_,_,_,_,⟨k,_,ek⟩,_⟩ := co_ref trial (mt_ne g.2.1 (g.2.2.1 e (.inl rfl)))
  obtain ⟨u,eu⟩ := d.1.1 e
  obtain ⟨v,kv⟩ := d.1.1 k
  exact ⟨(uc_before sym d g).mpr h,d.1,fun _ _ _ xy xz => sc_row d xy xz,
    ⟨e,k,u,v,eu,kv,ek,(d.2.2 eu kv).mp ek⟩,g⟩

theorem uc_exact : uc_datum Q ↔ mt_datum Q := by
  constructor
  · rintro ⟨sym,test,e,o,D,M,l⟩
    exact ⟨sym,e,o,D,M,(uc_marked sym).mp ⟨test,l⟩⟩
  rintro ⟨sym,e,o,D,M,t⟩
  obtain ⟨test,l⟩ := (uc_marked sym).mpr t
  exact ⟨sym,test,e,o,D,M,l⟩

theorem uc_solution : uc_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K) :=
  uc_exact.trans mt_solution

theorem uc_equation {L : X → X → X → Prop} :
    rf_solution Q e K L ↔
      (∃ o D M, (∀ x y, Q x y → Q y x) ∧
        (∀ H J, sc_pair Q H H → sc_pair Q J J → co_overlap Q H J) ∧
        LineMotion Q D ∧ (∀ x y z, D x y → D x z → SameRow Q y z) ∧
        (∃ x y u v, D x u ∧ D y v ∧ Q x y ∧ Q u v) ∧
        uc_base (ProbeHit Q D) e o M) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  apply mt_equation.trans
  apply and_congr _ Iff.rfl
  apply exists_congr
  intro O
  apply exists_congr
  intro T
  apply exists_congr
  intro U
  exact ⟨fun t => ⟨t.1,(uc_marked t.1).mpr t.2⟩,fun t => ⟨t.1,(uc_marked t.1).mp t.2⟩⟩

#print axioms uc_datum
#print axioms uc_marked
#print axioms uc_exact
#print axioms uc_solution
#print axioms uc_equation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
