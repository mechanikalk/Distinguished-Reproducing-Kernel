import TransportScalar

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

/-- Both examples have the full complex decomposition, the change of
    chart, the same reconstruction rule, the cubic and its partner.
    The second example cannot send all its scalars to the first in a
    way preserving the unit and both operations. -/
theorem ty_gap :
    ∃ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop) (e o : X) (E O : Y)
      (K L : X → X → X → Prop) (U V : Y → Y → Y → Prop),
      ty_common Q e o K L ∧ ty_common R E O U V ∧
      ¬ tx_root Q e o ∧ tx_root R E O ∧
      ¬ ty_twice Q e K ∧ ty_twice R E U ∧
      (∀ F, ¬ ty_map R E O Q e o F) ∧
      pure_record K (pure_record L (¬ tx_root Q e o)) ∧
      pure_record U (pure_record V (tx_root R E O)) := by
  obtain ⟨X,Y,Q,R,e,o,_,_,_,_,E,O,_,_,_,_,w,n,miss,hit⟩ := tx_pair
  have a := ty_build w
  have b := ty_build n
  exact ⟨X,Y,Q,R,e,o,E,O,_,_,_,_,a,b,miss,hit,
    fun p => miss ((ty_visible w (tl_pair w)).mp p),(ty_visible n (tl_pair n)).mpr hit,
    fun _ h => miss (ty_send n h hit),(au_both (au_build w)).mpr miss,
    (au_both (au_build n)).mpr hit⟩

/-- The statement that every solution must have this cube root is
    refuted by an inhabited solution, as is the opposite generalization. -/
theorem ty_independent :
    (¬ ∀ (X : Type) (Q : X → X → Prop) e o K L, ty_common Q e o K L → tx_root Q e o) ∧
    (¬ ∀ (X : Type) (Q : X → X → Prop) e o K L, ty_common Q e o K L → ¬ tx_root Q e o) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,b,miss,hit,_⟩ := ty_gap
  exact ⟨fun p => miss (p _ _ _ _ _ _ a),fun p => p _ _ _ _ _ _ b hit⟩

#print axioms ty_gap
#print axioms ty_independent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
