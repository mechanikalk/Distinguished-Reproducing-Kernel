import ReturnRawRepeat
import ReturnRawDistinct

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

variable {L : X → X → X → Prop}

theorem raw_clean (h : rf_solution Q e K L) : ∀ x, ¬ Links K x x := by
  have v := ev_solution_iff.mp (rf_solution_iff.mp h)
  obtain ⟨_,_,_,m,_⟩ := po_sound v
  exact fun x k => uf_clean m x (((po_outputs v).1 x x).mpr k)

/-- Both compact incidences satisfy the same bare datum. No change
of the reference or displacement can alter the distinction. Each
frame quantifier has a witness supplied by the datum itself. -/
theorem raw_separation :
    ∃ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop),
      Concise.ContactInput.datum Q ∧ Concise.ContactInput.datum R ∧
      (∀ x, ¬ Q x x) ∧ (∀ y, ¬ R y y) ∧
      (∀ e o M, sgl_frame Q e o M → ¬ raw_three Q e M) ∧
      (∀ a b N, sgl_frame R a b N → raw_three R a N) ∧
      ¬ ∃ G, Bridge Q R G := by
  obtain ⟨X,Y,K,_,C,_,_,_,_,_,_,_,_,_,h,j,gap⟩ := raw_histories
  obtain ⟨a,b,miss,hit,no⟩ := gap (Links K) (Links C) (.inl rfl) (.inl rfl)
  have p := raw_clean h.2.2.2.1
  have q := raw_clean j.2.2.2.1
  exact ⟨X,Y,Links K,Links C,a,b,p,q,fun _ _ _ f t => miss ((raw_three_compact a f (p _)).mpr t),
    fun _ _ _ f => (raw_three_compact b f (q _)).mp hit,
    fun ⟨G,g⟩ => no ⟨G,.inl g⟩⟩

#print axioms raw_clean
#print axioms raw_separation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
