import ReturnOrbitObserve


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

/-- Keep any reversal-invariant observation shared by the old
    samples in a represented orbit. New orbits are unrestricted. -/
def ro_keep (Q : X → X → Prop) (A B : X → Prop) :=
  ∀ S, ro_blind Q S → ∀ a, A a →
    (∀ M N, sc_pair Q M N → ∀ x, A x → M a x → S x) →
    ∀ M N, sc_pair Q M N → ∀ y, B y → M a y → S y

theorem ro_any (law : ro_law Q) (A B : X → Prop) : ro_keep Q A B := by
  intro S s a aa old M N m y _ ay
  exact law _ s _ _ m _ _ ay (old _ _ (sc_refl Q) a aa rfl)

/-- Singletons already test the full rule, using just one new point. -/
theorem ro_two :
    ro_law Q ↔ ∀ a b, ro_keep Q (fun x => x=a) (fun x => x=a ∨ x=b) := by
  refine ⟨fun g _ _ => ro_any g _ _,?_⟩
  intro g S s M N m a b ab sa
  apply g a b _ s a rfl _ M N m b (.inr rfl) ab
  exact fun _ _ _ _ h _ => h.symm ▸ sa

/-- Every observation at the initial sample persists throughout
    its orbit. Only coverage of that orbit is needed. -/
theorem ro_propagate (A : Nat → X → Prop) (init : ∀ x, A 0 x ↔ x=e)
    (grow : ∀ n x, A n x → A (n+1) x)
    (keep : ∀ n, ro_keep Q (A n) (A (n+1)))
    (cover : ∀ M N, sc_pair Q M N → ∀ x, M e x → ∃ n, A n x) :
    ∀ S, ro_blind Q S → S e → ∀ M N, sc_pair Q M N → ∀ x, M e x → S x := by
  intro S s se
  have old (n : Nat) : A n e ∧ ∀ M N, sc_pair Q M N → ∀ x, A n x → M e x → S x := by
    induction n with
    | zero =>
      exact ⟨(init e).mpr rfl,fun _ _ _ x h _ => ((init x).mp h).symm ▸ se⟩
    | succ n h => exact ⟨grow n _ h.1,keep n _ s e h.1 h.2⟩
  intro M N m x ex
  obtain ⟨n,h⟩ := cover M N m x ex
  exact (old n).2 M N m x h ex

#print axioms ro_keep
#print axioms ro_any
#print axioms ro_two
#print axioms ro_propagate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
