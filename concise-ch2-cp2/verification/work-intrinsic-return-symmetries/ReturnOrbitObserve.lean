import ReturnNextEntry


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

/-- Forward and inverse images of this set agree under each paired
    symmetry of the incidence graph. No marks or labels occur here. -/
def ro_blind (Q : X → X → Prop) (S : X → Prop) :=
  ∀ M N, sc_pair Q M N → ∀ x, (∃ y, M x y ∧ S y) ↔ (∃ z, M z x ∧ S z)

/-- Invariance under reversal suffices for invariance under transport. -/
def ro_law (Q : X → X → Prop) :=
  ∀ S, ro_blind Q S → ∀ M N, sc_pair Q M N → ∀ x y, M x y → S x → S y

variable {S : X → Prop}

theorem ro_inverse (m : sc_pair Q M N) : sc_pair Q (Reverse M) (Reverse N) := by
  have rev {T} (t : LineMotion Q T) : LineMotion Q (Reverse T) :=
    ⟨t.2.1,t.1,fun h k => (t.2.2 h k).symm⟩
  exact ⟨rev m.1,rev m.2.1,fun h g => (m.2.2 h g).symm⟩

/-- Even for relational motions and intuitionistic logic, equal images
    force a reading to be well defined on incidence rows. -/
theorem ro_rows (s : ro_blind Q S) (row : SameRow Q x y) (sx : S x) : S y := by
  let T := fun a b => a=b ∨ a=x ∧ b=y
  have m : sc_pair Q T Eq := by
    refine ⟨⟨fun a => ⟨a,.inl rfl⟩,fun b => ⟨b,.inl rfl⟩,?_⟩,(sc_refl Q).1,?_⟩
    · rintro a b (rfl|⟨rfl,rfl⟩) k
      · exact Iff.rfl
      constructor
      · rintro ⟨c,h,t⟩
        exact ⟨c,h,fun i => (t i).trans (row i)⟩
      rintro ⟨c,h,t⟩
      exact ⟨c,h,fun i => (t i).trans (row i).symm⟩
    rintro a b c d h rfl
    rcases h with rfl|⟨rfl,rfl⟩
    · exact Iff.rfl
    exact row _
  obtain ⟨z,h,sz⟩ := (s _ _ m y).mpr ⟨x,.inr ⟨rfl,rfl⟩,sx⟩
  exact h.elim (fun e => e.symm ▸ sz) (fun g => g.1.symm ▸ sx)

theorem ro_shift (s : ro_blind Q S) (m : sc_pair Q M N) (xy : M x y) (yz : M y z)
    (sx : S x) : S z := by
  obtain ⟨w,yw,sw⟩ := (s _ _ m y).mpr ⟨x,xy,sx⟩
  exact ro_rows s (sc_row m yw yz) sw

theorem ro_blind_iff :
    ro_blind Q S ↔ ∀ M N, sc_pair Q M N → ∀ x y z, M x y → M y z → S x → S z := by
  refine ⟨fun s _ _ m _ _ _ => ro_shift s m,?_⟩
  intro h M N m y
  constructor
  · rintro ⟨z,yz,sz⟩
    obtain ⟨x,xy⟩ := m.1.2.1 y
    exact ⟨x,xy,h _ _ (ro_inverse m) z y x yz xy sz⟩
  rintro ⟨x,xy,sx⟩
  obtain ⟨z,yz⟩ := m.1.1 y
  exact ⟨z,yz,h _ _ m x y z xy yz sx⟩

#print axioms ro_blind
#print axioms ro_law
#print axioms ro_inverse
#print axioms ro_rows
#print axioms ro_shift
#print axioms ro_blind_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
