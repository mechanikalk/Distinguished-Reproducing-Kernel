import ReturnFibrePhase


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

/-- Moving one label yields unit factors escaping every finite set.
    The fixed parameters advance by the unit after each collision. -/
theorem fr_infinite (r : ReturnsAt K e f o) (at' : Adjoint (Links K) e f a t)
    (ne : a≠t) {U : X → Prop} (fin : FiniteSites U)
    (unit : ∀ u, U u → UnitFactor (Links K) e f u) :
    ∃ v, UnitFactor (Links K) e f v ∧ ¬ U v := by
  let Q := Links K
  obtain ⟨p,anc,ab,_⟩ := geometry r
  let P := fun A : X → Prop => (∀ u, A u → UnitFactor Q e f u) →
    ∀ i, Adjoint Q e f i i → ∃ c v, Adjoint Q e f c c ∧ NormBelow Q e f i c ∧
      UnitFactor Q e f v ∧ (∃ k l, Plus Q e f a c k ∧ Plus Q e f t c l ∧ Times Q e f v l k) ∧
      ¬ A v
  have init : P (fun _ => False) := by
    intro _ i fi
    obtain ⟨v,uv,read⟩ := fr_phase p ab at' ne fi
    exact ⟨i,v,fi,norm_refl p fi.1,uv,read,fun h => h⟩
  have step : ∀ A b, P A → ¬ A b → P (fun u => A u ∨ u=b) := by
    intro A b ih _ all i fi
    have old := ih (fun u au => all u (.inl au))
    obtain ⟨c,v,fc,ic,uv,read,fresh⟩ := old i fi
    rcases axis_split p uv.radial (all b (.inr rfl)).radial with eq|diff
    · subst b
      obtain ⟨j,cj⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin fc.1 (.inl rfl)
      have le : NormBelow Q e f c j := ⟨e,unit_square p,cj⟩
      obtain ⟨d,w,fd,jd,uw,other,free⟩ := old j (fc.add p (adjoint_unit p) cj cj)
      refine ⟨d,w,fd,norm_trans p anc ic (norm_trans p anc le jd),uw,other,?_⟩
      rintro (aw|eq)
      · exact free aw
      subst w
      obtain rfl := fr_phase_inj p at' ne fc fd read other
      exact (norm_strict p cj).mpr p.unit (norm_antisymm p le jd)
    exact ⟨c,v,fc,ic,uv,read,fun h => h.elim fresh diff⟩
  obtain ⟨_,v,_,_,uv,_,fresh⟩ := fin P init step unit e (adjoint_unit p)
  exact ⟨v,uv,fresh⟩

#print axioms fr_infinite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
