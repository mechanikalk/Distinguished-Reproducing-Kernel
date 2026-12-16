import NativeIncidenceHeightState

/-! Two scalar coordinates classify incidence rows. Exact return fixes the unit and scale on the same table. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

theorem OrbitSource.two_coordinates (s : OrbitSource K e f o) :
    let Q := Links K
    (∀ x, ∃ a b, Grid Q e f a b x) ∧
    (∀ a b, Radial Q e a → Radial Q e b → ∃ x, Grid Q e f a b x) ∧
    (∀ a b c d x y, Grid Q e f a b x → Grid Q e f c d y →
      (SameRow Q x y ↔ a=c ∧ b=d)) ∧
    (∀ x, Same Q e o x → Same Q f o x → x=o) := by
  have p := s.site.2.2
  refine ⟨p.cover,fun _ _ => p.incidence.make p.moves,?_,?_⟩
  · intro a b c d x y gx gy
    refine ⟨p.incidence.coords p.moves gx gy,?_⟩
    rintro ⟨rfl,rfl⟩
    exact p.labels gx gy
  intro x ex fx
  exact p.pin (fun u hit => p.origin u ((p.separate ex fx u).mpr hit))

theorem WholeComparison.unit_and_axes (h : WholeComparison K) :
    let Q := Links K
    NativeIncidenceDiagram.Plane Q ∧ ∃ e f o, ReturnsAt K e f o ∧
      (∀ a, AtUnit K a ↔ a=e) ∧ (∀ a b k, ReturnsAt K a b k → k=o ∧ a=e) ∧
      (∀ c, (∀ x y z, K x y z → ∃ w, Times Q e f c z w ∧ K x y w) ↔ c=e) ∧
      (∀ x, ∃ a b, Grid Q e f a b x) ∧
      (∀ a b, Radial Q e a → Radial Q e b → ∃ x, Grid Q e f a b x) ∧
      (∀ a b c d x y, Grid Q e f a b x → Grid Q e f c d y →
        (SameRow Q x y ↔ a=c ∧ b=d)) ∧
      (∀ x, Same Q e o x → Same Q f o x → x=o) := by
  obtain ⟨p,e,f,o,r,u,n,v⟩ := h.exact_geometry
  exact ⟨p,e,f,o,r,u,n,v,r.source.two_coordinates⟩

#print axioms OrbitSource.two_coordinates
#print axioms WholeComparison.unit_and_axes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
