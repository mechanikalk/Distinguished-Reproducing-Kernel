import NativeOrbitReturnFrame

/-! A recognized diagonal expansion returns precisely when the scan succeeds and
the unit diagonal has only one label. A single cell with a generated factor
larger than one can also distinguish all the candidate powers. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open Projective (Mark)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o x y t u v a b z k j d : X}

theorem minimal_links_iff :
    MinimalReturn (Links K) K e f o ↔ ReturnsAt K e f o :=
  (minimal_observed_iff.trans observed_recognized_iff).trans
    ⟨fun v => datum_returns_at v.1,fun r => ⟨r.datum,datum_links r.datum⟩⟩

theorem diagonal_return_iff (g : DiagonalClosed (Links K) K e f o) :
    ReturnsAt K e f o ↔ HasReturn (Links K) K e f o ∧
      ∀ u v, K e e u → K e e v → u=v := by
  constructor
  · intro r
    exact ⟨(minimal_links_iff.mpr r).1.2,datum_functional r.datum e e⟩
  rintro ⟨h,one⟩
  refine minimal_links_iff.mp ⟨⟨g,h⟩,?_⟩
  intro L l sub
  obtain ⟨v,lv,_⟩ := l.2
  exact (g.subset l.1).mpr fun u ku => (one u v ku (sub e e v lv)).symm ▸ lv

#print axioms minimal_links_iff
#print axioms diagonal_return_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
