import NativeOrbitReturnActions

/-! When a pencil has only two disjoint incidence rows, a slide transfers
decidability from one row to the other. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {K : X → X → X → Prop}
variable {e f o : X} {M : X → X → Prop}

theorem binary_shift
    (ax : ∀ t, Radial (Links K) e t → t=o ∨ SameRow (Links K) e t)
    (ro : Radial (Links K) e o)
    (apart : ¬ ∃ t, Links K e t ∧ Links K o t)
    (slide : Slide (Links K) f M) (me : M o e)
    (dec : ∀ t, Links K e t ∨ ¬ Links K e t)
    (alt : Links K e o ∨ (Links K e e ∧ Links K o o)) :
    ∀ t, Links K o t ∨ ¬ Links K o t := by
  have same {x y : X} (a : Links K e x ↔ Links K e y) (b : Links K o x ↔ Links K o y) :
      Same (Links K) e x y := by
    intro t rt
    have c : Links K t x ↔ Links K t y := by
      rcases ax t rt with rfl|row
      · exact b
      exact (row x).symm.trans (a.trans (row y))
    exact ⟨fun h => links_swap (c.mp (links_swap h)),fun h => links_swap (c.mpr (links_swap h))⟩
  have east {x : X} (h : Links K e x) (y : X) : Same (Links K) e x y ↔ Links K e y := by
    refine ⟨fun s => links_swap ((s e (.inl rfl)).mp (links_swap h)),fun k => ?_⟩
    exact same ⟨fun _ => k,fun _ => h⟩
      ⟨fun r => (apart ⟨x,h,r⟩).elim,fun r => (apart ⟨y,k,r⟩).elim⟩
  have other {x : X} (h : Links K o x) (y : X) : Same (Links K) e x y ↔ Links K o y := by
    refine ⟨fun s => links_swap ((s o ro).mp (links_swap h)),fun k => ?_⟩
    exact same ⟨fun r => (apart ⟨x,r,h⟩).elim,fun r => (apart ⟨y,r,k⟩).elim⟩
      ⟨fun _ => k,fun _ => h⟩
  intro t
  rcases alt with eo|⟨ee,oo⟩
  · obtain ⟨v,vt⟩ := slide.onto t
    have move := slide.compare (fun z => z o eo) me vt
    have eq := (east eo v).symm.trans (move.trans (other (links_swap eo) t))
    exact (dec v).imp eq.mp (fun n h => n (eq.mpr h))
  obtain ⟨w,tw⟩ := slide.total t
  have move := slide.compare (fun z => z e ee) me tw
  have eq := (other oo t).symm.trans (move.trans (east ee w))
  exact (dec w).imp eq.mpr (fun n h => n (eq.mp h))

#print axioms binary_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
