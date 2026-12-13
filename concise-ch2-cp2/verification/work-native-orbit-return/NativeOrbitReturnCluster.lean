import NativeOrbitReturnActions

/-! An orientation carries each row to a row matching one of two axial rows.
The row at the unit has a decision procedure. A row matching the other
case cannot meet the second mark, since all its neighbors have equal rows. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Radial)

variable {X : Type} {K : X → X → X → Prop} {e o : X}

theorem cluster_decision
    (ax : ∀ t, Radial (Links K) e t → t=o ∨ SameRow (Links K) e t)
    (ro : Radial (Links K) e o) (apart : ¬ ∃ t, Links K e t ∧ Links K o t)
    (a : Orient K e) (d : ∀ t, Links K e t ∨ ¬ Links K e t)
    (ee : Links K e e) (oo : ¬ Links K o o)
    (unique : ∀ t u, Links K o t → Links K o u → SameRow (Links K) t u) :
    ∀ t, Links K o t ∨ ¬ Links K o t := by
  have oe : ¬ Links K o e := by
    intro h
    exact ro.elim (fun eq => oo (eq ▸ h)) (fun no => no ⟨e,ee,h⟩)
  intro t
  obtain ⟨y,⟨D,m,ty⟩,z,rz,row⟩ := a t
  obtain ⟨v,ov⟩ := m.1 o
  have b := Transport.links m
  rcases ax z rz with rfl|ez
  · right
    intro ot
    have hit := (row v).mpr ((b.edge ty ov).mp (links_swap ot))
    have rt : Radial (Links K) e t := by
      right
      rintro ⟨w,ew,tw⟩
      obtain ⟨u,wu⟩ := m.1 w
      obtain ⟨j,ej⟩ := m.1 e
      have h := (row u).mpr ((b.edge ty wu).mp tw)
      have vj := (unique u v h hit j).mp ((b.edge wu ej).mp (links_swap ew))
      exact apart ⟨e,ee,(b.edge ov ej).mpr vj⟩
    exact (ax t rt).elim (fun eq => oo (eq ▸ ot))
      (fun same => oe ((same _).mpr (links_swap ot) |> links_swap))
  have eq := (b.edge ty ov).trans ((ez v).trans (row v)).symm
  exact (d v).imp (fun h => links_swap (eq.mpr h)) (fun no h => no (eq.mp (links_swap h)))

#print axioms cluster_decision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
