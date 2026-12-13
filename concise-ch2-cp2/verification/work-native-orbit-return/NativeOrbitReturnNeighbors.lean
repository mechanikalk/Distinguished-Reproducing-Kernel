import NativeOrbitReturnPath

/-! The swap fixes the row of the marked point. Its neighbors agree on both
axes, so the orbit equation makes their entire rows agree. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed
open NativeIncidencePlane (Radial Same)
variable {X : Type} {K : X → X → X → Prop} {e f o : X}

variable {B : X → Prop}

theorem cluster_neighbors (g : PathEquation K e f o B)
    (ax : ∀ t, Radial (Links K) e t → t=o ∨ SameRow (Links K) e t)
    (ro : Radial (Links K) e o) (apart : ¬ ∃ t, Links K e t ∧ Links K o t)
    (sw : TableSwap K e f) (lo : Same (Links K) f o e)
    (ee : Links K e e) (oo : ¬ Links K o o) :
    ∀ t u, Links K o t → Links K o u → SameRow (Links K) t u := by
  have oe : ¬ Links K o e := by
    intro h
    exact ro.elim (fun eq => oo (eq ▸ ee)) (fun no => no ⟨e,ee,h⟩)
  have ofe := lo f (.inl rfl)
  have ef : ¬ Links K e f := fun h => apart ⟨f,h,ofe.mpr h⟩
  have high : Same (Links K) e o f := by
    intro t rt
    rcases ax t rt with rfl|row
    · exact ⟨fun h => (oo h).elim,fun h => (ef (ofe.mp (links_swap h))).elim⟩
    exact ⟨fun h => (oe (links_swap ((row o).mpr (links_swap h)))).elim,
      fun h => (ef ((row f).mpr (links_swap h))).elim⟩
  have column (t u : X) (ht : Links K o t) (hu : Links K o u) : Same (Links K) e t u := by
    intro v rv
    rcases ax v rv with rfl|row
    · exact ⟨fun _ => links_swap hu,fun _ => links_swap ht⟩
    exact ⟨fun h => (apart ⟨t,(row t).mpr (links_swap h),ht⟩).elim,
      fun h => (apart ⟨u,(row u).mpr (links_swap h),hu⟩).elim⟩
  obtain ⟨_,m,a,b⟩ := sw
  have d := Transport.links m
  obtain ⟨j,oj⟩ := d.left o
  have fix := g.joint (link high (flip (d.same b oj a lo))) (link lo (flip (d.same a oj b high)))
  intro t u ht hu
  obtain ⟨x,xt⟩ := d.right t
  obtain ⟨y,yu⟩ := d.right u
  exact g.joint (column t u ht hu) (d.same a xt yu (column x y
    ((d.edge oj xt).mpr ((fix t).mp ht)) ((d.edge oj yu).mpr ((fix u).mp hu))))

#print axioms cluster_neighbors
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
