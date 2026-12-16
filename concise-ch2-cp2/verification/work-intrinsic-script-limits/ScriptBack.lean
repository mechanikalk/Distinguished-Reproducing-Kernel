import ScriptCover

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open MotionTest Fibres ContactsTest Readings Probes
open NativeIncidencePlane (Radial)

variable {X : Type} {K : X → X → X → Prop} {e f o : X}

variable (r : ReturnsAt K e f o)
variable (all : ∀ U, Driven.Script (Links K) e U →
  ∃ z, Intersects (Links K) e U z ∧ ∀ y, Intersects (Links K) e U y → y=z)
variable (cover : ∀ x y, Radial (Links K) e x → Radial (Links K) e y → Links K x y →
  ∃ U, Driven.Script (Links K) e U ∧
    (Intersects (Links K) e U x ∨ Intersects (Links K) e U y))

include r all cover in
/-- A nonzero axial point has a radial neighbour. Meeting either
    endpoint of that edge gives the direct or incident observation. -/
theorem back_reports : Repeat.Reports K e o := by
  apply Binary.make_reports r
  refine ⟨all,?_⟩
  intro x rx nz
  obtain ⟨y,ry,t⟩ := Marks.total r.source.diagonal.tests rx
  have xy := t.resolve_right (fun h => nz (r.spine.pin h.1))
  obtain ⟨U,s,h⟩ := cover x y rx ry xy
  rcases h with hx|hy
  · exact ⟨U,x,s,hx,rx,.inl rfl⟩
  exact ⟨U,y,s,hy,ry,.inr (links_swap xy)⟩

include r all cover in
theorem back_law : Repeat.Law K e f o := by
  have h := back_reports r all cover
  refine (Repeat.criterion K).mpr ⟨r,h,(Repeat.fixed_hits r h).mpr ?_⟩
  intro U s
  obtain ⟨z,hz,_⟩ := all U s
  exact ⟨z,hz⟩

include r in
theorem back_iff : Repeat.Law K e f o ↔
    (∀ U, Driven.Script (Links K) e U →
      ∃ z, Intersects (Links K) e U z ∧ ∀ y, Intersects (Links K) e U y → y=z) ∧
    ∀ x y, Radial (Links K) e x → Radial (Links K) e y → Links K x y →
      ∃ U, Driven.Script (Links K) e U ∧
        (Intersects (Links K) e U x ∨ Intersects (Links K) e U y) := by
  constructor
  · intro p
    refine ⟨?_,fun _ _ => reported_edge r p.1⟩
    intro U s
    obtain ⟨z,hz,_,one⟩ := Repeat.hits p s
    exact ⟨z,hz,one⟩
  exact fun h => back_law r h.1 h.2

#print axioms back_reports
#print axioms back_law
#print axioms back_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
