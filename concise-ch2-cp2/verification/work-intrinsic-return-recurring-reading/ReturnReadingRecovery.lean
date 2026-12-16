import ReturnReadingPreserve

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

/-- In the recovered geometry, these two directions determine the
entire row. Hence a row invisible from both is empty. -/
theorem rg_seen_again (g : cf_seed Q e o M) (s : co_stage Q e o)
    (trial : co_trials Q e o D) (nf : ¬ Origin Q f) (q : sx_quiet Q e f) :
    ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x := by
  have ne := ex_live_e g.1 g.2.1
  have away := (oc_axes s trial).2.2 nf q
  intro x ex fx t xt
  have se : Same Q e x o := fun k r =>
    ⟨fun h => (ex k r h).elim, fun h => (s.2.1 k h).elim⟩
  have sf : Same Q f x o := fun k r =>
    ⟨fun h => (fx k r h).elim, fun h => (s.2.1 k h).elim⟩
  exact s.2.1 t ((cf_four_separate g ne nf away se sf t).mp xt)

/-- The same D passes the positive preservation test at every target,
without imposing which label reaches the target. -/
theorem rg_saved (g : cf_seed Q e o M) (s : co_stage Q e o)
    (trial : co_trials Q e o D) (q : sx_quiet Q e f) (d : Bridge Q Q D)
    (fe : D f e) : rg_keep Q e o D := by
  obtain ⟨u,_,eu⟩ := (g.2.1.2.2 _ _ g.2.1.2.1).resolve_left (s.2.1 e)
  have old := oc_of_trials s d trial q fe eu
  intro a ra
  rcases old a ra with eq|⟨H,J,v,p,c,uv,matchAt⟩
  · exact .inl eq
  have target := (oc_target eu ra p uv matchAt).1
  obtain ⟨x,ex⟩ := p.1.1 e
  obtain ⟨w,xw⟩ := p.1.1 x
  have ea : Chain H H e a := ⟨x,ex,target x w ex xw ▸ xw⟩
  have pp := sc_double p
  have na : ¬ Origin Q a := fun t => (sc_origin pp ea).mpr t u eu
  refine .inr ⟨H,J,p,c,?_⟩
  intro z kept
  have row : SameRow Q a z := by
    apply rg_exact_row g na
    intro k ak
    obtain ⟨t,tk⟩ := pp.2.1.2.1 k
    exact kept t k ((pp.2.2 ea tk).mpr ak) tk
  exact co_distinct s ra (fun t => (row t).symm)

#print axioms rg_seen_again
#print axioms rg_saved
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
