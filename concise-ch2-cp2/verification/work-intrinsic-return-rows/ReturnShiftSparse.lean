import ReturnShiftForce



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


/-- No comparison at the translated origin is required. Two transported
    contacts cannot share their target row with the offset itself. -/
theorem sh_cross (p : Spine Q e f o) (ne : i≠j)
    (xi : Q x i) (xj : Q x j)
    (iu : IntrinsicSum Q y i u) (jv : IntrinsicSum Q y j v)
    (au : Q a u) (av : Q a v) : ¬ Q a y := by
  intro ay
  have na : ¬ Origin Q a := fun z => z y ay
  have ni : ¬ Origin Q i := fun z => z x (p.symmetric xi)
  have m := (sum_laws p).reversible
  have yo := (m.zero p.origin y).2
  have hi := m.back na yo iu (p.incidence.chord (p.symmetric ay) (p.symmetric au))
  have hj := m.back na yo jv (p.incidence.chord (p.symmetric ay) (p.symmetric av))
  obtain ⟨b,rad,row⟩ := p.common_silent na ni hi hj
  obtain rfl := rad.resolve_right (fun no => no ⟨x,p.symmetric xi,(row x).mpr (p.symmetric xj)⟩)
  exact p.thin row ne

/-- When an old hit exists, one pair of distinct old hits suffices to
    test preservation of the entire translated row. -/
theorem sh_two_iff (r : ReturnsAt K e f o) :
    sh_keep (Links K) x y a ↔
      ((∃ t, Links K x t) → ∃ i j u v, i≠j ∧ Links K x i ∧ Links K x j ∧
        IntrinsicSum (Links K) y i u ∧ IntrinsicSum (Links K) y j v ∧
        Links K a u ∧ Links K a v) := by
  have live {t} (xt : Links K x t) : x≠o := fun eq => r.spine.origin t (eq ▸ xt)
  constructor
  · rintro h ⟨t,hit⟩
    exact ((sh_finite r (live hit)).mp h).2
  intro get t w hit sum
  obtain ⟨i,j,u,v,ne,xi,xj,iu,jv,au,av⟩ := get ⟨t,hit⟩
  have miss := sh_cross r.spine ne xi xj iu jv au av
  exact (sh_finite r (live hit)).mpr ⟨miss,i,j,u,v,ne,xi,xj,iu,jv,au,av⟩ t w hit sum

#print axioms sh_cross
#print axioms sh_two_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
