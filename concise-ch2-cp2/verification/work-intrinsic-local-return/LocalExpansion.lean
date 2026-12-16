import LocalColumn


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

/-- On the aligned axis, the repeated observation turns double
    negation of equality into equality. No general logical rule is used. -/
theorem lg_stable (axis : AxisOrbit K e o) (ho : Origin (Links K) o)
    (ne : ¬ Origin (Links K) e) (ax : Aligned (Links K) e x)
    (ay : Aligned (Links K) e y) (nn : ¬ x≠y) : x=y := by
  rcases axis.1 x ax with r|px
  · rcases axis.1 y ay with s|py
    · exact r.trans s.symm
    exact (nn (fun eq => py.live ne ((r.symm.trans eq) ▸ ho))).elim
  rcases axis.1 y ay with s|py
  · exact (nn (fun eq => px.live ne ((eq.trans s).symm ▸ ho))).elim
  exact (axis.2 _ _ px py).resolve_right
    (fun no => px.live ne (fun t h => nn (fun eq => no ⟨t,h,eq ▸ h⟩)))

/-- All prior values are single-valued, even before the marked
    column or the predecessor cell is known to be occupied. -/
theorem lg_unique (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (weak : ¬¬ (ReturnsAt K e f o ∧ script_sign_history K))
    (first : K x y a) (second : K x y b) : a=b := by
  have ho : Origin (Links K) o := fun z h => weak (fun d => d.1.spine.origin z h)
  have ne : ¬ Origin (Links K) e := fun h => weak (fun d => d.1.active h)
  exact lg_stable (lg_axis g rep ho ne) ho ne
    ⟨_,lg_radial g first,fun _ => Iff.rfl⟩ ⟨_,lg_radial g second,fun _ => Iff.rfl⟩
    (fun bad => weak (fun d => bad (datum_functional d.1.datum _ _ _ _ first second)))

/-- With rows occupied, before invoking any finiteness condition,
    the remaining existence problem reduces to a single comparison. -/
theorem lg_partial (g : OrbitEquation K e f o)
    (many : ∃ a b : X, a≠b) (rows : ∀ u, ∃ v w, K u v w)
    (rep : lg_repeat K e o) (near : lg_near K e) (loc : lr_first K e f) :
    Origin (Links K) o ∧ ConstantRow K o e ∧ AxisOrbit K e o ∧
    (∀ x y a b, K x y a → K x y b → a=b) ∧
    (¬¬ (ReturnsAt K e f o ∧ script_sign_history K)) ∧
    ∃ M x, Slide (Links K) f M ∧ M o e ∧ M x o ∧
      (¬¬ K x e o) ∧
      ((∃ z, K x e z) ↔ lg_column K e f o) := by
  obtain ⟨_,_,cell⟩ := rows e
  have pop : Seed.Populated K := ⟨_,_,_,cell⟩
  have weak := lg_weak g rep near loc pop many
  have ho : Origin (Links K) o := fun z h => weak (fun d => d.1.spine.origin z h)
  have active : ¬ Origin (Links K) e := fun h => weak (fun d => d.1.active h)
  have addr (y : X) : Address K e y := by
    obtain ⟨_,_,v⟩ := rows y
    exact ((g.read _ _ _).mp v).1
  obtain ⟨M,sl,me⟩ := (g.productive.mp pop).slides
  obtain ⟨x,mo⟩ := sl.onto o
  refine ⟨ho,lg_constant g pop ho addr,lg_axis g rep ho active,
    fun _ _ _ _ => lg_unique g rep weak,weak,_,_,sl,me,mo,
    fun bad => weak (fun d => bad (lg_predecessor d.1 sl me mo)),?_,fun d => d.2.1 x⟩
  rintro ⟨z,c⟩
  exact lg_column_iff.mpr (lg_close g rep near loc many addr sl me mo c)

#print axioms lg_stable
#print axioms lg_unique
#print axioms lg_partial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
