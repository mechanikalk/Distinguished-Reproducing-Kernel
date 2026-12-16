import PairReflectEquation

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


/-- A doubled unit cannot be a normalized mark. The adjoint
    identity and the opposite relation would force its square to one. -/
theorem px_not_normal (p : Spine Q e f o) (anc : Anchor Q e) (two : Plus Q e f e e t) :
    ¬ Normal Q t := by
  intro h
  have nt : ¬ Origin Q t := fun z => p.not_two ⟨_,z,two⟩
  obtain ⟨a,v,ha,rv,neg,vt⟩ := axial_normal p two.1 h
  have ev := (p.pencil two.1 nt _).mp rv
  have sum : Plus Q e f v t o := (p.incidence.projective_plus p.moves _ _ _).mp
    ⟨ev,two.1,zero_axis p.origin,p.pin ha ▸ neg⟩
  obtain ⟨u,vu⟩ := p.product ev two.1
  obtain ⟨w,tw⟩ := p.product two.1 two.1
  have ad := (adjoint_unit p).add p (adjoint_unit p) two two
  have ue := (adjoint_evaluate p ad vu (p.unit_left two.1)).mp vt
  obtain ⟨z,hz,s⟩ :=
    (anchor_edge p.incidence p.moves anc (product_axis vu)).mp (p.symmetric ue)
  have ops := Seed.moves p.incidence p.moves
  have we := ops.cancel p.origin (p.right_dist sum vu tw (p.times_zero_left two.1))
    (ops.commute p.origin (p.pin hz ▸ s))
  exact Common.double_not_unit p anc two (we ▸ tw)

/-- Rescale the transverse mark by two on the original table.
    Its entire return equation and finite expansion survive.
    The transverse normalization required for a return fails. -/
theorem px_double (r : ReturnsAt K e f o) :
    ∃ t i, Plus (Links K) e f e e t ∧ Grid (Links K) e f o t i ∧
      ¬ Origin (Links K) i ∧ OrbitEquation K e i o ∧
      Expands K (SaturatedRead K e i (JointRead K e i o)) ∧ ¬ ReturnsAt K e i o := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨t,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) (.inl rfl)
  have nt : ¬ Origin (Links K) t := fun z => p.not_two ⟨_,z,two⟩
  obtain ⟨_,b,ef,fe,fix⟩ := p.exchange
  obtain ⟨i,ti⟩ := b.left t
  have ni : ¬ Origin (Links K) i := fun z => nt ((b.origin ti).mpr z)
  have gi := p.exchange_grid b ef fe fix (p.incidence.axis p.origin two.1) ti
  have g := px_rescale r gi ni nt
  refine ⟨t,i,two,gi,ni,g,Release.expands (datum_full r.datum) g,?_⟩
  intro alt
  obtain ⟨p',a',_⟩ := geometry alt
  exact px_not_normal p anc two (normal_image b.flip ti (normal_axes p' a').2.1)

theorem px_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o i t : X),
      lg_input K e f o ∧ Plus (Links K) e f e e t ∧ Grid (Links K) e f o t i ∧
      Expands K (SaturatedRead K e i (JointRead K e i o)) ∧
      lg_repeat K e o ∧ lg_near K e ∧ ¬ lr_first K e i ∧ ¬ px_cross K e i ∧
      ¬ ReturnsAt K e i o := by
  obtain ⟨X,K,e,f,o,h,_⟩ := lg_exists
  obtain ⟨t,i,two,gi,_,_,ex,no⟩ := px_double (lg_exact.mp h).1
  have rep := h.2.1
  have near := h.2.2.1
  have absent : ¬ lr_first K e i := fun loc => no (lg_exact.mp ⟨ex,rep,near,loc⟩).1
  exact ⟨X,K,e,f,o,i,t,h,two,gi,ex,rep,near,absent,
    fun test => absent ((px_expansion ex rep near).mpr test),no⟩

#print axioms px_not_normal
#print axioms px_double
#print axioms px_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
