import MotionFrameExchange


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

/-- Distinguished neighbours suffice for the full history requirement.
    Probe the probe to reach any chosen partner of e in two steps. -/
theorem mf_history (r : ReturnsAt K e f o) (h : mf_contacts K e o) :
    script_sign_history K := by
  apply (script_sign_history_iff r).mpr
  apply (script_sign_one_iff r r.active).mpr
  intro y py
  obtain ⟨x,px,yx,only⟩ :=
    (contacts r y py.aligned).resolve_left (fun v => v.2 py)
  obtain ⟨M,N,z,t,m,ez,zt,xt,_⟩ := (h x px.aligned).resolve_left
    (fun v => px.live r.active (v.1.symm ▸ r.spine.origin))
  have pt : Partner K e t := pair_then ⟨_,_,m,ez⟩ ⟨_,_,m,zt⟩
  exact ⟨M,N,z,m,ez,only t pt.aligned (links_swap xt) ▸ zt⟩

theorem mf_back (r : ReturnsAt K e f o) (history : script_sign_history K) :
    mf_contacts K e o := by
  have grow := (script_sign_growth_iff r).mpr
    ⟨r.active,(script_sign_history_iff r).mp history⟩
  intro x ax
  rcases contacts r x ax with p|⟨t,pt,xt,only⟩
  · exact .inl ⟨p.1,fun eq => p.2 (eq.symm ▸ pair_self K e)⟩
  obtain ⟨M,N,z,w,m,ez,zw,eq,fresh⟩ := grow _ (Release.single t) ⟨t,rfl,pt⟩
  change w=t at eq
  exact .inr ⟨M,N,z,t,m,ez,eq ▸ zw,xt,fun _ => fresh,only⟩

/-- Pointwise conditions. The two marked directions have local edge
    reflections. Equality is tested on the original relation itself. -/
def mf_input (K : X → X → X → Prop) (e f o : X) :=
  mf_contacts K e o ∧ RawOrient K e ∧ LocalEdges K e f ∧ OrbitEquation K e f o

theorem mf_exact : mf_input K e f o ↔ ReturnsAt K e f o ∧ script_sign_history K := by
  constructor
  · rintro ⟨h,a,s,g⟩
    have r := mf_return h a s g
    exact ⟨r,mf_history r h⟩
  rintro ⟨r,h⟩
  exact ⟨mf_back r h,r.rawOrient,(local_of_swap r.rawSwap).2,r.2⟩

theorem mf_unmarked :
    (∃ e f o, mf_input K e f o) ↔ WholeComparison K ∧ script_sign_history K := by
  constructor
  · rintro ⟨e,f,o,d⟩
    obtain ⟨r,history⟩ := mf_exact.mp d
    exact ⟨comparison_one.mpr ⟨_,_,_,r⟩,history⟩
  rintro ⟨w,history⟩
  obtain ⟨e,f,o,r⟩ := comparison_one.mp w
  exact ⟨e,f,o,mf_exact.mpr ⟨r,history⟩⟩

/-- Finite expansion can replace the return equation and also follows from it.
    Both directions mention the very same proposed response. -/
theorem mf_expands (h : mf_contacts K e o) (a : RawOrient K e) (s : LocalEdges K e f) :
    OrbitEquation K e f o ↔ Expands K (SaturatedRead K e f (JointRead K e f o)) :=
  ⟨fun g => Release.expands (datum_full (mf_return h a s g).datum) g,fun ex => (Release.recover ex).1⟩

#print axioms mf_history
#print axioms mf_back
#print axioms mf_input
#print axioms mf_exact
#print axioms mf_unmarked
#print axioms mf_expands
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
