import ReturnReflexRule
import ReturnReflexWitness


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

/-- The swapped incidence at one contact determines the full
    dependence on x, including the otherwise untested inputs. -/
theorem rf_force (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A)
    (h : A x y w u) : Deflect Q e x y w u := by
  rcases ev_origin p w with ow|nw
  · have ou : Origin Q u := by
      intro k uk
      obtain ⟨_,t⟩ := rf_take r y x k
      exact ow _ ((rf_raw (fun _ _ => p.symmetric) r h t).mp uk)
    have eqw := p.pin ow
    have equ := p.pin ou
    subst w u
    obtain ⟨v,sv⟩ := scale_full p (zero_axis p.origin) x
    have eqv := pj_zero p p.origin sv
    subst v
    exact (deflect_iff p).mpr
      ⟨o,o,origin_pair p y,sv,((sum_laws p).reversible.zero p.origin o).1⟩
  obtain ⟨a,_,axis⟩ := rf_affine p (r.1 y w)
  obtain ⟨b,rb,wy,_⟩ := pair_value p w y
  obtain ⟨i,k,c,check⟩ := rf_detector p anc nw rb
  obtain ⟨_,j⟩ := rf_take r y i k
  have back := rf_at_contact p anc r (p.symmetric c) j
  obtain ⟨_,d⟩ := rf_total p i y w
  obtain ⟨_,_,wy',sc,s⟩ := (deflect_iff p).mp d
  have hit := (check sc s).mpr (pair_unique p wy' wy)
  obtain ⟨_,m⟩ := rf_take r i y w
  obtain ⟨_,si,ai⟩ := axis m
  have eq := (check si ai).mp (r.2.2 m j ((rf_adjoint p d back).mp hit))
  obtain ⟨v,sv,av⟩ := axis h
  exact (deflect_iff p).mpr ⟨a,v,eq.symm ▸ wy,sv,av⟩

theorem rf_unique (p : Spine Q e f o) (anc : Anchor Q e)
    (r : rf_rule Q A) (s : rf_rule Q B) (h : A x y w u) (t : B x y w v) :
    SameRow Q u v := by
  intro k
  obtain ⟨_,j⟩ := rf_total p y x k
  exact (rf_adjoint p (rf_force p anc r h) j).trans
    (rf_adjoint p (rf_force p anc s t) j).symm

/-- The rule entails the full adjoint identity for all scaled tests. -/
theorem rf_all_probes (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A)
    (h : A x y w u) (t : A y x k v) : SameProbes Q u k w v := by
  obtain ⟨_,_,uk,_⟩ := pair_value p u k
  exact (probe_equal p uk
    (deflection_pair p (rf_force p anc r h) (rf_force p anc r t) uk)).mpr rfl

theorem rf_map (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A)
    (x y : X) : ev_pull Q (A x y) := by
  refine ⟨rf_take r x y,?_⟩
  intro k
  obtain ⟨j,t⟩ := rf_take r y x k
  exact ⟨j,fun h D d => (rf_all_probes p anc r h t D d).symm⟩

#print axioms rf_force
#print axioms rf_unique
#print axioms rf_all_probes
#print axioms rf_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
