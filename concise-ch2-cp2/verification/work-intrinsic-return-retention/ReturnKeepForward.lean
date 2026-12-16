import ReturnKeepExpand
import ReturnKeepTotal
import ReturnKeepStops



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


variable {L A B : X → X → X → Prop}


/-- The old answers are retained. Only incidence is checked in
    the opposite direction. -/
def kp_keep (K L : X → X → X → Prop) :=
  FullReply K L ∧ Subtable K L ∧ ∀ x y, Links L x y → Links K x y

theorem kp_inc (sub : Subtable K L) (x y : X) : Links K x y → Links L x y := by
  have direct (i j : X) : KernelEdges K i j → KernelEdges L i j := by
    rintro ⟨a,b,ij,row⟩
    exact ⟨a,b,sub _ _ _ ij,fun v => sub _ _ _ (row v)⟩
  exact fun h => h.imp (direct x y) (direct y x)

theorem kp_links (h : kp_keep K L) : Equivalent (Links K) (Links L) :=
  fun x y => ⟨kp_inc h.2.1 x y,h.2.2 x y⟩

theorem kp_reply (h : kp_keep K L) :
    ∃ e f o, Trial K e f o ∧ Expansion (Links K) L e f o (JointStop K e f o) := by
  have eq := kp_links h
  obtain ⟨⟨e,f,o,w,_,rfl⟩,sub,_⟩ := h
  exact ⟨e,f,o,w,kp_expand w eq (fun x => sub o x e (w.1 x))⟩

theorem kp_complete (h : kp_keep K L) (x y : X) : ∃ z, L x y z := by
  obtain ⟨_,_,_,_,g⟩ := kp_reply h
  exact kp_total g x y

/-- Even a later reply with only the same incidence, without retention
    of any other label, identifies the rows of co-occurring labels. -/
theorem kp_roles (reply : FullReply K L) (eq : Equivalent (Links K) (Links L))
    (same : Role K x y) : SameRow (Links K) x y := by
  obtain ⟨e,f,o,_,_,rfl⟩ := reply
  have d := kp_bridge (kp_variation K e f o) eq
  exact fun z => d.edge (.inl same) (variation_self K e f z)

/-- The next observation enforces a unique unit at the old constant
    row. Equal roles must have equal incidences, and this row emits
    its labels on the axis where equal incidence determines a name. -/
theorem kp_unit (g : Expansion (Links K) L e f o (JointStop K e f o))
    (eq : Equivalent (Links K) (Links L))
    (reply : FullReply L A) (next : Equivalent (Links L) (Links A))
    (z : X) (row : ConstantRow L o z) : z=e := by
  have same := kp_roles reply next ((g.unit_constant z).mp row)
  have rz := g.label_axis ⟨o,e,row e⟩
  exact g.spine.axis_unique rz (.inl rfl)
    (fun t _ => (eq z t).trans ((same t).symm.trans (eq e t).symm))

theorem kp_unique (h : kp_keep K L) (reply : FullReply L A)
    (next : Equivalent (Links L) (Links A)) (x y z u : X)
    (k : L x y z) (l : L x y u) : z=u := by
  obtain ⟨e,f,o,w,g⟩ := kp_reply h
  exact kp_functional w g (kp_unit g (kp_links h) reply next) x y z u k l

theorem kp_exact (h : kp_keep K L) (reply : FullReply L A)
    (next : Equivalent (Links L) (Links A)) (all : ∀ x y, ∃ z, K x y z) :
    Agree K L := by
  intro x y z
  refine ⟨h.2.1 x y z,?_⟩
  intro v
  obtain ⟨u,k⟩ := all x y
  exact kp_unique h reply next _ _ _ _ (h.2.1 _ _ _ k) v ▸ k

#print axioms kp_keep
#print axioms kp_inc
#print axioms kp_links
#print axioms kp_reply
#print axioms kp_complete
#print axioms kp_roles
#print axioms kp_unit
#print axioms kp_unique
#print axioms kp_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
