import ReturnUnitCenterBase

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

/-- Each incidence is obtained by reversing the other one's columns.
    The sum relation is unchanged under this reversal. -/
theorem mg_center_flip_twice (g : cf_seed Q e o N) :
    Equivalent (po_flip (po_flip Q o) o) Q := by
  have p := cf_opposite g
  intro x y
  constructor
  · rintro ⟨z,yz,xz⟩
    have h : po_neg Q o y z := (mi_sum g.1 p.1).mp yz
    exact (cf_read g p (p.2 h)).mp xz
  intro xy
  obtain ⟨z,yz⟩ := p.1.1.1 y
  exact ⟨z,(mi_sum g.1 p.1).mpr yz,(cf_read g p (p.2 yz)).mpr xy⟩

theorem mg_center_flip_bridge (g : cf_seed Q e o N) :
    Bridge (po_flip Q o) (po_flip Q o) D ↔ Bridge Q Q D := by
  have z := (cf_empty g).2
  refine ⟨?_,cf_flip_bridge z⟩
  intro d
  have f := cf_flip_bridge (fun x => (cf_org g (cf_opposite g)).trans (z x)) d
  have eq := mg_center_flip_twice g
  exact ⟨d.left,d.right,fun a b => (eq _ _).symm.trans ((f.edge a b).trans (eq _ _))⟩

/-- For a one-way map the image of an opposite is only determined up
    to row equality. Commutation with the negation bridge is sufficient
    to transfer the contact, without requiring an inverse for the map. -/
theorem mg_center_flip_maps (g : cf_seed Q e o N) (neg : Bridge Q Q (po_neg Q o)) :
    mg_center (po_flip Q o) M ↔ mg_center Q M := by
  have p := cf_opposite g
  have sym := cf_sym g p
  have flip := (mg_center_flip_bridge g).mpr neg
  constructor
  · intro h
    refine ⟨h.1,?_,fun D d {_ _ _ _ _} a b c k =>
      (cf_rows g p).mp (h.2.2 D ((mg_center_flip_bridge g).mpr d) a b c k)⟩
    intro x y u v xu yv xy
    obtain ⟨z,yz⟩ := neg.left y
    obtain ⟨w,zw⟩ := h.1 z
    obtain ⟨t,vt⟩ := neg.left v
    have tw := h.2.2 _ flip yv yz vt zw
    have uw := h.2.1 xu zw ((cf_read g p (p.2 yz)).mpr xy)
    exact (cf_read g p (p.2 vt)).mp (sym _ _ ((tw u).mpr (sym _ _ uw)))
  intro h
  refine ⟨h.1,?_,fun D d {_ _ _ _ _} a b c k =>
    (cf_rows g p).mpr (h.2.2 D ((mg_center_flip_bridge g).mp d) a b c k)⟩
  rintro x y u v xu yv ⟨z,yz,xz⟩
  obtain ⟨w,zw⟩ := h.1 z
  obtain ⟨t,vt⟩ := neg.left v
  have tw := h.2.2 _ neg yv yz vt zw
  exact ⟨t,vt,g.1 _ _ ((tw u).mpr (g.1 _ _ (h.2.1 xu zw xz)))⟩

theorem mg_center_flip_either (g : cf_seed Q e o N) :
    mg_either (po_flip Q o) o M ↔ mg_either Q o M := by
  have p := cf_opposite g
  constructor
  · rintro ⟨m,a|b⟩
    · exact ⟨m,.inl (fun h => (cf_rows g p).mp (a h))⟩
    exact ⟨m,.inr (fun h => (mi_sum g.1 p.1).mp (b h))⟩
  rintro ⟨m,a|b⟩
  · exact ⟨m,.inl (fun h => (cf_rows g p).mpr (a h))⟩
  exact ⟨m,.inr (fun h => (mi_sum g.1 p.1).mpr (b h))⟩

theorem mg_center_flip (st : Start Q e f o) (fr : sgl_frame Q e o (IntrinsicSum Q e))
    (law : mg_center_law Q o) : mg_center_law (po_flip Q o) o := by
  have g := (cf_unmarked (pure_back_frames.mp fr)).2.2.2
  exact fun M => (mg_center_flip_maps g (negate_bridge st.1.spine)).trans
    ((law M).trans (mg_center_flip_either g).symm)

#print axioms mg_center_flip_twice
#print axioms mg_center_flip_bridge
#print axioms mg_center_flip_maps
#print axioms mg_center_flip_either
#print axioms mg_center_flip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
