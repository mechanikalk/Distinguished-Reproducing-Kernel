import ObservedNearJoin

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


variable {S T : X → Prop}

local notation "L" => Links K
variable {U V : X → X → Prop}


/-- Every active point is detected by at least one of the two
    probe families. This is a pointwise observation. -/
def on_sight (K : X → X → X → Prop) (e f : X) :=
  ∀ x, Origin (Links K) x ∨ ∃ u, (Partner K e u ∨ Partner K f u) ∧ Links K x u

/-- A single new ingredient in the transverse pencil is obtained
    by inspecting f itself. That probe then reads all its rays. -/
theorem on_right (g : OrbitEquation K e f o) (s : Productive K e f o)
    (ho : Origin L o) (ex : Links K e x) (h : on_sight K e f)
    (az : Aligned L f z) : Origin L z ∨ Partner K f z := by
  have af := (pair_self K f).aligned
  obtain ⟨t,p,ft⟩ := (h f).resolve_left (cm_f_live ho s ex)
  have pt := p.resolve_left (fun a => lr_cross_all ho s af a ft)
  rcases h z with hz|⟨u,pu,zu⟩
  · exact .inl hz
  have uf := pu.resolve_left (fun a => lr_cross_all ho s az a zu)
  obtain ⟨v,pv,uv⟩ := lg_move ft pt uf
  obtain ⟨M,N,m,fv⟩ := pv
  have av := total_on_axis (linked_reverse m) fv az
  have row := px_same av (links_swap uv) zu
  have path : PathEquation K e f o (JointStop K e f o) := g
  exact .inr (pair_then ⟨M,N,m,fv⟩ (path.row_pair row))

theorem on_marks (g : OrbitEquation K e f o) (s : Productive K e f o)
    (ho : Origin L o) (ex : Links K e x) (cov : AxisCover K e o)
    (h : on_sight K e f) : on_pin K e f := by
  intro u v m
  apply g.joint
  · intro z rz
    rcases cov z ⟨z,rz,fun _ => Iff.rfl⟩ with eq|p
    · subst z
      exact ⟨fun hit => (ho _ (links_swap hit)).elim,fun hit => (ho _ (links_swap hit)).elim⟩
    exact on_same m.1 p
  intro z rz
  rcases on_right g s ho ex h ⟨z,rz,fun _ => Iff.rfl⟩ with hz|p
  · exact ⟨fun hit => (hz _ (links_swap hit)).elim,fun hit => (hz _ (links_swap hit)).elim⟩
  exact on_same m.2 p

theorem on_sight_of (r : ReturnsAt K e f o) : on_sight K e f := by
  have cov := r.1.2.2.1.1
  obtain ⟨x,ex,_⟩ := px_contact r
  obtain ⟨_,pt,et⟩ := lg_probe r.2 cov (fun u _ => r.rawOrient u) r.contrast.2 ex
  obtain ⟨_,c,_,fe⟩ := r.rawSwap
  intro w
  rcases lg_rows (lg_contacts r.1.2.2.1 r.spine.origin pt et) r.spine.origin
      r.1.2.2.2.1 w with z|⟨_,hit⟩
  · exact .inl z
  exact .inr (lr_marked r.spine.origin cov r.2 et pt c fe (pair_self K e) hit)

#print axioms on_sight
#print axioms on_right
#print axioms on_marks
#print axioms on_sight_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
