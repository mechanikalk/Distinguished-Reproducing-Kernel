import SymmetryTrackRecover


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

local notation "L" => Links K

/-- A row either meets the marked direction or belongs to the
    other direction. No projected point is prescribed. -/
def sx_reach (Q : X → X → Prop) (e f : X) :=
  ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ Aligned Q f x

theorem sx_other (ho : Origin L o) (ax : AxisOrbit K e o)
    (sl : Slide L f M) (oe : M o e) (al : Aligned L f x) :
    Same L e o x := by
  intro t rt
  refine ⟨fun h => (ho _ h).elim,?_⟩
  intro xt
  obtain ⟨U,V,m,et⟩ := (ax.1 t ⟨t,rt,fun _ => Iff.rfl⟩).resolve_left
    (fun eq => ho x (eq ▸ links_swap xt))
  obtain ⟨v,vx⟩ := m.2.1.2.1 x
  have av := (m.2.1.2.2 vx f).mpr al
  exact (ho v ((total_on_line (sl.along oe) av).mpr ((m.link et vx).mpr (links_swap xt)))).elim

theorem sx_contact (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (sl : Slide L f M) (oe : M o e) (ao : M a o) (ae : L a e)
    (reach : sx_reach L e f) : ∃ t, Partner K e t ∧ L e t := by
  rcases reach e with ⟨t,rt,et⟩|al
  · exact ⟨t,(ax.1 _ ⟨_,rt,fun _ => Iff.rfl⟩).resolve_left
      (fun h => ho e (h ▸ links_swap et)),et⟩
  have ef := (ax.1 f (total_aligned_flip al)).resolve_left (by
    intro eq
    subst f
    exact ne (fun t k => ho t ((sl.along oe t (.inr (fun ⟨_,h,_⟩ => ho _ h))).mpr k)))
  have h : Same L e a o := (cm_partner_same ef _ _).mp (sl.along ao)
  exact (ho e ((h e (.inl rfl)).mp ae)).elim

theorem sx_same_contact (ho : Origin L o) (ax : AxisOrbit K e o)
    (rx : Radial L e t) (tx : L x t) (ta : L a t) : Same L e x a := by
  have pt := (ax.1 t ⟨_,rx,fun _ => Iff.rfl⟩).resolve_left (fun eq => ho x (eq ▸ links_swap tx))
  have pin {z y} (rz : Radial L e z) (vt : L y t) (vz : L y z) : t=z := by
    have pz := (ax.1 z ⟨_,rz,fun _ => Iff.rfl⟩).resolve_left (fun eq => ho y (eq ▸ links_swap vz))
    exact (ax.2 t z pt pz).resolve_right fun no => no ⟨y,links_swap vt,links_swap vz⟩
  exact fun z rz => ⟨fun h => (pin rz tx h) ▸ ta,fun h => (pin rz ta h) ▸ tx⟩

theorem sx_project (ho : Origin L o) (ax : AxisOrbit K e o)
    (sl : Slide L f M) (oe : M o e) (pt : Partner K e t) (et : L e t)
    (reach : sx_reach L e f) (x : X) : ∃ a, Radial L e a ∧ Same L e x a := by
  rcases reach x with ⟨z,rz,xz⟩|al
  · obtain ⟨U,V,m,tz⟩ := pair_then (pair_back pt)
      ((ax.1 z ⟨_,rz,fun _ => Iff.rfl⟩).resolve_left (fun eq => ho x (eq ▸ links_swap xz)))
    obtain ⟨a,ea⟩ := m.2.1.1 e
    have pa : Partner K e a := ⟨_,_,m.swap,ea⟩
    exact ⟨a,ax.2 _ _ (pair_self K e) pa,
      sx_same_contact ho ax rz xz (links_swap ((m.link tz ea).mp (links_swap et)))⟩
  exact ⟨o,zero_axis ho,flip (sx_other ho ax sl oe al)⟩

#print axioms sx_reach
#print axioms sx_other
#print axioms sx_contact
#print axioms sx_same_contact
#print axioms sx_project
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
