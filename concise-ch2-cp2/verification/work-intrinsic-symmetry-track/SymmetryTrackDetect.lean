import SymmetryTrackReach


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

/-- A single contact on the first direction can be carried to
    every other occupied point of that direction. -/
theorem sx_hits (pt : Partner K e t) (et : L e t) (px : Partner K e x) :
    ∃ u, Partner K e u ∧ L x u := by
  obtain ⟨M,N,m,ex⟩ := px
  obtain ⟨u,tu⟩ := m.2.1.1 t
  exact ⟨u,pair_then pt ⟨_,_,m.swap,tu⟩,(m.link ex tu).mp et⟩

theorem sx_detect (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (pt : Partner K e t) (et : L e t)
    (rot : RawOrient K e) (reach : sx_reach L e f) : Detects L e f := by
  intro x off
  rcases reach x with ⟨z,rz,xz⟩|al
  · exact (off z (.inl rz) xz).elim
  have same : Same L f o x :=
    fun z rz => ⟨fun h => (ho z h).elim,fun h => (off z (.inr rz) h).elim⟩
  obtain ⟨b,D,m,fb,ab⟩ := rot f
  have d := m.bridge
  obtain ⟨c,oc⟩ := d.left o
  have co := ax.pin ne ((d.origin oc).mp ho)
  subst c
  obtain ⟨y,xy⟩ := d.left x
  apply (d.origin xy).mpr
  have ay := four_aligned d fb xy al
  rcases ax.1 b ab with eq|pb
  · subst b
    have hf := (d.origin fb).mpr ho
    exact (d.origin xy).mp (fun z h => off z (.inr (.inr fun ⟨_,k,_⟩ => hf _ k)) h)
  obtain ⟨_,_,p,eb⟩ := id pb
  rcases ax.1 y (total_on_axis p eb ay) with eq|py
  · exact eq.symm ▸ ho
  obtain ⟨u,pu,yu⟩ := sx_hits pt et py
  have h := (cm_partner_same pb _ _).mp (d.same fb oc xy same)
  exact (ho u ((h _ (ax.2 _ _ (pair_self K e) pu)).mpr yu)).elim

theorem sx_reach_of (st : Start Q e f o) : sx_reach Q e f := by
  obtain ⟨r,s⟩ := sn_build st
  have p := r.spine
  obtain ⟨_,t,_,rt,_,te⟩ := (geometry r).2.1
  have ax := datum_axis_orbit r.datum
  have pt := (ax.1 t ⟨_,rt,fun _ => Iff.rfl⟩).resolve_left (fun eq => (show Origin (Links (Build Q e f o)) t from eq.symm ▸ p.origin) e te)
  intro x
  obtain ⟨a,ra,same⟩ := p.read x
  rcases ax.1 a ⟨_,ra,fun _ => Iff.rfl⟩ with eq|pa
  · subst a
    exact .inr ((aligned_change s f x).mpr ((p.vertical x).mp same))
  obtain ⟨u,pu,au⟩ := sx_hits pt (links_swap te) pa
  have ru := ax.2 e u (pair_self _ _) pu
  exact .inl ⟨u,(s.radial _ _).mpr ru,(s _ _).mpr ((same u ru).mp au)⟩

#print axioms sx_hits
#print axioms sx_detect
#print axioms sx_reach_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
