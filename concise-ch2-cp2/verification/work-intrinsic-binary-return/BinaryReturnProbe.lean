import BinaryReturnTable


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

theorem br_dilate (m : rl_pair L M N) :
    Dilation L (fun x y => Radial L x y ∧ SaturateRows L M x y) := by
  have p := pr_parallel (Q:=L) links_swap ⟨m.1.1,m.1.2.1⟩ m.2.1
    (fun a b => (m.2.2 a b).1)
  refine ⟨?_,fun h => h.1,?_⟩
  · intro x
    obtain ⟨_,v⟩ := m.1.1 x
    obtain ⟨_,r,s⟩ := m.1.aligned v
    exact ⟨_,r,_,v,fun t => (s t).symm⟩
  exact fun n h a b => ((parallel_saturate p).compare n a.2 b.2).mp h

theorem br_hits (m : rl_pair L M N) :
    ProbeHit L M x y ↔
      ProbeHit L (fun a b => Radial L a b ∧ SaturateRows L M a b) x y := by
  constructor
  · rintro ⟨t,yt,h⟩
    obtain ⟨_,r,row⟩ := m.1.aligned yt
    exact ⟨_,⟨r,t,yt,fun w => (row w).symm⟩,links_swap ((row x).mpr (links_swap h))⟩
  rintro ⟨_,⟨_,t,yt,row⟩,h⟩
  exact ⟨t,yt,links_swap ((row x).mpr (links_swap h))⟩

theorem br_seen (h : SameProbes L x y u v) : rl_seen L x y u v :=
  fun _ _ m => (br_hits m).trans ((h _ (br_dilate m)).trans (br_hits m).symm)

theorem br_address (s : br_axis L e x) : Address K e x := by
  obtain ⟨a,r,h⟩ := s
  exact ⟨a,(rl_read h).mpr ⟨r,fun _ _ _ _ m et eu =>
    (m.probe_row eu (fun _ => Iff.rfl)).symm.trans (m.probe_row et (fun _ => Iff.rfl))⟩⟩

theorem br_axes (g : Agree K (br_table L e f o)) (seen : ob_occurs K x) : br_axis L e x := by
  obtain ⟨u,v,h|h|h⟩ := seen
  · exact ((g _ _ _).mp h).1
  · exact ((g _ _ _).mp h).2.1
  obtain ⟨_,_,_,_,_,_,_,_,path⟩ := (g _ _ _).mp h
  exact ⟨x,path (fun a _ => Radial L e a) (.inl rfl)
    (by rintro _ _ _ _ _ ⟨_,_,_,_,_,_,p,_⟩ _; exact p.1),fun _ _ => Iff.rfl⟩

theorem br_transfer (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (s : rl_seen L x y u v) : ∀ z, K x y z ↔ K u v z := by
  intro z
  have a (i j : X) : br_axis L e i ↔ br_axis L e j :=
    ⟨fun _ => br_axes g (part j),fun _ => br_axes g (part i)⟩
  have entry (t : X) : br_entry L e f o x y t ↔ br_entry L e f o u v t := by
    refine exists_congr fun c => exists_congr fun _ => and_congr Iff.rfl (and_congr ?_ Iff.rfl)
    exact ⟨fun h M N m => (s M N m).symm.trans (h M N m),
      fun h M N m => (s M N m).trans (h M N m)⟩
  refine (g x y z).trans (Iff.trans ?_ (g u v z).symm)
  exact and_congr (a x u) (and_congr (a y v)
    (exists_congr fun _ => exists_congr fun _ => exists_congr fun t =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr (entry t) Iff.rfl))))

theorem br_lift (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (m : rl_pair L M N) : LinkedPair K M N :=
  ⟨m.1,m.2.1,fun a b k => ⟨br_transfer g part (br_seen (m.2.2 a b).1) k,
    br_transfer g part (br_seen (m.2.2 a b).2) k⟩⟩

theorem br_basis (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x) :
    br_base K e f o := by
  obtain ⟨x,y,z,k⟩ := ob_active (part e)
  obtain ⟨_,_,_,_,_,⟨_,_,_,_,m,me,_⟩,_⟩ := (g x y z).mp k
  exact ⟨fun t => br_address (br_axes g (part t)),fun _ c =>
    ⟨c.1,c.2.1,fun a b => br_transfer g part (fun _ _ t => c.2.2 a b _ _ (br_lift g part t))⟩,_,m,me⟩

#print axioms br_dilate
#print axioms br_hits
#print axioms br_seen
#print axioms br_address
#print axioms br_axes
#print axioms br_transfer
#print axioms br_lift
#print axioms br_basis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
