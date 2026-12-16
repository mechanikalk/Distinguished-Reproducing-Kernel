import StateExchangeSlide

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


theorem se_commute (c : Coupled K D) (m : LinkedPair K M N)
    (xy : M x y) (xu : D x u) (yv : D y v) (uw : M u w) : SameRow L v w := by
  intro z
  obtain ⟨a,az⟩ := c.2.1 z
  have hit : Links K a y ↔ Links K z w :=
    (m.probe_row xy (fun _ => Iff.rfl)).symm.trans
      ((c.2.2 az xu _ _ m).trans (m.probe_row uw (fun _ => Iff.rfl)))
  exact (c.bridge.edge yv az).symm.trans
    ⟨fun h => links_swap (hit.mp (links_swap h)),fun h => links_swap (hit.mpr (links_swap h))⟩

theorem se_pair (h : se_setup K e i o D)
    (nx : ¬ Origin L x) (ay : Aligned L x y) :
    y=o ∨ ∃ M N z, LinkedPair K M N ∧ M x z ∧ SameRow L z y := by
  obtain ⟨ho,_,ax,rot,_⟩ := id h
  obtain ⟨a,U,c,xa,aa⟩ := rot x
  obtain ⟨b,yb⟩ := c.1 y
  have pa := (ax a aa).resolve_left (fun eq => nx ((c.bridge.origin xa).mpr (eq.symm ▸ ho)))
  have ab := four_aligned c.bridge xa yb ay
  have eb : Aligned L e b := by
    obtain ⟨_,_,m,ea⟩ := pa
    exact total_on_axis m ea ab
  rcases ax b eb with eq|pb
  · exact .inl (se_pin h ((c.bridge.origin yb).mpr (eq.symm ▸ ho)))
  obtain ⟨M,N,m,v⟩ := pair_then (pair_back pa) pb
  obtain ⟨z,xz⟩ := m.1.1 x
  exact .inr ⟨M,N,z,m,xz,fun r => (se_commute (cm_reverse c) m v xa yb xz r).symm⟩

theorem se_probes (h : se_setup K e i o D) (ny : ¬ Origin L y)
    (test : ∀ M N z, LinkedPair K M N → M y z → (Links K x z ↔ Links K u z)) :
    Same L y x u := by
  intro a ra
  rcases se_pair h ny ⟨a,ra,fun _ => Iff.rfl⟩ with eq|⟨M,N,z,m,yz,p⟩
  · subst a
    have ho := h.1
    exact ⟨fun q => (ho _ (links_swap q)).elim,fun q => (ho _ (links_swap q)).elim⟩
  have f (v : X) : Links K v a ↔ Links K v z :=
    ⟨fun q => links_swap ((p v).mpr (links_swap q)),fun q => links_swap ((p v).mp (links_swap q))⟩
  exact (f x).trans ((test M N z m yz).trans (f u).symm)

theorem se_follow (c : Coupled K D) (m : LinkedPair K M N) (ni : ¬ Origin L i)
    (tx : se_turn L D i x u) (xa : M x a) (ub : M u b) : se_turn L D i a b := by
  have step {x u a b} (p : ∃ w, D x w ∧ Same L i w u) (xa : M x a) (ub : M u b) :
      ∃ w, D a w ∧ Same L i w b := by
    obtain ⟨w,xw,wu⟩ := p
    obtain ⟨t,wt⟩ := m.1.1 w
    obtain ⟨z,az⟩ := c.1 a
    exact ⟨z,az,link (fun r _ => se_commute c m xa xw az wt r)
      ((m.parallel.compare ni wt ub).mp wu)⟩
  exact ⟨step tx.1 xa ub,step tx.2 ub xa⟩

#print axioms se_commute
#print axioms se_pair
#print axioms se_probes
#print axioms se_follow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
