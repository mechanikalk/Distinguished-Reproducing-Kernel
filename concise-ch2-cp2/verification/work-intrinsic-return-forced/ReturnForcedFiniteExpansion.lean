import ReturnPolarityExample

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

variable {L : X → X → X → Prop} {B : X → Prop} {S : X → Prop}
open NativeIncidencePlane (Numeral)

/-- A comparison on the output diagonal at every point already
    supplies the addresses in the trial. Only one actual change of row
    is used, to rule out a relation with no incidences. -/
theorem fj_expand (w : Trial K e f o)
    (eq : Equivalent (Links K) (Links (SaturatedRead K e f (JointRead K e f o))))
    (apart : ∃ x y, ¬ SameRow (Links (SaturatedRead K e f (JointRead K e f o))) x y)
    (diag : ∀ x, ∃ z, SaturatedRead K e f (JointRead K e f o) x x z) :
    Expansion (Links K) (SaturatedRead K e f (JointRead K e f o)) e f o (JointStop K e f o) := by
  have ne : ¬ Origin (Links K) e := by
    intro z
    have empty (x : X) : Origin (Links K) x := by
      have r : Radial (Links K) e x := .inr (fun ⟨i,h,_⟩ => z i h)
      rcases w.2.2.1.1 x ⟨x,r,fun _ => Iff.rfl⟩ with h|⟨_,_,pair,ex⟩
      · exact h.symm ▸ w.2.1
      exact (pair.zero ex).mp z
    obtain ⟨x,y,diff⟩ := apart
    exact diff (fun t => ⟨fun h => (empty x t ((eq _ _).mpr h)).elim,
      fun h => (empty y t ((eq _ _).mpr h)).elim⟩)
  have v := kp_variation K e f o
  have d := kp_bridge v eq
  have rows := kp_rows w ne
  have linkrows {x y : X} (h : Variation K e f x y) : SameRow (Links K) x y :=
    fun t => d.edge h (variation_self K e f t)
  have tr : Transport K (Variation K e f) :=
    ⟨d.left,d.right,fun a b => rows.2.2 (linkrows a) (linkrows b)⟩
  have read : Agree (SaturatedRead K e f (JointRead K e f o)) (JointRead K e f o) :=
    saturated_restore tr (fun _ _ _ _ => joint_read_rows e f o)
  obtain ⟨a,aa⟩ := diag e
  obtain ⟨_,_,_,_,_,_,stop,_⟩ := (read e e a).mp aa
  have thin : Thin (Links K) := stop_thin rows stop
  have s : Productive K e f o := ⟨e,e,a,(read e e a).mp aa⟩
  obtain ⟨_,m,me⟩ := s.slides
  have site := w.site ne thin
    (fun _ _ a b t => (Transport.links tr).edge (.inr ⟨a,b⟩) (variation_self K e f t))
    m me (by
      intro x
      obtain ⟨b,k⟩ := diag x
      exact ((read x x b).mp k).1)
  have p := site.spine m me ne
  exact expand_at site (fun x y h => (eq x y).mpr (.inl h)) ⟨e,e,a,aa⟩
    (fun x y z => (read x y z).trans (joint_evolve p w x y z))

/-- Given one changed row and a populated diagonal, the answer
    automatically retains every supplied comparison. -/
theorem fj_retained (r : FullReply (kp_seed Q e o) L) (eq : Equivalent Q (Links L))
    (apart : ∃ x y, ¬ SameRow (Links L) x y) (diag : ∀ x, ∃ z, L x x z) :
    kp_answer Q e o L := by
  have v := kp_edges_back r eq
  have l : Equivalent (Links (kp_seed Q e o)) (Links L) :=
    fun x y => (v x y).symm.trans (eq x y)
  refine ⟨r,?_,fun x y => (eq x y).mpr⟩
  obtain ⟨u,f,t,w,_,rfl⟩ := r
  have g := fj_expand w l apart diag
  obtain ⟨rfl,rfl⟩ := kp_mark w
  rintro x y z (⟨edge,rfl⟩|⟨rfl,rfl⟩)
  · exact (g.zero_label x y).mp ((v x y).mp edge)
  exact g.unit y

/-- On two-point inputs, the required bound supplies every
    diagonal, and the single input {e} already has a fresh row. -/
theorem fj_grown (r : FullReply (kp_seed Q e o) L) (eq : Equivalent Q (Links L))
    (grow : ∀ x, ∃ T, cl_larger L (fun z => z=e ∨ z=x) T) : kp_answer Q e o L := by
  apply fj_retained r eq
  · obtain ⟨_,_,_,y,_,fresh,_⟩ := grow e
    exact ⟨y,e,fresh e (.inl rfl)⟩
  intro x
  obtain ⟨_,_,_,_,⟨_,top⟩,_⟩ := grow x
  obtain ⟨a,_,_,_,xx,_⟩ := top x (.inl (.inr rfl))
  exact ⟨a,xx⟩

#print axioms fj_expand
#print axioms fj_retained
#print axioms fj_grown
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

