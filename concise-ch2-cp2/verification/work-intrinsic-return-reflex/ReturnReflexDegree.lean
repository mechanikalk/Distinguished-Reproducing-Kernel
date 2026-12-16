import ReturnReflexEquivalence
import ReturnReflexSigned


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

/-- Any nonzero diagonal point and its opposite distinguish both
    natural exponents independently, for every accepted reading. -/
theorem rf_degree (h : ev_input Q e o) (obs : rf_observe Q e K L)
    (nx : x≠o) (xa : IntrinsicSum Q x a o) :
    ∃ t d z, Projective.form Q e true x x t ∧ K x x d ∧ L a x z ∧
      Projective.times Q e d z e ∧ ∀ m n : Nat,
      (Projective.power Q e t m d ∧
        ∃ u, Projective.power Q e t n u ∧ Projective.times Q e u z e) ↔ (m=3 ∧ n=3) := by
  obtain ⟨base,bound⟩ := ev_upper.mp h
  obtain ⟨_,cell⟩ := pj_cell.mp ⟨base,bound⟩
  have g := (fj_answers cell).2.1
  obtain ⟨⟨T,rep⟩,raw⟩ := ev_answers h
  obtain ⟨k,w,_,neg⟩ := kp_every_accepted g rep
  obtain ⟨_,r⟩ := fj_witness k w
  have eq := kp_seen k
  obtain ⟨t,d,z,form,pos,inv,mul,test⟩ :=
    kc_at (sh_derive r).1 nx ((eq.sum _ _ _).mp xa)
  obtain ⟨_,_,_,read,_⟩ := raw T rep
  obtain ⟨one,two⟩ := (rf_seen h).mp obs
  have p := r.spine
  have prod (u) := (eq.times e u z e).trans (p.incidence.projective_times p.moves u z e)
  have transfer (n : Nat) (u : X) :
      Projective.power Q e t n u ↔ Projective.power (Links T) e t n u := by
    induction n generalizing u with
    | zero => exact and_congr (eq.radial e t) Iff.rfl
    | succ n ih =>
      exact exists_congr fun v => and_congr (ih v) (eq.times e v t u)
  have pow (n u) := (transfer n u).trans (uf_degree_power p t n u)
  refine ⟨t,d,z,(eq.form _ _ _ _ _).mpr form,
    (one _ _ _).mpr ((ev_formula h _ _ _).mp ((read _ _ _).mp pos)),
    (two _ _ _).mpr ((neg _ _ _).mp inv),(prod d).mpr mul,?_⟩
  intro m n
  exact (and_congr (pow m d) (exists_congr fun u => and_congr (pow n u) (prod u))).trans (test m n)

#print axioms rf_degree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
