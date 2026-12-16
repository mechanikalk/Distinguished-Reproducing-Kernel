import ReturnTriangleMixed
import ReturnTriangleWitness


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

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- Four readings recover the two entries in one orientation.
    For each choice of omitted sign, even the other radial readings
    together with the remaining side can miss that sign's output. -/
def tg_readout (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  (∀ x y u v, tg_side Q e true o x o u → tg_side Q e true o y o v →
    tg_side Q e true x y u v → tg_side Q e false x y u v →
    ((∀ z, K x y z ↔ K u v z) ∧ (∀ z, L x y z ↔ L u v z)) ∨
    ((∀ z, K x y z ↔ K v u z) ∧ (∀ z, L x y z ↔ L v u z))) ∧
  ∀ b : Bool, ∃ x y z,
    (∀ i, tg_side Q e i o x o x ∧ tg_side Q e i o y o z ∧
      tg_side Q e i x y x y ∧ tg_side Q e i x z x z) ∧
    tg_side Q e b x y x z ∧ ¬ tg_side Q e (!b) x y x z ∧
    ¬ nx_echo (if b then L else K) x y x z

theorem tg_law_readout (h : rf_law Q e o) (obs : rf_observe Q e K L) :
    tg_readout Q e o K L := by
  refine ⟨fun _ _ _ _ => tg_labels h obs,?_⟩
  intro b
  obtain ⟨x,y,z,a,c,r,t,n⟩ := tg_witness h b
  refine ⟨x,y,z,?_,t,n,?_⟩
  · obtain ⟨_,s⟩ := ev_forward (rf_forward h).1
    intro i
    obtain ⟨l,g,p,q⟩ := r i
    have self {u v} (d : Projective.domain Q e i u v) : tg_side Q e i u v u v := by
      obtain ⟨_,_,m,_⟩ := metric_on_domain s.1.spine s.from_contact d
      exact ⟨_,⟨_,m⟩,⟨_,m⟩⟩
    exact ⟨l,g,self p,self q⟩
  intro hit
  apply c
  have mix := tg_mixed h obs (r true).1 (r true).2.1 a
  cases b
  · exact mix (.inr hit) (.inl t)
  exact mix (.inl t) (.inr hit)

#print axioms tg_readout
#print axioms tg_law_readout
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
