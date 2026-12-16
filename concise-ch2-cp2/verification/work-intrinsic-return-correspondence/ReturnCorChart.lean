import ReturnCorRoots
import ReturnSingleLiteral
import HistoricalGramRecovery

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

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
/-- Name a chart recovered from one raw incidence. All marks, the
    orientation of the contact face, and the chart relation are bound. -/
def cor_chart (Q : X → X → Prop) (R : Y → Y → Prop) (E F O : Y) : Prop :=
  Start R E F O ∧ cor_roots R E F ∧
  ∃ (e o : X) (D : X → X → Prop) (G : X → Y → Prop),
    sc_pair Q D D ∧ Bridge (ProbeHit Q D) R G ∧ G e E ∧ G o O

theorem cor_present (proof : Concise.ContactInput.datum Q) :
    ∃ (Y : Type) (R : Y → Y → Prop) (E F O : Y), cor_chart Q R E F O := by
  have ok := pmx_contact_iff.mp (ent_iff.mp (sgl_iff.mp (sgl_literal.mp proof)))
  have test := (cpx_exact.mp ok).1
  obtain ⟨e,o,M,base,recur,_⟩ := ok
  have frame := cpx_marked.mp ⟨base,recur⟩
  obtain ⟨_,D,N,pair,g⟩ := cf_marked.mp ⟨M,oc_forward frame⟩
  obtain ⟨Y,R,G,E,I,O,d,sep,_,de,dz,p,anc⟩ := uc_plane g
  have proc := (uc_before base.1 pair g).mp
    ((oc_products frame).mp ((rdr_products frame).mp test))
  have comm : Abelian R E I := uc_scalar proc d de dz sep p anc
  obtain ⟨_,_,z,_,neg,hit⟩ := anc
  have st : Start R E I O := ⟨weak_sketch_iff.mpr p,(commute_abelian p).mpr comm,
    (contact_iff p).mpr ⟨_,_,z,neg,hit⟩⟩
  exact ⟨Y,R,E,I,O,st,fun _ => uc_roots g d de dz sep p,e,o,D,G,pair,d,de,dz⟩

#print axioms cor_chart
#print axioms cor_present
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
