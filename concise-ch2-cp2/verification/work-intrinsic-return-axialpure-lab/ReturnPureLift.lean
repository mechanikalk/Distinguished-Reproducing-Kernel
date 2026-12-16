import ReturnPureLiftChart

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

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E F O : Y}
variable {C : Y → Y → Y → Prop} {A : Y → Y → Y → Y → Prop}

/-- Read any chart table on names, without choosing representatives. -/
theorem pure_lift_table (single : ∀ {x a b}, G x a → G x b → a=b)
    (C : Y → Y → Y → Prop) : ∃ K, ir_carry G K C := by
  refine ⟨fun x y z => ∃ a b c, G x a ∧ G y b ∧ G z c ∧ C a b c,?_⟩
  intro x y z a b c u v w
  constructor
  · rintro ⟨i,j,k,h,l,m,r⟩
    exact single h u ▸ single l v ▸ single m w ▸ r
  exact fun r => ⟨a,b,c,u,v,w,r⟩

/-- The response cycle implements intrinsic negation on this same chart. -/
theorem pure_lift_cycle (st : Start R E F O) (r : rf_exact R A) :
    Equivalent (po_flip R O) (rf_other R A) := by
  have h := rf_rule_of st.1.spine st.from_contact (cx_ab st) r
  intro x y
  exact exists_congr fun _ => and_congr
    (rf_cycle_iff st.1.spine st.from_contact h).symm Iff.rfl

/-- A response law on the recovered chart suffices for both readings
    on the original carrier, including the opposite polarity. -/
theorem pure_lift_response (st : Start R E F O) (dist : DistinctAxis Q e) (de : G e E)
    (single : ∀ {x a b}, G x a → G x b → a=b)
    (side : Bridge Q R G ∨ Bridge Q (po_flip R O) G)
    (law : rf_law R E O) (r : rf_exact R A) : ∃ K L, rf_solution Q e K L := by
  obtain ⟨K,k⟩ := pure_lift_table (G := G) single (rf_value R A E)
  obtain ⟨L,l⟩ := pure_lift_table (G := G) single (rf_partner R A E)
  refine ⟨K,L,dist,Y,R,G,E,O,A,side.imp id ?_,de,law,r,k,l⟩
  exact fun d => ⟨d.left,d.right,fun a b =>
    (d.edge a b).trans (pure_lift_cycle st r _ _)⟩

theorem pure_lift_marked
    (build : ∀ {Z : Type} {P : Z → Z → Prop} {i j z : Z},
      Start P i j z → cor_roots P i j → rf_law P i z ∧ ∃ A, rf_exact P A)
    (proof : Concise.ContactInput.datum Q) (fr : sgl_frame Q e o M) :
    ∃ K L, rf_solution Q e K L := by
  obtain ⟨_,_,_,_,_,_,s,roots,dist,de,_,single,side⟩ :=
    pure_lift_chart (sgl_exact.mp fr) (sgl_iff.mp (sgl_literal.mp proof))
  obtain ⟨law,_,r⟩ := build s roots
  exact pure_lift_response s dist de single side law r

theorem pure_lift_solution
    (build : ∀ {Z : Type} {P : Z → Z → Prop} {i j z : Z},
      Start P i j z → cor_roots P i j → rf_law P i z ∧ ∃ A, rf_exact P A)
    (proof : Concise.ContactInput.datum Q) : ∃ e K L, rf_solution Q e K L := by
  obtain ⟨e,_,_,fr,_⟩ := sgl_literal.mp proof
  exact ⟨e,pure_lift_marked build proof fr⟩

#print axioms pure_lift_table
#print axioms pure_lift_cycle
#print axioms pure_lift_response
#print axioms pure_lift_marked
#print axioms pure_lift_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
