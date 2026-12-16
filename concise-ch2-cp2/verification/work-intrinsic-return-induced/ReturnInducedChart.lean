import ReturnInducedOriginal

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

theorem idc_chart (h : rf_law Q e o) (s : Start Q e f o) (gen : ge_exhaustive Q e f o)
    (k : rf_law R E O) (t : Start R E F O) :
    let V := idc_core R E F O
    let W := idc_rel R V
    let i : Subtype V := ⟨E,idc_unit R E F O⟩
    let A := idc_table (Dual R E true) V
    let B := idc_table (Dual R E false) V
    gp_closed R E F O V ∧ gp_outputs R E V ∧
    (∃ G, Bridge Q W G ∧ G e i) ∧
    Concise.ContactInput.datum W ∧ rf_solution W i A B ∧
    Agree A (Dual W i true) ∧ Agree B (Dual W i false) ∧
    ir_carry_ops (idc_in V) W R i E ∧
    (∀ sign, ir_carry (idc_in V) (Projective.quadrance W i sign) (Projective.quadrance R E sign) ∧
      ir_carry (idc_in V) (Projective.spread W i sign) (Projective.spread R E sign)) ∧
    ∀ (Z : Type) (P : Z → Z → Prop) (a b c : Z), cx_frame A i P a b c →
      ∀ w, idc_core P a b c w := by
  obtain ⟨T,m⟩ := gp_exists h s k t gen
  obtain ⟨stable,d,p,j⟩ := idc_minimal h s gen t m
  obtain ⟨a,b⟩ := idc_read s t m ⟨E,idc_unit _ _ _ _⟩ p d j.1
  obtain ⟨u,v⟩ := (sgl_equation.mp j).2
  exact ⟨idc_closed _ _ _ _,stable,⟨_,d,p⟩,idc_input j,j,u,v,a,b,
    idc_iteration (tn_direct h) (cx_direct h s) gen j d p⟩

/-- Any two such restrictions, even taken in different presentations, match
by a total correspondence carrying both signed tables. -/
theorem idc_unique (h : rf_law Q e o) (s : Start Q e f o) (gen : ge_exhaustive Q e f o)
    (j : rf_law R E O) (t : Start R E F O) (k : rf_law P i' o') (w : Start P i' j' o') :
    let U := idc_core R E F O
    let V := idc_core P i' j' o'
    ∃ G, Bridge (idc_rel R U) (idc_rel P V) G ∧
      G ⟨E,idc_unit _ _ _ _⟩ ⟨i',idc_unit _ _ _ _⟩ ∧
      ∀ sign, ir_carry G (idc_table (Dual R E sign) U) (idc_table (Dual P i' sign) V) := by
  obtain ⟨_,_,⟨a,d,eu⟩,_,r,_⟩ := idc_chart h s gen j t
  obtain ⟨_,_,⟨b,c,ev⟩,_,p,_⟩ := idc_chart h s gen k w
  have pair := tn_across r p (idc_across d c)
  refine ⟨_,idc_across d c,⟨e,eu,ev⟩,?_⟩
  intro sign
  cases sign with
  | false => exact pair.2.mpr ⟨e,eu,ev⟩
  | true => exact pair.1.mpr ⟨e,eu,ev⟩

#print axioms idc_chart
#print axioms idc_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
