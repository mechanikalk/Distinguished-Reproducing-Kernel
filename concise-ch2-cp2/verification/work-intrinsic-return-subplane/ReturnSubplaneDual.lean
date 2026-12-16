import ReturnSubplaneForms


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

theorem gp_dual (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool)
    (g : gp_grid Q e f R E F T x x') (j : gp_grid Q e f R E F T y y') (l : T z z') :
    Dual Q e sign x y z ↔ Dual R E sign x' y' z' := by
  refine gp_test m (dual_value s.1.spine s.from_contact (cx_ab s) sign x y)
    (dual_value t.1.spine t.from_contact (cx_ab t) sign x' y') ?_ l
  rintro v w vw ⟨a,k,r⟩
  obtain ⟨b,ab⟩ := gp_total m (gp_form_axis s k)
  refine ⟨b,(gp_form s t m sign g j ab).mp k,?_⟩
  cases sign with
  | true =>
    obtain ⟨_,i,c⟩ := gp_cubed s t m ab r
    exact (gp_single m i vw) ▸ c
  | false =>
    obtain ⟨d,cu,inv⟩ := r
    obtain ⟨d',dd,c⟩ := gp_cubed s t m ab cu
    refine ⟨d',c,?_⟩
    rcases inv with ⟨u,v⟩|inv
    · exact .inl ⟨(gp_origin s t m dd).mp u,(gp_origin s t m vw).mp v⟩
    exact .inr ((gp_times s t m dd vw (gp_one m)).mp inv)

theorem gp_dual_axis (s : Start Q e f o) {sign : Bool}
    (d : Dual Q e sign x y z) : Radial Q e z := by
  obtain ⟨_,r,_,u⟩ := dual_value s.1.spine s.from_contact (cx_ab s) sign x y
  exact (u _ d).symm ▸ r

/-- Inputs and output are compared by the same relation on plane points. -/
theorem gp_table (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool)
    (u : Agree K (Dual Q e sign)) (v : Agree C (Dual R E sign)) :
    ir_carry (gp_grid Q e f R E F T) K C := by
  intro x y z i j k xi yj zk
  refine (u _ _ _).trans (Iff.trans ?_ (v _ _ _).symm)
  constructor
  · intro d
    exact (gp_dual s t m sign xi yj (gp_grid_left s t m zk (gp_dual_axis s d))).mp d
  intro d
  exact (gp_dual s t m sign xi yj (gp_grid_right s t m zk (gp_dual_axis t d))).mpr d

/-- All labels of corresponding arguments in the larger plane lie
    in the image of the source axis. -/
theorem gp_labels (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool)
    (g : gp_grid Q e f R E F T x x') (j : gp_grid Q e f R E F T y y')
    (u : Agree K (Dual Q e sign)) (v : Agree C (Dual R E sign)) :
    ∀ w, C x' y' w ↔ ∃ z, K x y z ∧ T z w := by
  intro w
  constructor
  · intro k
    obtain ⟨z,r,a,_⟩ := dual_value s.1.spine s.from_contact (cx_ab s) sign x y
    obtain ⟨_,_,_,only⟩ := dual_value t.1.spine t.from_contact (cx_ab t) sign x' y'
    obtain ⟨b,zb⟩ := gp_total m r
    have eq := (only b ((gp_dual s t m sign g j zb).mp a)).trans (only w ((v _ _ _).mp k)).symm
    exact ⟨z,(u _ _ _).mpr a,eq ▸ zb⟩
  rintro ⟨z,k,zw⟩
  exact (v _ _ _).mpr ((gp_dual s t m sign g j zw).mp ((u _ _ _).mp k))

#print axioms gp_dual
#print axioms gp_dual_axis
#print axioms gp_table
#print axioms gp_labels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
