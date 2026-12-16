import ReturnShiftShrink
import ReturnShiftSymmetry
import ReturnShiftUnmarked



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


variable {L A B : X → X → X → Prop}


theorem sh_total_bin (split : ∀ x y, K x y o ∨ ¬ K x y o) (e : X) (x y : X) :
    ∃ z, sh_bin K e o x y z ∧ ∀ t, sh_bin K e o x y t → t=z := by
  rcases split x y with h|h
  · exact ⟨o,.inl ⟨h,rfl⟩,fun _ v => (v.resolve_right (fun u => u.1 h)).2⟩
  exact ⟨e,.inr ⟨h,rfl⟩,fun _ v => (v.resolve_left (fun u => h u.1)).2⟩

/-- Both tables can be compressed to total two-valued tables that
    still produce one another by the same operation. -/
theorem sh_bin_steps (du : Partners K L e f o) :
    let A := sh_bin K e o
    let B := sh_bin L e o
    Agree (sh_table A) B ∧ Agree (sh_table B) A ∧
    (∀ x y, ∃ z, A x y z ∧ ∀ t, A x y t → t=z) ∧
    (∀ x y, ∃ z, B x y z ∧ ∀ t, B x y t → t=z) := by
  have r := datum_returns_at du.1
  have dec (x y : X) : K x y o ∨ ¬ K x y o := by
    obtain ⟨t,h⟩ := Escape.table_value r x y
    rcases ca_origin r t with eq|ne
    · exact .inl (eq ▸ h)
    exact .inr (fun u => ne (datum_functional r.datum _ _ _ _ h u))
  have dec' (x y : X) : L x y o ∨ ¬ L x y o := by
    obtain ⟨t,h⟩ := du.2.1 x y
    rcases ca_origin r t with eq|ne
    · exact .inl (eq ▸ h)
    exact .inr (fun u => ne (sh_unique_new du h u))
  obtain ⟨ak,_,ae,ao⟩ := sh_bin_old r
  obtain ⟨bl,_,be,bo⟩ := sh_bin_new du
  have zero : Origin (Links L) o := by
    intro y hit
    obtain ⟨b,yb⟩ := (negate_bridge r.spine).left y
    exact r.spine.origin b ((sh_col du yb _).mp hit)
  have unit : ¬ Origin (Links L) e := by
    intro no
    apply r.spine.unit
    intro b hit
    obtain ⟨y,yb⟩ := (negate_bridge r.spine).right b
    exact no y ((sh_col du yb _).mpr hit)
  exact ⟨sh_shrink ak ae ao r.spine.origin r.spine.unit dec' (sh_forward_live du),
    sh_shrink bl be bo zero unit dec (sh_backward_live du),sh_total_bin dec e,sh_total_bin dec' e⟩

theorem sh_step_preserves (g : Agree (sh_table K) L) (h : Corresponds D K K) :
    Corresponds D L L :=
  ⟨h.1,fun dx dy dz => (g _ _ _).symm.trans (((sh_transport h).2 dx dy dz).trans (g _ _ _))⟩

/-- These two tables share all correspondences and a unit. Their
    links agree with the original links on the respective sides.
    Neither passes the independent whole comparison test. -/
theorem sh_counter (du : Partners K L e f o) :
    let A := sh_bin K e o
    let B := sh_bin L e o
    Equivalent (Links A) (Links K) ∧ Equivalent (Links B) (Links L) ∧
    (∀ x z, ConstantRow A x z ↔ x=o ∧ z=e) ∧
    (∀ x z, ConstantRow B x z ↔ x=o ∧ z=e) ∧
    Agree (sh_table A) B ∧ Agree (sh_table B) A ∧ ¬ Agree A B ∧
    (∀ D, Corresponds D A A ↔ Corresponds D B B) ∧
    ¬ WholeComparison A ∧ ¬ WholeComparison B := by
  intro A B
  obtain ⟨ak,ar,_⟩ := sh_bin_old (datum_returns_at du.1)
  obtain ⟨bl,br,_⟩ := sh_bin_new du
  obtain ⟨ab,ba,_⟩ := sh_bin_steps du
  refine ⟨ak,bl,ar,br,ab,ba,?_,fun _ => ⟨sh_step_preserves ab,sh_step_preserves ba⟩,
    sh_bin_miss,sh_bin_miss⟩
  intro g
  obtain ⟨no,⟨x,loop⟩,_⟩ := sh_read_sign du
  have m : Equivalent (Links A) (Links B) :=
    fun i j => or_congr (g.edges i j) (g.edges j i)
  have hit := (ak x x).mp ((m x x).mpr ((bl x x).mpr (.inl loop)))
  exact no ⟨x,hit.elim id id⟩

#print axioms sh_total_bin
#print axioms sh_bin_steps
#print axioms sh_step_preserves
#print axioms sh_counter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
