import NativeDirectionReturn
import NativeDirectionGeometry

/-! Carry the proven criteria in the report for each accepted level.
The additional geometric test remains an antecedent. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (quadrance spread)

structure DirectionReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : BasisReport Q e f i
  sweep : Sweep Q e ↔ Basis.Centered Q e
  rays : AllRays Q ↔ Basis.Centered Q e
  mobile : Mobile Q e f i ↔ Basis.Centered Q e
  geometry : Sweep Q e ↔ Geometry Q e f
  selected : Sweep Q e → ∃ S, SelectedMotion Q e f S ∧ S e i ∧
    (¬ ∀ x y, S x y ↔ S y x) ∧
    ∀ T, SelectedMotion Q e f T ↔ (∀ x y, S x y ↔ T x y) ∨ (∀ x y, S x y ↔ T y x)
  kernel : ∀ b K, Agree K (Dual Q e b) →
    (ColumnMotions Q e K ↔ Sweep Q e) ∧ (AxialLabels Q e K ↔ Sweep Q e) ∧
    (Sweep Q e → Direction.Returns K ∧ ∃ S, TableSelected K S ∧ S e i)
  read : Sweep Q e → ∀ A, Flow.Channel Q e A →
    FromReading Q e A ∧ (∀ b, Direction.Returns (Flow.Signed A b)) ∧
    ∀ o, Origin Q o → (Basis.Matches A o e i ∧
      ∀ x, (∃ h, Flow.Rebuild A o x h h) ↔ Normalized Q x)

theorem direction_report (h : Three Q e f i) : DirectionReport Q e f i := by
  have prev := basis_report h
  have p := prev.initial.basic.panel
  have t := prev.initial.turning
  have m : Mobile Q e f i ↔ Basis.Centered Q e :=
    mobile_iff.trans ⟨And.right,fun c => ⟨prev.initial.geometry,c⟩⟩
  have sw := sweep_iff p
  have move (s : Sweep Q e) := m.mpr (sw.mp s)
  refine ⟨prev,sw,all_iff p,m,geometry_iff p,?_,?_,?_⟩
  · intro s
    have clean := (move s).bootstrap.clean
    have v := Direction.selected_phase t clean
    exact ⟨_,v,selected_unit t,selection_asymmetric p v,selection_exact p clean v⟩
  · intro b K a
    refine ⟨(column_motions_iff p b a).trans sw.symm,(labels_iff p b a t).trans sw.symm,?_⟩
    intro s
    exact ⟨returns_iff.mpr (Basis.centered_dual h (prev.reach.mp (sw.mp s)) b a),
      (Direction.turn_iff (move s).plane b a).mp t⟩
  · intro s A a
    have n := move s
    have r := n.recover a
    have ar := r.decoded.arithmetic
    refine ⟨r,fun b => returns_iff.mpr (Basis.centered_dual h
      (prev.reach.mp (sw.mp s)) b (ar.signed b)),?_⟩
    intro o ho
    refine ⟨(reading_turn n ho a true (ar.signed true)).mpr
      ((Direction.turn_iff n.plane true (ar.signed true)).mp t),?_⟩
    intro x
    obtain ⟨q,v,g,_⟩ := r.decoded.full o x
    constructor
    · rintro ⟨w,k⟩
      exact (midpoint_iff n ho ((r.decoded.decodes.read _ _ _ _).mp k)).mp rfl
    · intro unit
      have same := (midpoint_iff n ho ((r.decoded.decodes.read _ _ _ _).mp g)).mpr unit
      exact ⟨q,same.symm ▸ g⟩

#print axioms direction_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
