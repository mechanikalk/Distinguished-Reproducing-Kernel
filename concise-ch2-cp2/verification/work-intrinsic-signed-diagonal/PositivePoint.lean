import PositiveBalance
import PositiveSample

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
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
open NativeIncidencePlane (Power)

variable {L : X → X → X → Prop}

theorem positive_column (r : ReturnsAt K e f o) (z : X) : K z o e :=
  Range.copy_entry r (r.1.1 z) (pair_zero_left r.spine z)
    (square_zero_flip r.spine (pair_zero_left r.spine z))

theorem positive_term (r : ReturnsAt K e f o) (opp : Plus (Links K) e f e m o)
    (ze : K z e b) (zm : K z m c) (ez : K e z u)
    (prod : Times (Links K) e f u b d) :
    (∃ x y i j, K x y i ∧ K y x j ∧ i≠j) ∨
      positive_balance (Links K) e f o e b c d := by
  have p := r.spine
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,_,mc,_⟩ := Polar.dual_value p (geometry r).2.1 (geometry r).2.2.1 true m z
  have rc := (Cycle.flip r zm (((geometry r).2.2.2 _ _ _).mpr mc)).radial
  obtain ⟨_,bc⟩ := op.sum_exists p.origin (product_axes prod).2 rc
  obtain ⟨_,two⟩ := op.sum_exists p.origin (a:=e) (b:=e) (.inl rfl) (.inl rfl)
  obtain ⟨_,diff⟩ := op.solve p.origin two.1 bc.1
  rcases positive_cell_sample r opp ze zm ez bc two diff with h | ⟨norm,zero⟩
  · exact .inl h
  refine .inr ⟨_,_,_,two,bc,diff,norm,fun ho => ?_⟩
  obtain ⟨be,ue⟩ := zero ho
  subst b
  subst u
  exact p.incidence.rays.single prod (p.unit_left (.inl rfl))

theorem positive_point (r : ReturnsAt K e f o) (opp : Plus (Links K) e f e m o)
    (oo : ∃ i j, K o z i ∧ K z o j ∧ Times (Links K) e f i j a)
    (oe : ∃ i j, K o z i ∧ K z e j ∧ Times (Links K) e f i j b)
    (om : ∃ i j, K o z i ∧ K z m j ∧ Times (Links K) e f i j c)
    (ee : ∃ i j, K e z i ∧ K z e j ∧ Times (Links K) e f i j d) :
    (∃ x y i j, K x y i ∧ K y x j ∧ i≠j) ∨
      positive_balance (Links K) e f o a b c d := by
  have p := r.spine
  have uniq := datum_functional r.datum
  have read {v t} (h : ∃ i j, K o z i ∧ K z v j ∧ Times (Links K) e f i j t) : K z v t := by
    obtain ⟨i,j,zi,vj,ij⟩ := h
    have ie := uniq _ _ _ _ zi (r.1.1 z)
    subst i
    exact (p.incidence.rays.single ij (p.unit_left (product_axes ij).2)).symm ▸ vj
  have ae := uniq _ _ _ _ (read oo) (positive_column r z)
  subst a
  obtain ⟨i,j,zi,zj,ij⟩ := ee
  have jb := uniq _ _ _ _ zj (read oe)
  subst j
  exact positive_term r opp (read oe) (read om) zi ij

#print axioms positive_column
#print axioms positive_term
#print axioms positive_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
