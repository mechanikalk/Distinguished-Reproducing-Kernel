import HamiltonUnits
import HamiltonExpansion
import ReturnTransverseLabUnits
import ReturnTransverseLabConverse
import ReturnParallelLabDatum

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

open Concise.TransverseLab
open Concise.Hamilton Concise.FieldModel.Euclid

/-- Inside this model class the entire return condition selects
exactly the commutative members. -/
theorem hqm_selection {Z : Type} [Skew Z] :
    pmx_datum (TransverseLab.Q (F:=Z)) ↔ ∀ a b : Z, a*b=b*a :=
  pmx_contact_iff.trans contact_iff_commutative

/-- Two explicit skew-adjoint quarter turns pass the individual
comparison tests. Their product orders have no common positive contact. -/
theorem hqm_trial :
    let R := TransverseLab.Q (F:=Hamilton.H Line)
    let a := hi Line
    let b := hj Line
    let P := act (sm a)
    let i := sm a pe
    let j := sm a⁎ pe
    let A := act (sm b)
    let T := fun x y => ∃ z, A z x ∧ P z y
    a⁎ = -a ∧ b⁎ = -b ∧ a*a = -𝟭 ∧ b*b = -𝟭 ∧
    a*a⁎ = 𝟭 ∧ b*b⁎ = 𝟭 ∧
    pmv_pair R P P ∧ P pe i ∧ P j pe ∧ R i j ∧ ¬ R j j ∧
    pmv_pair R A A ∧
    ¬ ∃ u v t, Chain T A pe u ∧ Chain A T pe v ∧ R u t ∧ R v t :=
  ⟨hi_sign,hj_sign,hi_square,hj_square,hi_unit,hj_unit,
    unit_failure (a:=hi Line) (b:=hj Line) hi_unit hj_unit hi_square
      (Hamilton.sign stable) (hi_hj stable)⟩

/-- One table exhibits the growth, individual comparison tests and
failed product, and also excludes every alternative choice of marks. -/
theorem hqm_independence :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M P A : X → X → Prop) (i j : X),
      pmx_base Q e o M ∧ rg_recur Q M ∧
      (∀ x y, M x y → ¬ SameRow Q x y) ∧
      (∀ n, ∃ y t, gr_path M o (n+1) y ∧ Radial Q e t ∧ Q y t ∧
        (∀ z, gr_past Q M o n z → ¬ Q z t) ∧
        ∀ j z, gr_path M o j z → (Q z t ↔ j=n+1)) ∧
      pmv_pair Q P P ∧ P e i ∧ P j e ∧ Q i j ∧ ¬ Q j j ∧ pmv_pair Q A A ∧
      (let T := fun x y => ∃ z, A z x ∧ P z y
       ¬ ∃ u v t, Chain T A e u ∧ Chain A T e v ∧ Q u t ∧ Q v t) ∧
      ¬ pmx_datum Q ∧ ∀ a K L, ¬ rf_solution Q a K L := by
  have base := contact_base (F:=Hamilton.H Line)
  have motion := ((rdr_alternatives (cpx_read base)).resolve_left
    (fun ⟨x,_,xx⟩ => hqm_motion x xx)).2
  obtain ⟨_,_,_,_,_,_,p,ei,je,ij,jj,a,fail⟩ := hqm_trial
  exact ⟨_,_,_,_,_,_,_,_,_,pmx_restore base,no_fixed,motion,hqm_fresh hqm_unital,
    p,ei,je,ij,jj,a,fail,fun ok => hi_hj stable (hqm_selection.mp ok _ _),
    hqm_no_solution⟩

#print axioms hqm_selection
#print axioms hqm_trial
#print axioms hqm_independence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
