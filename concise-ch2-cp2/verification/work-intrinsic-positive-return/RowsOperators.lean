import RowsPhase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.RowField
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open NativeIncidenceDiagram.PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d i j k l m x y z w u v t : X}

open ClaudeModel ClaudeModel.Fld Rows RowsSpan
local notation "Ax" => {q : X // Radial (Links K) e q}

open RowsGraph EventFrame

open PhaseGrowth FrameBridge ClaudeModel.RingFast
open Probes (Entries)
open CycleForms SectionGlue Release ClaudeModel.SixPhase

open Cycle
/-- The two signatures, and the additional test for a single
    change of direction working in every ordered product. The field
    is recovered on the given axis from the intercept operation. -/
theorem rows_dual_operators (r : ReturnsAt K e f o)
    (D : X → X → Ax → Ax → Ax)
    (cut : ∀ x y t b, Intercept (Links K) e f o x y t.val b.val (D x y t b).val) :
    let Q := fun a b => K a b o
    let I := Intercept Q e f o
    let test := ∃ x y z, x ≠ o ∧
      (∀ a b, Grid Q e f o a b →
        (Q z a ↔ Q x b) ∧ (Q z b ↔ Q x a) ∧ (Q y a ↔ I x b o e e) ∧ (Q y b ↔ Q x a)) ∧
      I x z o e o ∧ I y z o e o
    ∃ (_ : Fld Ax),
      let ordered := fun d : Pt Ax → Pt Ax =>
        (∀ v w x, compact (d v) (boost w x) = boost v (compact (d w) x)) ∧
        (∀ v w x, compact (d v) (compact (d w) x) = act (-𝟙) (boost v (boost w x)))
      rows_graph_axis (Links K) e f (fun x (a : Ax) => a.val=x) ∧
      (∀ v : Pt Ax, ∀ x y,
        hh (boost v x) y=hh x (boost v y) ∧ hh (compact v x) y= -(hh x (compact v y)) ∧
        hhMinus (boost v x) y= -(hhMinus x (boost v y)) ∧
        hhMinus (compact v x) y=hhMinus x (compact v y)) ∧
      (test ↔ ∃ d, ordered d) ∧
      (∀ d, ordered d → ∃ a : Ax, a*a= -𝟙 ∧ a†= -a ∧
        (∀ v, d v=sm a v) ∧
        (∀ u v w z x, compact (d u) (compact (d v) (compact (d w) (compact (d z) x))) =
          boost u (boost v (boost w (boost z x)))) ∧
        ∃ J : P3 Ax → P3 Ax, (∀ x, J (J x)=act (-𝟙) x) ∧
          (∀ v x, J (boost v x) = boost v (J x)) ∧
          (∀ v x, compact (d v) x = J (boost v x)) ∧
          ∀ x y, hh (J x) y= -(hh x (J y))) := by
  intro Q I test
  obtain ⟨p,anc,ab,_⟩ := Release.geometry r
  obtain ⟨F,_,_,sa,smul,sj,_⟩ := rows_assemble p anc ab D cut
  letI : Fld Ax := F
  let S := fun (x : X) (a : Ax) => a.val=x
  have g : rows_graph_axis (Links K) e f S := rows_field_graph p F sa smul sj
  refine ⟨F,g,fun v x y => ⟨boost_self v x y,compact_skew v x y,
    boost_skew_minus v x y,compact_self_minus v x y⟩,?_,?_⟩
  · refine (rows_joint r).symm.trans ((rows_graph_phase r g).trans ?_)
    constructor
    · rintro ⟨a,sq,sk⟩
      exact ⟨sm a,(products_iff _).mpr ⟨a,sq,sk,fun _ => rfl⟩⟩
    rintro ⟨d,keep⟩
    obtain ⟨a,sq,sk,_⟩ := (products_iff d).mp keep
    exact ⟨a,sq,sk⟩
  intro d keep
  have good := (products d).mpr keep
  obtain ⟨a,sq,sk,all⟩ := (products_iff d).mp keep
  exact ⟨a,sq,sk,all,four_products good,central_operator d good⟩

#print axioms rows_dual_operators
end Concise.FieldModel.RowField
