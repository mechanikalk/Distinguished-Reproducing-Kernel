import RowsAssemble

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
variable {e f o a b c d h i j k l m x y z w u v t : X}

open ClaudeModel ClaudeModel.Fld Rows RowsSpan
local notation "Ax" => {q : X // Radial Q e q}

open RowsGraph
variable {F : Type} [Fld F] {S : X → F → Prop}

/-- In any scalar coding the intercept is computed by the same
    totalized division, even if no inverse of zero was specified. -/
theorem rows_divide (p : Spine Q e f o) (s : rows_graph_axis Q e f S)
    (pair : Projective.pairing Q e x y a) {v t' b' : F}
    (sa : S a v) (st : S t t') (sb : S b b') :
    Intercept Q e f o x y t b d ↔ S d ((v + -t') * chartInv (b'†)) := by
  have rt := (s.1 _).mpr ⟨_,st⟩
  have rb := (s.1 _).mpr ⟨_,sb⟩
  have out {w : X} (test : Intercept Q e f o x y t b w) :
      S w ((v + -t') * chartInv (b'†)) := by
    rcases axis_split p rb (zero_axis p.origin) with eq|ne
    · have bz := (rows_graph_null p s sb).mp eq
      have wz := rows_cut_unique p test (.inl ⟨eq,rfl⟩)
      rw [bz,cj0,chartInv_zero,mul_zero,wz]
      exact rows_graph_zero p s
    obtain ⟨j,bj⟩ := adjoint_exists p rb
    obtain ⟨u,prod,sum⟩ := rows_cut_read p pair ne bj test
    obtain ⟨c,sc⟩ := (s.1 w).mp (rows_cut_axis p test)
    have sj := (rows_graph_arithmetic p s sb sb j).2.2.mp bj
    have su := (rows_graph_arithmetic p s sc sj u).2.1.mp prod
    have eq := s.2.2.1 sum st su sa
    have nz := cj_ne (fun z => ne ((rows_graph_null p s sb).mpr z))
    have diff : v + -t' = c*b'† := by rw [eq,addC t',addA,addN,add0]
    rw [diff,chartInv_nonzero nz,mulA,mulI nz,mul1]
    exact sc
  refine ⟨out,?_⟩
  intro sd
  obtain ⟨w,_,hit,_⟩ := rows_cut_total p x y rt rb
  exact rows_graph_injective p s (out hit) sd ▸ hit

#print axioms rows_divide
end Concise.FieldModel.RowField
