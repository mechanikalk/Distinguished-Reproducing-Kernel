import RowsGraphTables

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.RowsGraph
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction Generation OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Radial Grid Plus Times Origin)
open NativeIncidenceDiagram.PencilMoves (product_axis zero_axis)
open Probes (Entries)
open FrameBridge PhaseGrowth EventFrame
variable {F X : Type} [Fld F] {K : X → X → X → Prop} {P : X → X → Prop}
variable {e f o x y z : X} {a b c : F} {U V W Z : Pt F} {S : X → F → Prop}

variable {G : X → X → F} {B : X → Pt F}

theorem rows_graph_from_gram (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) :
    let T := fun x a => (G x e,G x f)=(a,𝟘)
    rows_graph_axis (Links K) e f T ∧
      ∀ x y z, Projective.pairing (Links K) e x y z ↔ T z (G x y) := by
  intro T
  obtain ⟨onto,axis,_⟩ := axis_code r link her span
  have radial {x a} (t : T x a) := (axis x).mpr (congrArg Prod.snd t)
  have first {x a} (t : T x a) : G x e=a := congrArg Prod.fst t
  refine ⟨⟨?_,?_,?_,?_,?_⟩,pairing_readback r link her span⟩
  · intro x
    exact ⟨fun h0 => ⟨_,pair_eq rfl ((axis x).mp h0)⟩,fun ⟨_,t⟩ => radial t⟩
  · intro a
    obtain ⟨x,rx,m⟩ := onto a
    exact ⟨_,pair_eq m ((axis x).mp rx)⟩
  · intro x y z a b c k sx sy sz
    have v := (scalar_readback r link her span (radial sx) (radial sy) z).1.mp k
    rw [←first sx,←first sy,←first sz]
    exact congrArg Prod.fst v
  · intro x y z a b c k sx sy sz
    have v := (scalar_readback r link her span (radial sx) (radial sy) z).2.1.mp k
    rw [←first sx,←first sy,←first sz]
    exact congrArg Prod.fst v
  intro x y a b k sx sy
  have v := (scalar_readback r link her span (radial sx) (radial sx) y).2.2.mp k
  rw [←first sx,←first sy]
  exact congrArg Prod.fst v

/-- Once the two coordinate columns are callable, their Hermitian
    formula realizes every native pairing and supplies row closure. -/
theorem rows_graph_selected (r : ReturnsAt K e f o) (s : rows_graph_axis (Links K) e f S)
    (read : ∀ x, rows_graph_plane (Links K) e f S x (B x)) :
    let A := fun x y => h (B x) (B y)
    (∀ x y, K x y o ↔ A x y= -𝟙) ∧
    (∀ x y, (A x y)† = A y x) ∧ RowSpan A ∧
    (∀ x y z, Projective.pairing (Links K) e x y z ↔ S z (A x y)) := by
  intro A
  refine ⟨fun x y => (RayCycle.compact_link r).trans
    (rows_graph_edge r.spine (links_tests r.datum).1.geometry.anchor s (read x) (read y)),
    ?_,?_,fun x y => rows_graph_pair r.spine s (read x) (read y)⟩
  · intro x y
    unfold A
    fring [h]
  intro x y a b
  obtain ⟨p,formula⟩ := model_span F (B x) (B y) a b
  obtain ⟨w,dw⟩ := rows_graph_right r.spine s p
  have old := (rows_graph_rows r.spine s (read w) dw).mp (fun _ => Iff.rfl)
  exact ⟨w,fun z => (congrArg (fun u => h u (B z)) old).trans (formula (B z))⟩

omit [Fld F] in
/-- Given a candidate field-valued table, the diagonal marks recover
    the two columns. The field operations were specified on the axis only. -/
theorem rows_graph_columns (p : Spine P e f o)
    (read : ∀ x y z, Projective.pairing P e x y z → S z (G x y)) (x : X) :
    rows_graph_plane P e f S x (G x e,G x f) := by
  obtain ⟨u,v,g⟩ := p.cover x
  obtain ⟨l,j⟩ := SymmetryTest.frame_pairings p g
  exact ⟨u,v,g,read _ _ _ l,read _ _ _ j⟩

theorem rows_graph_gram_iff (r : ReturnsAt K e f o) (G : X → X → F) :
    ((∀ x y, K x y o ↔ G x y= -𝟙) ∧ (∀ x y, (G x y)† = G y x) ∧ RowSpan G) ↔
    ∃ S : X → F → Prop, rows_graph_axis (Links K) e f S ∧
      ∀ x y z, Projective.pairing (Links K) e x y z → S z (G x y) := by
  constructor
  · rintro ⟨link,her,span⟩
    obtain ⟨s,read⟩ := rows_graph_from_gram r link her span
    exact ⟨_,s,fun x y z => (read x y z).mp⟩
  rintro ⟨S,s,read⟩
  let D := fun x => (G x e,G x f)
  have col : ∀ x, rows_graph_plane (Links K) e f S x (D x) :=
    rows_graph_columns r.spine read
  obtain ⟨link,her,span,pair⟩ := rows_graph_selected r s col
  have eq (x y : X) : G x y=h (D x) (D y) := by
    obtain ⟨z,_,k,_⟩ := pair_value r.spine x y
    exact rows_graph_single r.spine s (read _ _ _ k) ((pair x y z).mp k)
  refine ⟨fun x y => by rw [eq]; exact link x y,fun x y => by rw [eq,eq y]; exact her x y,?_⟩
  intro x y a b
  obtain ⟨w,t⟩ := span x y a b
  exact ⟨w,fun z => by rw [eq w z,eq x z,eq y z]; exact t z⟩

/-- Make the extra data required by the function presentation explicit.
    Only the two mark columns are selected. -/
theorem rows_graph_presentation_iff (r : ReturnsAt K e f o) (F : Type) [Fld F] :
    (∃ G : X → X → F, (∀ x y, K x y o ↔ G x y= -𝟙) ∧
      (∀ x y, (G x y)† = G y x) ∧ RowSpan G) ↔
    ∃ S : X → F → Prop, rows_graph_axis (Links K) e f S ∧
      ∃ B : X → Pt F, ∀ x, rows_graph_plane (Links K) e f S x (B x) := by
  constructor
  · rintro ⟨G,ok⟩
    obtain ⟨S,s,read⟩ := (rows_graph_gram_iff r G).mp ok
    exact ⟨S,s,fun x => (G x e,G x f),rows_graph_columns r.spine read⟩
  rintro ⟨S,s,B,read⟩
  obtain ⟨link,her,span,_⟩ := rows_graph_selected r s read
  exact ⟨_,link,her,span⟩

#print axioms rows_graph_from_gram
#print axioms rows_graph_selected
#print axioms rows_graph_columns
#print axioms rows_graph_gram_iff
#print axioms rows_graph_presentation_iff
end Concise.FieldModel.RowsGraph
