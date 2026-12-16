import FrameSummary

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

/-- Both sides of the axis relation are covered. Only forward
    compatibility of the three operation graphs is specified. -/
def rows_graph_axis (P : X → X → Prop) (e f : X) (S : X → F → Prop) :=
  (∀ x, Radial P e x ↔ ∃ a, S x a) ∧ (∀ a, ∃ x, S x a) ∧
  (∀ {x y z a b c}, Plus P e f x y z → S x a → S y b → S z c → c=a+b) ∧
  (∀ {x y z a b c}, Times P e f x y z → S x a → S y b → S z c → c=a*b) ∧
  (∀ {x y a b}, Adjoint P e f x y → S x a → S y b → b=a†)

/-- Relate a point to its two coordinates without selecting representatives. -/
def rows_graph_plane (P : X → X → Prop) (e f : X) (S : X → F → Prop)
    (x : X) (U : Pt F) :=
  ∃ a b, Grid P e f a b x ∧ S a U.1 ∧ S b U.2

theorem rows_graph_unit (p : Spine P e f o) (s : rows_graph_axis P e f S) :
    S e 𝟙 := by
  obtain ⟨x,sx⟩ := s.2.1 𝟙
  obtain ⟨a,sa⟩ := (s.1 e).mp (.inl rfl)
  have eq := s.2.2.2.1 (p.unit_left ((s.1 _).mpr ⟨_,sx⟩)) sa sx sx
  rw [mul1] at eq
  exact eq.symm ▸ sa

theorem rows_graph_zero (p : Spine P e f o) (s : rows_graph_axis P e f S) :
    S o 𝟘 := by
  obtain ⟨a,sa⟩ := (s.1 o).mp (zero_axis p.origin)
  have se := rows_graph_unit p s
  have eq := s.2.2.1 ((Seed.moves p.incidence p.moves).plus_zero (.inl rfl) p.origin) se sa se
  exact add_cancel (eq.symm.trans (add0 _).symm) ▸ sa

theorem rows_graph_single (p : Spine P e f o) (s : rows_graph_axis P e f S)
    (sa : S x a) (sb : S x b) : a=b := by
  have rx := (s.1 x).mpr ⟨_,sa⟩
  exact (s.2.2.2.1 (p.unit_left rx) (rows_graph_unit p s) sb sa).trans (one_mul _)

theorem rows_graph_null (p : Spine P e f o) (s : rows_graph_axis P e f S)
    (sa : S x a) : x=o ↔ a=𝟘 := by
  have rx := (s.1 _).mpr ⟨_,sa⟩
  constructor
  · rintro rfl
    exact rows_graph_single p s sa (rows_graph_zero p s)
  rintro rfl
  rcases p.split rx with zero|nz
  · exact p.pin zero
  obtain ⟨y,ry,_,m,_⟩ := p.two_sided_inverse rx nz
  obtain ⟨b,sb⟩ := (s.1 _).mp ry
  exact (Fld.one_ne_zero ((s.2.2.2.1 m sa sb (rows_graph_unit p s)).trans (zero_mul _))).elim

theorem rows_graph_injective (p : Spine P e f o) (s : rows_graph_axis P e f S)
    (sx : S x a) (sy : S y a) : x=y := by
  have ops := Seed.moves p.incidence p.moves
  have rx := (s.1 x).mpr ⟨_,sx⟩
  obtain ⟨k,t⟩ := ops.solve p.origin rx ((s.1 y).mpr ⟨_,sy⟩)
  obtain ⟨b,sb⟩ := (s.1 k).mp (((p.incidence.projective_plus p.moves _ _ _).mpr t).2.1)
  have z := add_cancel ((s.2.2.1 t sx sb sy).symm.trans (add0 _).symm)
  obtain rfl := (rows_graph_null p s sb).mpr z
  exact ops.single p.origin (ops.plus_zero rx p.origin) t

/-- The reverse implications, with the output identified in the original
    carrier, follow from totality of the incidence constructions. -/
theorem rows_graph_arithmetic (p : Spine P e f o) (s : rows_graph_axis P e f S)
    (sx : S x a) (sy : S y b) (z : X) :
    (Plus P e f x y z ↔ S z (a+b)) ∧
    (Times P e f x y z ↔ S z (a*b)) ∧
    (Adjoint P e f x z ↔ S z a†) := by
  have rx := (s.1 x).mpr ⟨_,sx⟩
  have ry := (s.1 y).mpr ⟨_,sy⟩
  have val {T : X → Prop} {c : F} (total : ∃ w, T w)
      (force : ∀ {w}, T w → S w c) : T z ↔ S z c := by
    refine ⟨fun h => force h,?_⟩
    intro sz
    obtain ⟨w,k⟩ := total
    exact rows_graph_injective p s (force k) sz ▸ k
  refine ⟨val ((Seed.moves p.incidence p.moves).sum_exists p.origin rx ry) ?_,
    val (p.product rx ry) ?_,val (adjoint_exists p rx) ?_⟩
  · intro w add
    obtain ⟨c,sc⟩ := (s.1 _).mp add.1
    exact s.2.2.1 add sx sy sc ▸ sc
  · intro w mul
    obtain ⟨c,sc⟩ := (s.1 _).mp (product_axis mul)
    exact s.2.2.2.1 mul sx sy sc ▸ sc
  intro w adj
  obtain ⟨c,sc⟩ := (s.1 _).mp adj.1
  exact s.2.2.2.2 adj sx sc ▸ sc

#print axioms rows_graph_axis
#print axioms rows_graph_plane
#print axioms rows_graph_unit
#print axioms rows_graph_zero
#print axioms rows_graph_single
#print axioms rows_graph_null
#print axioms rows_graph_injective
#print axioms rows_graph_arithmetic
end Concise.FieldModel.RowsGraph
