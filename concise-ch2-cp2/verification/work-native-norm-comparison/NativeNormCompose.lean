import NativeNormParts

/-! The formulas for addition and multiplication use only operations drawn on the same table. They agree with the scalar operations in both directions. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b r z w k n : X}

def DrawPairSum (L : X → X → X → Prop) (a b r s u v : X) :=
  DrawRead L DrawAdd a r u ∧ DrawRead L DrawAdd b s v

def DrawPairProduct (L : X → X → X → Prop) (a b r s u v : X) :=
  ∃ l m n k, DrawRead L DrawMultiply a r l ∧ DrawRead L DrawMultiply b s m ∧
    DrawRead L DrawMultiply a s n ∧ DrawRead L DrawMultiply b r k ∧
    DrawRead L DrawAdd m u l ∧ DrawRead L DrawAdd n k v

def DrawFormulas (L : X → X → X → Prop) (i : X) :=
  DrawCoordinates L i ∧
  (∀ a b, DrawReal L a → DrawReal L b → DrawUnique L (fun x => DrawParts L i x a b)) ∧
  (∀ x a b, DrawParts L i x a b ↔ TableCoordinates L i x a b) ∧
  ∀ x y z a b r s, DrawParts L i x a b → DrawParts L i y r s →
    (DrawRead L DrawAdd x y z ↔ ∃ u v, DrawPairSum L a b r s u v ∧ DrawParts L i z u v) ∧
    (DrawRead L DrawMultiply x y z ↔ ∃ u v, DrawPairProduct L a b r s u v ∧ DrawParts L i z u v)

variable (d : DualTests Q e f o) (v0 : PencilMeasure Q e f o L)
include d v0

theorem norm_draw_sum (a b r s u v : X) :
    DrawPairSum L a b r s u v ↔ CartesianSum Q e f a b r s u v := by
  have plus (x y z : X) := ((matches_drawings d v0).add x y z).trans
    ((measured_iff.mpr d).arithmetic.plus x y z)
  exact and_congr (plus a r u) (plus b s v)

theorem norm_draw_product (a b r s u v : X) :
    DrawPairProduct L a b r s u v ↔ CartesianProduct Q e f a b r s u v := by
  have plus (x y z : X) := ((matches_drawings d v0).add x y z).trans
    ((measured_iff.mpr d).arithmetic.plus x y z)
  have mul (x y z : X) := ((matches_drawings d v0).mul x y z).trans
    ((measured_iff.mpr d).arithmetic.times x y z)
  exact exists_congr fun l => exists_congr fun m => exists_congr fun n => exists_congr fun k =>
    and_congr (mul a r l) (and_congr (mul b s m) (and_congr (mul a s n)
      (and_congr (mul b r k) (and_congr (plus m u l) (plus n k v)))))

theorem norm_formulas (phase : TablePhase L i) : DrawFormulas L i := by
  refine ⟨norm_coordinates d v0 phase,fun _ _ => norm_build d v0 phase,norm_triangle d v0 phase,?_⟩
  intro x y z a b r s hx hy
  have h := d.1.geometry
  have c : Abelian Q e f := dilation_order h.spine h.anchor d.2
  have k := matches_drawings d v0
  have ar := (measured_iff.mpr d).arithmetic
  have cx := (norm_cartesian d v0 _ _ _ _).mp hx
  have cy := (norm_cartesian d v0 _ _ _ _).mp hy
  have plus := ((k.add x y z).trans (ar.plus x y z)).trans (Cartesian.plus_iff h.spine cx cy)
  have mul := ((k.mul x y z).trans (ar.times x y z)).trans
    (Cartesian.times_iff h.spine c ((norm_phase d v0 i).mp phase) cx cy)
  exact ⟨plus.trans (exists_congr fun u => exists_congr fun v =>
      and_congr (norm_draw_sum d v0 a b r s u v).symm (norm_cartesian d v0 i z u v).symm),
    mul.trans (exists_congr fun u => exists_congr fun v =>
      and_congr (norm_draw_product d v0 a b r s u v).symm (norm_cartesian d v0 i z u v).symm)⟩

theorem norm_all_frames {U : X → X → Prop} (src : Source Q e U) :
    ∃ i j, i≠j ∧ (∀ x, TablePhase L x ↔ x=i ∨ x=j) ∧ DrawFormulas L i ∧ DrawFormulas L j := by
  obtain ⟨_,i,j,ne,_,all⟩ := source_phases d src
  have eq (x : X) := (table_phase_image d.1.geometry (sight_row_graph d v0) x).trans (all x)
  exact ⟨i,j,ne,eq,norm_formulas d v0 ((eq i).mpr (.inl rfl)),
    norm_formulas d v0 ((eq j).mpr (.inr rfl))⟩

#print axioms DrawPairSum
#print axioms DrawPairProduct
#print axioms DrawFormulas
#print axioms norm_draw_sum
#print axioms norm_draw_product
#print axioms norm_formulas
#print axioms norm_all_frames
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
