import NativeRaySigned
import NativeRayDraw

/-! The scaled-product test on spread and overlap recovers the entire diagonal image. Compare the resulting signed operations to the unmarked table. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n : X}

def RayRatio (Q : X → X → Prop) (e n : X) :=
  ∃ x y s t, RayReading Q e x y s t ∧ ScaledProduct Q e n t s

theorem ray_ratio (p : Spine Q e f o) (anc : Anchor Q e) (c : Abelian Q e f) (n : X) :
    RayRatio Q e n ↔ SquareValue Q e f n := by
  constructor
  · rintro ⟨_,_,_,_,_,r⟩
    exact ((scaled_product p anc c _ _ _).mp r).1
  intro sn
  obtain ⟨x,xx,_⟩ := perpendicular_square p anc e sn
  obtain ⟨s,t,g,_⟩ := (signed_domains p anc o x).1
  obtain ⟨_,reading⟩ := ray_from_compact p anc c g
  obtain ⟨st,_,nt⟩ := compact_ratio p anc (unit_central c) xx g
  exact ⟨_,_,_,_,reading,(scaled_product p anc c _ _ _).mpr ⟨sn,st,nt⟩⟩

def RayArithmetic (Q : X → X → Prop) (e : X) (L : X → X → X → Prop) :=
  RatioArithmetic L ∧
  (∀ x y s t, TableRay L x y s t ↔ RayReading Q e x y s t) ∧
  (∀ x y q, TableSide L x y q ↔ SideQuadrance Q e x y q) ∧
  (∀ x y z s t, TableVertex L x y z s t ↔ VertexReading Q e x y z s t) ∧
  (∀ n, (RayNorm L n ↔ DrawNorm L n) ∧ (RayNorm L n ↔ RayRatio Q e n) ∧
    (RayNorm L n ↔ ∃ x y, TableSide L x y n)) ∧
  (∀ x, (RayReal L x ↔ DrawReal L x) ∧ (RayReal L x ↔ ∃ a b, SideGap Q e a b x)) ∧
  (∀ x y, RayBelow L x y ↔ DrawBelow L x y) ∧
  ∀ x y z, (SideAdd Q e x y z ↔ RayReal L x ∧ RayReal L y ∧ DrawRead L DrawAdd x y z) ∧
    (SideMul Q e x y z ↔ RayReal L x ∧ RayReal L y ∧ DrawRead L DrawMultiply x y z)

theorem ray_arithmetic (d : DualTests Q e f o) (view : PencilMeasure Q e f o L) :
    RayArithmetic Q e L := by
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have c : Abelian Q e f := dilation_order p a d.2
  have real (x : X) := (ray_real_iff d view x).trans (norm_draw_real d view x)
  have ops := matches_drawings d view
  have ar := (measured_iff.mpr d).arithmetic
  refine ⟨norm_arithmetic d view,table_ray d view,table_side d view,table_vertex d view,
    fun n => ⟨ray_norm_iff d view n,((ray_norm_iff d view n).trans (norm_draw d view n)).trans
      (ray_ratio p a c n).symm,ray_side_iff d view n⟩,
    fun x => ⟨ray_real_iff d view x,(real x).trans (side_present p a x).symm⟩,
    ray_below_iff d view,?_⟩
  intro x y z
  exact ⟨(side_add p a x y z).trans (and_congr (real x) (and_congr (real y)
    ((ops.add x y z).trans (ar.plus x y z)))).symm,
    (side_mul p a c x y z).trans (and_congr (real x) (and_congr (real y)
      ((ops.mul x y z).trans (ar.times x y z)))).symm⟩

#print axioms RayRatio
#print axioms ray_ratio
#print axioms RayArithmetic
#print axioms ray_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
