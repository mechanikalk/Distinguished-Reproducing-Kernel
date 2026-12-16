import NativeRayTable

/-! Three ways to read a squared norm. A perpendicular pair has no finite ratio and is never assigned one. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n : X}

def RayNorm (L : X → X → X → Prop) (n : X) :=
  ∃ x y s t, TableRay L x y s t ∧ DrawRead L DrawMultiply n t s

def RayReal (L : X → X → X → Prop) (x : X) :=
  ∃ a b, RayNorm L a ∧ RayNorm L b ∧ DrawRead L DrawAdd a x b

def RayBelow (L : X → X → X → Prop) (x y : X) :=
  ∃ n, RayNorm L n ∧ DrawRead L DrawAdd x n y

theorem ray_finite (p : Spine Q e f o) (g : RayReading Q e x y s t)
    (nt : Times Q e f n t s) : ¬ Origin Q t := by
  intro h
  obtain rfl := p.pin h
  obtain rfl := p.incidence.rays.single nt (p.times_zero_right (product_axes nt).1)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,add⟩ := g
  exact p.unit ((norm_equal p ((p.incidence.projective_plus p.moves _ _ _).mp add)).mpr p.origin ▸ p.origin)

variable (d : DualTests Q e f o) (view : PencilMeasure Q e f o L)
include d view

theorem ray_norm_iff (n : X) : RayNorm L n ↔ DrawNorm L n := by
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have c : Abelian Q e f := dilation_order p a d.2
  have mul (t s : X) := ((matches_drawings d view).mul n t s).trans
    ((measured_iff.mpr d).arithmetic.times n t s)
  apply Iff.trans _ (norm_draw d view n).symm
  constructor
  · rintro ⟨x,y,s,t,r,m⟩
    have g := (table_ray d view x y s t).mp r
    obtain ⟨ss,st,_⟩ := ray_range p a c g
    have nt := (mul t s).mp m
    exact square_remove p (unit_central c) st (ray_finite p g nt) (c nt) ss
  intro sn
  obtain ⟨x,xx,_⟩ := perpendicular_square p a e sn
  obtain ⟨s,t,h,_⟩ := (signed_domains p a o x).1
  obtain ⟨y,g⟩ := ray_from_compact p a c h
  exact ⟨_,_,_,_,(table_ray d view e y s t).mpr g,
    (mul t s).mpr (compact_ratio p a (unit_central c) xx h).2.2⟩

theorem ray_side_iff (n : X) : RayNorm L n ↔ ∃ x y, TableSide L x y n := by
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  apply ((ray_norm_iff d view n).trans (norm_draw d view n)).trans
  constructor
  · intro sn
    obtain ⟨x,xx,_⟩ := perpendicular_square p a e sn
    exact ⟨o,x,(table_side d view o x n).mpr ⟨_,((sum_laws p).reversible.zero p.origin x).1,xx⟩⟩
  rintro ⟨x,y,r⟩
  exact side_norm p a ((table_side d view x y n).mp r)

theorem ray_real_iff (x : X) : RayReal L x ↔ DrawReal L x :=
  exists_congr fun a => exists_congr fun b =>
    and_congr (ray_norm_iff d view a) (and_congr (ray_norm_iff d view b) Iff.rfl)

theorem ray_below_iff (x y : X) : RayBelow L x y ↔ DrawBelow L x y :=
  exists_congr fun n => and_congr (ray_norm_iff d view n) Iff.rfl

#print axioms RayNorm
#print axioms RayReal
#print axioms RayBelow
#print axioms ray_finite
#print axioms ray_norm_iff
#print axioms ray_side_iff
#print axioms ray_real_iff
#print axioms ray_below_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
