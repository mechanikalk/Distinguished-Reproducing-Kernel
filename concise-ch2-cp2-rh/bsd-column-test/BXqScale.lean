import BXqSquare
import BXqAdvance

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Multiply the square comparison by a. Since y ≤ ax, the spare
    term a x² pays for x y, even at the smallest positive gap. -/
theorem bxq_scale (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hp : rc_count Q e o p)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (two : IntrinsicSum Q e e n) (four : IntrinsicSum Q n n q)
    (aa : am_mul Q e o a a b) (qp : am_mul Q e o q p t) (gap : Smaller Q e o b t)
    (qa : am_mul Q e o q a g)
    (px : am_mul Q e o p x l) (ay : am_mul Q e o a y r) (next : IntrinsicSum Q z l r)
    (ax : am_mul Q e o a x m) (cap : Within Q e o y m)
    (gz : am_mul Q e o g z α) (add : IntrinsicSum Q y α β)
    (xb : am_mul Q e o x β γ) (gy : am_mul Q e o g y δ) (yd : am_mul Q e o y δ η) :
    Within Q e o γ η := by
  have hn := rc_succ (count_one w) two
  have hq := count_add w hn hn four
  have hg := count_mul w hq ha qa
  obtain ⟨c,hc,xx⟩ := cd_mul w hx hx
  obtain ⟨u,hu,yy⟩ := cd_mul w hy hy
  obtain ⟨v,hv,xz⟩ := cd_mul w hx hz
  obtain ⟨i,hi,qv⟩ := cd_mul w hq hv
  obtain ⟨j,hj,qu⟩ := cd_mul w hq hu
  obtain ⟨k,ci⟩ := (an_group w).reversible.toProbeSum.total c i
  have kj := bxq_square w ha hp hx hy hz two four aa qp gap px ay next xx yy xz qv qu ci
  obtain ⟨d,_,xy⟩ := cd_mul w hx hy
  obtain ⟨s,_,ac⟩ := cd_mul w ha hc
  obtain ⟨f',_,gv⟩ := cd_mul w hg hv
  obtain ⟨h,_,ak⟩ := cd_mul w ha (count_add w hc hi ci)
  have ds := be_mono w hx cap xy (packet_commute w ax xx ac)
  have aq := aq_comm w qa (cd_axis w ha)
  have ai := bhc_assoc w aq qv gv
  have aj := bhc_assoc w aq qu (packet_commute w yy gy yd)
  have sum := ag_distrib w add xy (packet_commute w gz xz gv) xb
  exact within_trans w (bds_harmonic_add w ds (bo_inside w) sum (ag_distrib w ci ac ai ak))
    (be_mono w ha kj ak aj)

#print axioms bxq_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
