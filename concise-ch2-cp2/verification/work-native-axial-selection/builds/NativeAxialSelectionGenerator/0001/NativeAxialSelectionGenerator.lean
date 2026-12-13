import NativeIntrinsicTestDual

set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

/-! An axial unit of trace zero gives the skew displacement twice that unit.
Conversely it suffices that self-adjoint factors commute with all scalars. -/

theorem phase_generator (p : Spine Q e f o) (anc : Anchor Q e)
    (h : ∃ y, Adjoint Q e f x y ∧ Times Q e f x y e ∧ Plus Q e f x y o) :
    Generator Q e x := by
  obtain ⟨y,g,xy,s⟩ := h
  have ops := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  have add := p.incidence.projective_plus p.moves
  have star {a b} (v : Adjoint Q e f a b) :=
    (projective_star_iff p).mpr (adjoint_conjugate p anc v)
  have nx := (live_factors p ((mul _ _ _).mpr xy) p.unit).1
  have ne : x≠y := fun eq => nx (p.double_zero ⟨_,p.origin,eq.symm ▸ s⟩)
  obtain ⟨_,_,_,_,yx,single⟩ := p.two_sided_inverse g.radial nx
  obtain rfl := single _ (.inl xy)
  obtain ⟨t,two⟩ := ops.sum_exists p.origin (a:=e) (.inl rfl) (.inl rfl)
  obtain ⟨d,xx⟩ := ops.sum_exists p.origin g.radial g.radial
  obtain ⟨c,yy⟩ := ops.sum_exists p.origin g.1 g.1
  obtain ⟨a,tt⟩ := p.product two.1 two.1
  have scale : Times Q e f t x d := by
    obtain ⟨_,tx⟩ := p.product two.1 g.radial
    exact ops.single p.origin (p.right_dist two (p.unit_left g.radial) (p.unit_left g.radial) tx) xx ▸ tx
  have disp : Plus Q e f y d x := by
    obtain ⟨_,yd⟩ := ops.sum_exists p.origin g.1 xx.1
    have ox := ops.commute p.origin (ops.plus_zero g.radial p.origin)
    exact (p.plus_assoc (ops.commute p.origin s) xx ox yd).symm ▸ yd
  have yd : Times Q e f y d t := by
    obtain ⟨_,k⟩ := p.product g.1 xx.1
    exact ops.single p.origin (p.left_dist xx yx yx k) two ▸ k
  have cd : Times Q e f c d a := by
    obtain ⟨_,k⟩ := p.product yy.1 xx.1
    exact ops.single p.origin (p.right_dist yy yd yd k)
      (p.right_dist two (p.unit_left two.1) (p.unit_left two.1) tt) ▸ k
  have fixed := star ((adjoint_unit p).add p (adjoint_unit p) two two)
  exact ⟨x,y,d,t,a,star g,ne,(add _ _ _).mpr disp,fixed,
    ⟨c,star (g.add p g xx yy),(mul _ _ _).mpr cd⟩,⟨t,fixed,(mul _ _ _).mpr tt⟩,
    (mul _ _ _).mpr scale⟩

theorem generator_phase_of_fixed (p : Spine Q e f o) (anc : Anchor Q e)
    (central : ∀ {a b z}, Adjoint Q e f a a → Times Q e f a b z → Times Q e f b a z)
    (g : Generator Q e x) :
    ∃ y, Adjoint Q e f x y ∧ Times Q e f x y e ∧ Plus Q e f x y o := by
  obtain ⟨u,v,d,y,a,uv,ne,sub,fy,⟨c,dc,cd⟩,⟨w,yw,wy⟩,yd⟩ := g
  have ops := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  have add := p.incidence.projective_plus p.moves
  have adj {a b} (v : Projective.star Q e a b) :=
    (conjugate_iff p anc).mp ((projective_star_iff p).mp v)
  have fixed := adj fy
  obtain rfl := adjoint_unique p (adj yw) fixed
  have yy := (mul _ _ _).mp wy
  have yx := (mul _ _ _).mp yd
  have vd := (add _ _ _).mp sub
  have nd : ¬ Origin Q d := by
    intro z
    exact ne (ops.single p.origin vd (ops.plus_zero (adj uv).1 z))
  have ny := (live_factors p yd nd).1
  have nx := (live_factors p yd nd).2
  have neg : Plus Q e f d c o := by
    obtain ⟨_,uc⟩ := ops.sum_exists p.origin (adj uv).radial (adj dc).1
    obtain rfl := adjoint_unique p (((adj uv).reverse p).add p (adj dc) vd uc) (adj uv)
    obtain ⟨_,s⟩ := ops.sum_exists p.origin (adj dc).radial (adj dc).1
    obtain ⟨_,t⟩ := ops.sum_exists p.origin (adj uv).1 s.1
    have eq := p.plus_assoc vd s uc t
    exact ops.cancel p.origin (eq.symm ▸ t) (ops.plus_zero (adj uv).1 p.origin) ▸ s
  obtain ⟨b,xb⟩ := adjoint_exists p (product_axes yx).2
  obtain ⟨_,yb⟩ := p.product fixed.radial xb.1
  obtain rfl := adjoint_unique p (fixed.product p xb yx (central fixed yb)) (adj dc)
  obtain ⟨_,s⟩ := ops.sum_exists p.origin xb.radial xb.1
  obtain ⟨_,ys⟩ := p.product fixed.radial s.1
  have zs := ops.single p.origin (p.left_dist s yx yb ys) neg
  have opp := cancel_factor p.incidence.rays ny (zs ▸ ys) (p.times_zero_right fixed.radial)
  obtain ⟨_,cx⟩ := p.product (product_axis yb) xb.radial
  have eq := p.cancel_right ny (p.associate cx (central fixed yx) ((mul _ _ _).mp cd)) yy
  obtain ⟨_,bx⟩ := p.product xb.1 xb.radial
  have unit := cancel_factor p.incidence.rays ny
    (commute_reassociate p yb bx (eq ▸ cx)) (p.unit_right fixed.radial)
  obtain ⟨_,_,_,inv,_,only⟩ := p.two_sided_inverse xb.radial nx
  exact ⟨b,xb,(only _ (.inr (unit ▸ bx))).symm ▸ inv,opp ▸ s⟩

theorem generator_phase (p : Spine Q e f o) (anc : Anchor Q e)
    (c : Abelian Q e f) (g : Generator Q e x) :
    ∃ y, Adjoint Q e f x y ∧ Times Q e f x y e ∧ Plus Q e f x y o :=
  generator_phase_of_fixed p anc (fun _ v => c v) g

#print axioms phase_generator
#print axioms generator_phase_of_fixed
#print axioms generator_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
