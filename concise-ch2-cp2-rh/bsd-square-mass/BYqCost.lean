import BYpModel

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

/-- A magnitude and its original signed entry have the same square. -/
theorem byq_cost_sq (w : rw_marked Q e o f M D P)
    (sign : SameRow Q z x ∨ IntrinsicSum Q x z o)
    (xx : am_mul Q e o x x a) : am_mul Q e o z z a := by
  rcases sign with zx|xz
  · exact am_move w xx (am_rev zx) (am_rev zx) am_refl
  exact bs_neg_sq w xx xz

/-- At a = p c the determinant and the recurrence give
    a + F(p) F(c) F(a) = p F(c)² + F(a)². Taking magnitudes
    only on the mixed term bounds a using these same three entries. -/
theorem byq_cost (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (power : rpow_at Q e o p k c) (pc : am_mul Q e o p c a)
    (sizeP : BSmSize Q e o (BUCoeff Q e o A B h) p u)
    (sizeC : BSmSize Q e o (BUCoeff Q e o A B h) c x)
    (sizeA : BSmSize Q e o (BUCoeff Q e o A B h) a y)
    (xx : am_mul Q e o x x α) (yy : am_mul Q e o y y β)
    (px : am_mul Q e o p α γ) (xy : am_mul Q e o x y δ) (ax : am_mul Q e o u δ η)
    (add : IntrinsicSum Q γ β d) (mix : IntrinsicSum Q d η n) : Within Q e o a n := by
  have law := bu_law w hA hB hh
  have hc := bmo_count w hp.1 power
  have ha := count_mul w hp.1 hc pc
  have na := aq_live w pc hp.2.1 (bmo_live w hp.2.1 power)
  obtain ⟨b,hb,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨z,bz⟩ := (bu_data w law).1 b hb (aq_live w pa hp.2.1 na)
  obtain ⟨hu,U,pU,su⟩ := sizeP
  obtain ⟨hx,V,cV,sx⟩ := sizeC
  obtain ⟨hy,W,aW,sy⟩ := sizeA
  have VV := byq_cost_sq w sx xx
  have WW := byq_cost_sq w sy yy
  obtain ⟨_,_,pV,UW,step⟩ := be_column_pair w law hp keep pU hc pc pa cV aW bz
  obtain ⟨i,Vz,_⟩ := am_total w (ad_axis w VV) z
  have det := byp_det w law hp keep power pc pa cV aW bz Vz WW
  obtain ⟨j,VW,_⟩ := am_total w (ad_axis w VV) W
  obtain ⟨l,prod,_⟩ := am_total w (ad_axis w UW) j
  have split := ag_distrib w step Vz (packet_commute w pV VV px)
    (packet_commute w UW VW prod)
  have signed := az_rotate w det split (an_swap w add)
  have bound := bq_box_mul w ⟨u,hu,bo_inside w,su⟩
    (bq_box_mul w ⟨x,hx,bo_inside w,sx⟩ ⟨y,hy,bo_inside w,sy⟩ VW xy) prod ax
  obtain ⟨m,lm⟩ := (an_group w).reversible.onto l o
  have hd := count_add w (count_mul w hp.1 (count_mul w hx hx xx) px)
    (count_mul w hy hy yy) add
  exact bk_upper w (be_plus w (be_self w hd) (be_neg w lm bound) (ro_back w signed lm) mix)

#print axioms byq_cost_sq
#print axioms byq_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
