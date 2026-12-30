import BCvReflectCount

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

/-- The cubic and linear terms cancel on reflected abscissas.
    The two original constant terms sum to the reflected label pair. -/
theorem bcv_reflect (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (BB : IntrinsicSum Q B B E)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (flip : BCvFlip Q e o p x y) (xt : BCvValue Q e o A B p x t)
    (tr : IntrinsicSum Q t r E) : BCvValue Q e o A B p y r := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨d,xy,nd⟩ := flip
  obtain ⟨a,xa⟩ := grp.reversible.onto x o
  have ha := whole_neg w (.inl hx) xa
  have ya : BVAt Q e o p y a := ⟨d,an_swap w (ro_back w (an_swap w xy) xa),nd⟩
  obtain ⟨_,_,_,v,⟨i,xx,xi⟩,Ax,ix,xB,vt⟩ := xt
  obtain ⟨_,_,b,c,l,m,_,cy,Ay,bc,lB,_⟩ := bu_error w hA hB (.inl hy) (.inl hx)
  refine ⟨b,c,l,m,cy,Ay,bc,lB,?_⟩
  obtain ⟨_,yy,yj⟩ := cy
  have rx := cd_axis w hx
  have aa := signed_product_cancel w rx rx xx (show hs_sign Q o false x a from xa)
    (show hs_sign Q o false x a from xa)
  obtain ⟨u,ai,_⟩ := am_total w (am_star_axis w (whole_real w ha)) i
  obtain ⟨s,Aa,_⟩ := am_total w (ad_axis w Ax) a
  obtain ⟨g,us⟩ := plus u s
  obtain ⟨n,gB⟩ := plus g B
  have neg := bp_grid w (ad_right w grp xa xi ai am_zero_left)
    (ag_distrib w xa Ax Aa (am_zero_right w (ad_axis w Ax))) (zero o).1 ix us
  have vn := bp_grid w neg BB (zero E).1 xB gB
  have cube := bv_mul w hp ha (.inl (count_mul w hx hx xx)) ya
    (bv_mul w hp ha ha ya ya yy aa) yj ai
  have linear := bv_mul w hp hA ha (bv_equal w hp am_refl) ya Ay Aa
  have mn := bv_add w hp (bv_add w hp cube linear bc us) (bv_equal w hp am_refl) lB gB
  obtain ⟨_,vm⟩ := plus v m
  exact bv_diff w hp vt (bv_add w hp (bv_equal w hp am_refl) mn vm vn) vm tr

#print axioms bcv_reflect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
