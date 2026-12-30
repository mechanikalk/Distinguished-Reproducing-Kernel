import BViReturn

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

/-- At a common hit, removing the common cubic term and E times
    the abscissa leaves (A − E)x + B congruent to J. -/
theorem bgd_pair_cell (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hE : Whole Q e o E) (hJ : Whole Q e o J)
    (hp : CountPrime Q e o p) (c : BQCell Q e o p t x y)
    (left : BUHit Q e o A B p t) (right : BUHit Q e o E J p t)
    (Eg : IntrinsicSum Q E g A) (gx : am_mul Q e o g x v)
    (vB : IntrinsicSum Q v B u) : BVAt Q e o p u J := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have first := (bu_cell w hA hB hp c).mp left
  have last := (bu_cell w hE hJ hp c).mp right
  obtain ⟨_,_,div⟩ := c
  have hx := div.2.1
  have hy := div.1
  obtain ⟨r,cube,_⟩ := denominator_cube w (cd_axis w hx)
  obtain ⟨s,Ex,_⟩ := am_total w (am_star_axis w (whole_real w hE)) x
  obtain ⟨d,Ax,_⟩ := am_total w (am_star_axis w (whole_real w hA)) x
  obtain ⟨a,rs⟩ := plus r s
  obtain ⟨b,rd⟩ := plus r d
  obtain ⟨l,bB⟩ := plus b B
  obtain ⟨k,aJ⟩ := plus a J
  have av := defect_assoc w rs (ad_right w grp Eg Ex gx Ax) rd
  have au := az_rotate w av vB bB
  obtain ⟨Y,yy,Yl⟩ := (bcv_probe w hp hA hB hx hy
    (show BCvValue Q e o A B p x l from ⟨r,d,b,l,cube,Ax,rd,bB,bv_equal w hp am_refl⟩)).mp first
  obtain ⟨Z,yy',Zk⟩ := (bcv_probe w hp hE hJ hx hy
    (show BCvValue Q e o E J p x k from ⟨r,s,a,k,cube,Ex,rs,aJ,bv_equal w hp am_refl⟩)).mp last
  have Yk := bcv_at_move w Zk (am_congr w yy' yy am_refl am_refl) am_refl
  obtain ⟨q,kq⟩ := grp.reversible.onto k l
  have oq := bv_diff w hp Yk Yl (zero Y).2 kq
  have nq := bv_blank w (bv_diff w hp oq (bv_equal w hp am_refl) (zero q).1 (zero q).2)
  exact bv_diff w hp (bv_equal w hp am_refl) ⟨q,kq,nq⟩ au aJ

/-- Two shared grid cells at distinct abscissas determine both
    coefficients modulo the very prime used for the cell tests. -/
theorem bgd_pair (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hE : Whole Q e o E) (hJ : Whole Q e o J) (hp : CountPrime Q e o p)
    (c : BQCell Q e o p t x y) (d : BQCell Q e o p s a b)
    (xp : Smaller Q e o x p) (ap : Smaller Q e o a p)
    (h1 : BUHit Q e o A B p t) (h2 : BUHit Q e o A B p s)
    (ne : ¬ SameRow Q x a)
    (h3 : BUHit Q e o E J p t) (h4 : BUHit Q e o E J p s) :
    BVAt Q e o p A E ∧ BVAt Q e o p B J := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨g,Eg⟩ := grp.reversible.onto E A
  have hg := bpo_diff w hA hE (an_swap w Eg)
  have rg := am_star_axis w (whole_real w hg)
  obtain ⟨v,gx,_⟩ := am_total w rg x
  obtain ⟨r,ga,_⟩ := am_total w rg a
  obtain ⟨u,vB⟩ := plus v B
  obtain ⟨l,rB⟩ := plus r B
  have uJ := bgd_pair_cell w hA hB hE hJ hp c h1 h3 Eg gx vB
  have lJ := bgd_pair_cell w hA hB hE hJ hp d h2 h4 Eg ga rB
  obtain ⟨_,_,cx⟩ := c
  obtain ⟨_,_,da⟩ := d
  have hx := cx.2.1
  have ha := da.2.1
  obtain ⟨k,xk⟩ := grp.reversible.onto x a
  have hk := bpo_diff w (.inl ha) (.inl hx) (an_swap w xk)
  obtain ⟨z,gk,_⟩ := am_total w rg k
  have uz := bp_swap w (ag_distrib w xk gx gk ga) rB vB
  have nz := bv_blank w (bv_diff w hp uJ lJ uz (zero J).2)
  have ng := bcv_cancel_gap w hp hx ha xp ap ne xk hg
    (aq_comm w gk (am_star_axis w (whole_real w hk))) nz
  have nv := bv_null_scale w (.inl hx) ng (aq_comm w gx (cd_axis w hx))
  exact ⟨⟨g,Eg,ng⟩,bv_diff w hp (show BVAt Q e o p v o from ⟨v,(zero v).1,nv⟩)
    uJ vB (zero J).1⟩

#print axioms bgd_pair_cell
#print axioms bgd_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
