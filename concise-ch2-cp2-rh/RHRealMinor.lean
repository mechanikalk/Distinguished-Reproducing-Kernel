import RHCompactColumn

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

variable {g h A B C D₀ E F G H I J N R S T U V W Y Z : X}

/-- On the real coordinate line the compact diagonal is a sum of squares.
    Exchanging the two entries preserves it. -/
theorem real_diagonal (w : rw_marked Q e o f M D P)
    (ra : am_star Q e o a a) (rb : am_star Q e o b b)
    (xx : hs_pair Q e o true a b a b i) :
    (∃ A B, am_mul Q e o a a A ∧ am_mul Q e o b b B ∧ IntrinsicSum Q A B i) ∧
      hs_pair Q e o true b a b a i := by
  obtain ⟨A,aa,_⟩ := am_total w (am_star_axis w ra) a
  obtain ⟨B,bb,_⟩ := am_total w (am_star_axis w rb) b
  obtain ⟨_,sum⟩ := (an_group w).reversible.toProbeSum.total A B
  have eq := hs_unique (sign := true) w ⟨a,A,B,B,ra,aa,hs_pair_product w rb bb,am_refl,sum⟩ xx
  have ab := (ag_rows w am_refl am_refl eq).mp sum
  exact ⟨⟨A,B,aa,bb,ab⟩,b,B,A,A,rb,bb,hs_pair_product w ra aa,am_refl,an_swap w ab⟩

/-- On real representatives, the compact quadrance times the product
    of the diagonals is the square of the oriented two by two minor. -/
theorem real_quadrance (w : rw_marked Q e o f M D P)
    (ra : am_star Q e o a a) (rb : am_star Q e o b b)
    (rc : am_star Q e o c c) (rd : am_star Q e o d d)
    (first : hs_pair Q e o true a b a b i) (second : hs_pair Q e o true c d c d j)
    (den : am_mul Q e o i j N) (read : hs_read Q e o true a b c d q t)
    (minor : hp_minor Q e o a b c d r) (sq : am_mul Q e o r r s) :
    am_mul Q e o q N s := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have xa : hp_coords Q e o f (a,b,o) b :=
    ⟨⟨am_star_axis w ra,am_star_axis w rb,am_null w⟩,o,am_zero_left,(zero b).2⟩
  have yb : hp_coords Q e o f (c,d,o) d :=
    ⟨⟨am_star_axis w rc,am_star_axis w rd,am_null w⟩,o,am_zero_left,(zero d).2⟩
  have ca : hp_correct Q e o true (a,b,o) (a,b,o) :=
    ⟨b,o,ra,rb,am_star_zero,am_refl,am_refl⟩
  have cb : hp_correct Q e o true (c,d,o) (c,d,o) :=
    ⟨d,o,rc,rd,am_star_zero,am_refl,am_refl⟩
  have ab : hp_wedge Q e o (a,b,o) (c,d,o) (o,o,r) :=
    ⟨⟨o,o,am_zero_right w xa.1.2.1,am_zero_left,(zero o).1⟩,
     ⟨o,o,am_zero_left,am_zero_right w xa.1.1,(zero o).1⟩,minor⟩
  have dot : hp_dot Q e o (o,o,r) (o,o,r) s :=
    ⟨o,o,s,s,am_zero_left,am_zero_left,sq,(zero s).1,(zero s).1⟩
  have rq := am_star_axis w (hs_laws w read).2.1
  obtain ⟨u,v,l,m,g,h,xx,yy,xy,yx,ij,lm,ng,div,qt⟩ := read
  have det := hp_binet w xa.1 yb.1 ab ab (hp_read_dot w xa xa ca xx)
    (hp_read_dot w xa yb cb xy) (hp_read_dot w yb xa ca yx) (hp_read_dot w yb yb cb yy) dot
  obtain ⟨z,qg,_⟩ := am_total w rq g
  have tg := (hs_div_exact w (am_closed w ij (hs_axis w yy)) ng).mp div
  have diff : hp_minor Q e o u l m v z :=
    ⟨g,h,ij,lm,ad_right w (an_group w) (an_swap w qt) tg qg am_one_left⟩
  exact am_move w qg am_refl (am_congr w ij den (hs_unique w xx first) (hs_unique w yy second))
    (hp_minor_unique w diff det)

/-- The product of the direct and exchanged minors is itself a minor.
    Its rows are (sum of squares, product) of the two input rows. -/
theorem exchanged_minor (w : rw_marked Q e o f M D P)
    (left : hp_minor Q e o a b c d m) (right : hp_minor Q e o a b d c n)
    (aa : am_mul Q e o a a A) (bb : am_mul Q e o b b B)
    (cc : am_mul Q e o c c C) (dd : am_mul Q e o d d D₀)
    (ab : am_mul Q e o a b h) (cd : am_mul Q e o c d k)
    (x : IntrinsicSum Q A B i) (y : IntrinsicSum Q C D₀ j)
    (mn : am_mul Q e o m n z) : hp_minor Q e o i h j k z := by
  have rb := ad_axis w bb
  have rc := ad_axis w cc
  have rd := ad_axis w dd
  obtain ⟨_,_,⟨_,_,ak,hd,qi⟩,⟨_,_,kb,ch,sj⟩,ij⟩ := hp_cross_pair w rb rc
    (hp_transpose w rc left) (hp_transpose w rd right)
    aa ab cd cc (aq_comm w ab rb) bb dd (aq_comm w cd rd) mn
  obtain ⟨p,xk,_⟩ := am_total w (an_sum_axis w (ad_axis w ak) (am_closed w bb rb) x) k
  obtain ⟨q,hy,_⟩ := am_total w (ad_axis w hd) j
  exact ⟨p,q,xk,hy,raq_medial w qi sj
    (ag_distrib w (an_swap w y) hd (aq_comm w ch (ad_axis w hd)) hy) ij
    (ad_right w (an_group w) x ak (aq_comm w kb (am_closed w bb rb)) xk)⟩

#print axioms real_diagonal
#print axioms real_quadrance
#print axioms exchanged_minor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
