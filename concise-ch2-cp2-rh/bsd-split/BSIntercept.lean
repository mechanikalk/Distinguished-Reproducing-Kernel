import BSValue
import BSSquares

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


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- The rational line is evaluated on the vertical through the
    opposite split point. Keep the line value, including its sign. -/
def BSIntercept (Q : X → X → Prop) (e o a q m d W : X) : Prop :=
  ∃ b v l, IntrinsicSum Q a b o ∧ IntrinsicSum Q q b v ∧
    am_mul Q e o m v l ∧ IntrinsicSum Q l d W

theorem bs_neg_sq (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (ab : IntrinsicSum Q a b o) : am_mul Q e o b b s := by
  have ra := ad_axis w aa
  have rb := az_diff_axis w ra (am_null w) ab
  obtain ⟨_,ba,_⟩ := am_total w rb a
  obtain ⟨_,bb,_⟩ := am_total w rb b
  have left := ad_right w (an_group w) (an_swap w ab) ba aa am_zero_left
  have right := ag_distrib w ab ba bb (am_zero_right w rb)
  exact am_move w bb am_refl am_refl (an_unique w right left)

theorem bs_diff (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b)
    (af : IntrinsicSum Q a g o) : ∃ r, IntrinsicSum Q b a r ∧
       IntrinsicSum Q g r b ∧ Aligned Q e r := by
  obtain ⟨r,ba⟩ := (an_group w).reversible.toProbeSum.total b a
  exact ⟨r,ba,az_rotate w (an_swap w af) (an_swap w ba)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).1,an_sum_axis w rb ra ba⟩

theorem bs_intercept (w : rw_marked Q e o f M D P)
    (rq : ZRational Q e o q) (rm : ZRational Q e o m) (rd : ZRational Q e o d)
    (mm : am_mul Q e o m m u) (md : am_mul Q e o m d p) (pp : IntrinsicSum Q p p j)
    (dd : am_mul Q e o d d k) (eb : IntrinsicSum Q e b x)
    (ec : IntrinsicSum Q e c y) (eg : IntrinsicSum Q e g z)
    (left : BPColumn Q e o q u j b r A) (qc : IntrinsicSum Q q c s)
    (qg : IntrinsicSum Q q g t) (bc : IntrinsicSum Q b c h) (ht : IntrinsicSum Q h t u)
    (st : am_mul Q e o s t A) (hit : am_mul Q e o r A k)
    (rc : Aligned Q e c) (rg : Aligned Q e g)
    (aa : am_mul Q e o a a S) (zero : IntrinsicSum Q q S o) :
    ∃ X' Y Z l R W, BSFactor Q e a x X' ∧ BSFactor Q e a y Y ∧ BSFactor Q e a z Z ∧
      am_mul Q e o X' Y l ∧ am_mul Q e o l Z R ∧ BSIntercept Q e o a q m d W ∧
      BSRow Q e o a W ∧ am_mul Q e o W W R := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have ra := ad_axis w aa
  obtain ⟨f',af,_⟩ := grp.inverse a
  have ff := bs_neg_sq w aa af
  obtain ⟨v,qf⟩ := plus q f'
  have hv := bs_add w (bs_rat w a rq) (bs_neg w (bs_gen w ra) af) qf
  have rv := bs_axis w ra hv
  obtain ⟨M',mv,_⟩ := am_total w (zr_axis w rm) v
  obtain ⟨W,Md⟩ := plus M' d
  have hw := bs_add w (bs_scale w rm hv mv) (bs_rat w a rd) Md
  have rp := zr_mul w rm rd md
  obtain ⟨B,_,trial⟩ := bp_column w (zr_axis w rq) (zr_axis w (zr_mul w rm rm mm))
    (zr_axis w (zr_add w rp rp pp)) (ad_axis w ff) qf
  obtain ⟨_,_,_,_,qb,bb,_⟩ := id left
  obtain ⟨X',bx,fx,rx⟩ := bs_diff w ra (ad_axis w bb) af
  obtain ⟨Y,cy,fy,ry⟩ := bs_diff w ra rc af
  obtain ⟨Z,gz,fz,_⟩ := bs_diff w ra rg af
  obtain ⟨C,yz,_⟩ := am_total w ry Z
  obtain ⟨R,xc,_⟩ := am_total w rx C
  obtain ⟨l,xy,_⟩ := am_total w rx Y
  have sq := bs_value w rv (zr_axis w rd) left trial ff zero qb qc qg bc ht st hit
    mm md pp dd fx fy fz rx mv Md yz xc
  exact ⟨X',Y,Z,l,R,W,⟨b,eb,bx⟩,⟨c,ec,cy⟩,⟨g,eg,gz⟩,xy,am_compose w xy yz xc,
    ⟨f',v,M',af,qf,mv,Md⟩,hw,sq⟩

#print axioms BSIntercept
#print axioms bs_neg_sq
#print axioms bs_diff
#print axioms bs_intercept
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
