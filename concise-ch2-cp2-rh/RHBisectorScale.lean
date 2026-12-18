import RHBisector
import RHScalarNorm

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

variable {sign : Bool} {a' b' c' x' y' z' : X}

theorem focus_probe_scale (w : rw_marked Q e o f M D P)
    (h : Focus Q e o sign c z a x j m) (norm : NormAt Q e o l u)
    (lc : am_mul Q e o l c c') (lz : am_mul Q e o l z z') (um : am_mul Q e o u m n) :
    Focus Q e o sign c' z' a x j n := by
  obtain ⟨aa,r,s,xa,ax,rs⟩ := h
  obtain ⟨v,lv,prod⟩ := norm
  obtain ⟨i,lr,_⟩ := am_total w (ad_axis w lc) r
  obtain ⟨k,vs,_⟩ := am_total w (am_star_axis w (am_star_rev w lv)) s
  exact ⟨aa,i,k,hs_first w xa lc lz lr,hs_second w ax lv lc lz vs,aq_quad w prod rs lr vs um⟩

theorem focus_target_scale (w : rw_marked Q e o f M D P)
    (h : Focus Q e o sign c z a x j m) (norm : NormAt Q e o l u)
    (la : am_mul Q e o l a a') (lx : am_mul Q e o l x x')
    (uj : am_mul Q e o u j J) (um : am_mul Q e o u m n) :
    Focus Q e o sign c z a' x' J n := by
  obtain ⟨aa,r,s,xa,ax,rs⟩ := h
  obtain ⟨v,lv,prod⟩ := norm
  have rv := am_star_axis w (am_star_rev w lv)
  obtain ⟨i,vr,_⟩ := am_total w rv r
  obtain ⟨k,ls,_⟩ := am_total w (ad_axis w la) s
  exact ⟨hs_norm w aa lv la lx prod uj,i,k,hs_second w xa lv la lx vr,hs_first w ax la lx ls,
    aq_quad w (aq_comm w prod rv) rs vr ls um⟩

/-- Full covariance of the unnormalized polynomial. This proof uses
    no inverse and applies to null probes and even zero multipliers. -/
theorem bisector_scale (w : rw_marked Q e o f M D P)
    (h : BisectorValue Q e o sign c z a x b y r)
    (lc : am_mul Q e o l c c') (lz : am_mul Q e o l z z')
    (pa : am_mul Q e o p a a') (px : am_mul Q e o p x x')
    (qb : am_mul Q e o q b b') (qy : am_mul Q e o q y y')
    (ln : NormAt Q e o l u) (pn : NormAt Q e o p v) (qn : NormAt Q e o q t)
    (vt : am_mul Q e o v t i) (ur : am_mul Q e o u r s) (is' : am_mul Q e o i s g) :
    BisectorValue Q e o sign c' z' a' x' b' y' g := by
  obtain ⟨j,m,k,n,left,right,det⟩ := h
  have ru := ad_axis w ur
  have rv := ad_axis w vt
  have rt := (norm_pair_axis w qn).1
  obtain ⟨A,um,_⟩ := am_total w ru m
  obtain ⟨B,un,_⟩ := am_total w ru n
  obtain ⟨H,vj,_⟩ := am_total w rv j
  obtain ⟨J,tk,_⟩ := am_total w rt k
  obtain ⟨I,va,_⟩ := am_total w rv A
  obtain ⟨N,tb,_⟩ := am_total w rt B
  have first := hp_minor_scale w det (am_one_right w ru) um un am_one_left am_one_left ur
  have frame := hp_transpose w (hs_axis w left.1) first
  exact ⟨H,I,J,N,focus_target_scale w (focus_probe_scale w left ln lc lz um) pn pa px vj va,
    focus_target_scale w (focus_probe_scale w right ln lc lz un) qn qb qy tk tb,
    hp_transpose w (am_closed w tb (am_closed w un (focus_axis w right)))
      (hp_minor_scale w frame vt va vj tb tk is')⟩

/-- Vanishing descends to all three incidence columns, without a
    normalization restriction on the point being tested. -/
theorem bisector_descend (w : rw_marked Q e o f M D P)
    (rc : Aligned Q e c) (ra : Aligned Q e a) (rb : Aligned Q e b)
    (rc' : Aligned Q e c') (ra' : Aligned Q e a') (rb' : Aligned Q e b')
    (probe : SamePolar Q e o sign c z c' z') (one : SamePolar Q e o sign a x a' x')
    (two : SamePolar Q e o sign b y b' y') (zero : BisectorValue Q e o sign c z a x b y o) :
    BisectorValue Q e o sign c' z' a' x' b' y' o := by
  obtain ⟨_,_,lc,lz⟩ := (polar_row_iff w rc rc').mp probe
  obtain ⟨_,_,pa,px⟩ := (polar_row_iff w ra ra').mp one
  obtain ⟨_,_,qb,qy⟩ := (polar_row_iff w rb rb').mp two
  obtain ⟨_,ln⟩ := scalar_norm w (ad_axis w lc)
  obtain ⟨_,pn⟩ := scalar_norm w (ad_axis w pa)
  obtain ⟨t,qn⟩ := scalar_norm w (ad_axis w qb)
  obtain ⟨_,vt,_⟩ := am_total w (norm_pair_axis w pn).1 t
  exact bisector_scale w zero lc lz pa px qb qy ln pn qn vt
    (am_zero_right w (norm_pair_axis w ln).1) (am_zero_right w (am_closed w vt (norm_pair_axis w qn).1))

theorem bisector_projective (w : rw_marked Q e o f M D P)
    (rc : Aligned Q e c) (ra : Aligned Q e a) (rb : Aligned Q e b)
    (rc' : Aligned Q e c') (ra' : Aligned Q e a') (rb' : Aligned Q e b')
    (probe : SamePolar Q e o sign c z c' z') (one : SamePolar Q e o sign a x a' x')
    (two : SamePolar Q e o sign b y b' y') :
    BisectorValue Q e o sign c z a x b y o ↔ BisectorValue Q e o sign c' z' a' x' b' y' o :=
  ⟨bisector_descend w rc ra rb rc' ra' rb' probe one two,
    bisector_descend w rc' ra' rb' rc ra rb (fun g h => (probe g h).symm)
      (fun g h => (one g h).symm) (fun g h => (two g h).symm)⟩

#print axioms focus_probe_scale
#print axioms focus_target_scale
#print axioms bisector_scale
#print axioms bisector_descend
#print axioms bisector_projective
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
