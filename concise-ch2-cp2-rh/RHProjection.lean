import RHUnits
import RHNodes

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

/-- The three entries generate the unit by finite sums and Gaussian
    multiples. This is a Bézout certificate, expressed without a quotient. -/
def Primitive (Q : X → X → Prop) (e o i a b q : X) : Prop :=
  ∀ S : X → Prop, S a → S b → S q →
    (∀ x y z, S x → S y → IntrinsicSum Q x y z → S z) →
    (∀ x y z, Gaussian Q e o i x → S y → am_mul Q e o x y z → S z) → S e

/-- The two numerator coordinates are read from the actual plane.
    Both the ball point and its numerator are retained. -/
def Node (Q : X → X → Prop) (e o f i x p q : X) : Prop :=
  Gaussian Q e o i q ∧ (¬ SameRow Q q o) ∧ rball Q e o x ∧ am_mul Q e o q x p ∧
  ∃ a b, ap_value Q e o p e a ∧ ap_value Q e o p f b ∧
    Gaussian Q e o i a ∧ Gaussian Q e o i b ∧ Primitive Q e o i a b q

/-- Clearing two presentations in a coordinate yields s·a=q·c. -/
theorem coordinate_cross (w : rw_marked Q e o f M D P)
    (qx : am_mul Q e o q x p) (sx : am_mul Q e o s x r)
    (pa : ap_value Q e o p t a) (rc : ap_value Q e o r t c) :
    ∃ v, am_mul Q e o s a v ∧ am_mul Q e o q c v := by
  have rq := ad_axis w qx
  have rs := ad_axis w sx
  obtain ⟨d,xd,_⟩ := ap_total w x t
  obtain ⟨h,qh,_⟩ := am_total w rq d
  obtain ⟨k,sk,_⟩ := am_total w rs d
  have qa := am_move w qh am_refl am_refl (ap_unique w (ap_linear w xd qx qh) pa)
  have sc := am_move w sk am_refl am_refl (ap_unique w (ap_linear w xd sx sk) rc)
  obtain ⟨u,sq,_⟩ := am_total w rs q
  obtain ⟨v,sa,_⟩ := am_total w rs a
  exact ⟨v,sa,az_exchange w sq (aq_comm w sq rq) qa sc sa⟩

/-- A primitive numerator forces divisibility of every other denominator.
    The proof propagates the cross-products through the generated ideal. -/
theorem clearing_divides (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (h : Node Q e o f i x p q) (hs : Gaussian Q e o i s) (sx : am_mul Q e o s x r)
    (rc : ap_value Q e o r e c) (rd : ap_value Q e o r f d)
    (hc : Gaussian Q e o i c) (hd : Gaussian Q e o i d) :
    ∃ u, Gaussian Q e o i u ∧ am_mul Q e o q u s := by
  obtain ⟨_,_,_,qx,a,b,pa,pb,_,_,prim⟩ := h
  have rq := ad_axis w qx
  have rs := ad_axis w sx
  let S (y : X) := ∃ u v, Gaussian Q e o i u ∧ am_mul Q e o s y v ∧ am_mul Q e o q u v
  obtain ⟨j,sa,qc⟩ := coordinate_cross w qx sx pa rc
  obtain ⟨l,sb,qd⟩ := coordinate_cross w qx sx pb rd
  obtain ⟨m,sq,_⟩ := am_total w rs q
  have gen := prim S ⟨c,j,hc,sa,qc⟩ ⟨d,l,hd,sb,qd⟩ ⟨s,m,hs,sq,aq_comm w sq rq⟩
  have closed : S e := by
    apply gen
    · rintro y z t ⟨u,v,hu,sy,qu⟩ ⟨g,h,hg,sz,qg⟩ yz
      obtain ⟨b',ug⟩ := (an_group w).reversible.toProbeSum.total u g
      obtain ⟨c',st,_⟩ := am_total w rs t
      obtain ⟨d',qb,_⟩ := am_total w rq b'
      have dc := (an_group w).single (ag_distrib w ug qu qg qb) (ag_distrib w yz sy sz st)
      exact ⟨b',c',gaussian_add w hu hg ug,st,am_move w qb am_refl am_refl dc⟩
    rintro y z t hy ⟨u,v,hu,sz,qu⟩ yz
    have ry := ad_axis w yz
    obtain ⟨b',yu,_⟩ := am_total w ry u
    obtain ⟨c',yv,_⟩ := am_total w ry v
    obtain ⟨d',ys,_⟩ := am_total w ry s
    obtain ⟨a',yq,_⟩ := am_total w ry q
    exact ⟨b',c',gaussian_mul w hi hy hu yu,az_exchange w ys (aq_comm w ys rs) sz yz yv,
      az_exchange w yq (aq_comm w yq rq) qu yu yv⟩
  obtain ⟨u,v,hu,se,qu⟩ := closed
  exact ⟨u,hu,am_move w qu am_refl am_refl (am_congr w se (am_one_right w rs) am_refl am_refl)⟩

theorem denominator_divides (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (h : Node Q e o f i x p q) (k : Node Q e o f i x r s) :
    ∃ u, Gaussian Q e o i u ∧ am_mul Q e o q u s := by
  obtain ⟨hs,_,_,sx,_,_,rc,rd,hc,hd,_⟩ := k
  exact clearing_divides w hi h hs sx rc rd hc hd

/-- The denominator class is independent of the certified presentation.
    The same unit also rescales the full numerator. -/
theorem denominator_class (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (h : Node Q e o f i x p q) (k : Node Q e o f i x r s) :
    ∃ u, LatticeUnit Q e o i u ∧ am_mul Q e o u q s ∧ am_mul Q e o u p r := by
  obtain ⟨u,hu,qu⟩ := denominator_divides w hi h k
  obtain ⟨v,hv,sv⟩ := denominator_divides w hi k h
  have rq := ad_axis w qu
  have ru := gaussian_axis w hu
  obtain ⟨t,uv,_⟩ := am_total w ru v
  obtain ⟨a,qt,_⟩ := am_total w rq t
  have qa := am_assoc w qu uv sv qt
  have te := (am_cancel w h.2.1 qt (am_one_right w rq)).mpr (am_rev qa)
  have uq := aq_comm w qu ru
  obtain ⟨b,up,_⟩ := am_total w ru p
  have br := am_congr w (am_compose w uq h.2.2.2.1 up) k.2.2.2.1 am_refl am_refl
  exact ⟨u,⟨hu,v,hv,am_move w uv am_refl am_refl te⟩,uq,am_move w up am_refl am_refl br⟩

/-- An inverse of a nonunit Gaussian integer is in the ball. Its
    homogeneous gap is exactly the predecessor of the denominator norm. -/
theorem inverse_node (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hq : Gaussian Q e o i q) (nq : ¬ SameRow Q q o)
    (nonunit : ¬ LatticeUnit Q e o i q) :
    ∃ x a n, Node Q e o f i x e q ∧ hs_pair Q e o false q e q e a ∧
      rc_count Q e o a ∧ IntrinsicSum Q a e n ∧ NormAt Q e o q n := by
  have rq := gaussian_axis w hq
  obtain ⟨x,_,_,_,qx,_,_,_⟩ := am_inverse w rq nq
  obtain ⟨n,qn,hn⟩ := gaussian_norm w hi hq
  have nn : ¬ SameRow Q n o := fun h => nq ((norm_zero w qn).mp h)
  obtain ⟨a,ha,an⟩ := (rc_cases hn).resolve_left nn
  obtain ⟨b,qb,qd⟩ := qn
  have na : ¬ SameRow Q a o := by
    intro ao
    have en := (rc_add_zero w ao).mp (an_swap w an)
    exact nonunit ((unit_iff_norm w hi hq).mpr ⟨b,qb,am_move w qd am_refl am_refl (am_rev en)⟩)
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨m,em,_⟩ := g.inverse e
  have gap : hs_pair Q e o false q e q e a :=
    ⟨b,n,e,m,qb,qd,ap_scalar w am_unit,em,ro_back w an em⟩
  obtain ⟨c,aff⟩ := hs_total w false am_unit am_unit x x
  have nc := node_gap w qx qx qb qd aff gap
  have pos := ro_quot w (roc_nonnegative w hn) (roc_nonnegative w ha) nn (aq_comm w nc (hs_axis w aff))
  have live : ¬ SameRow Q c o := fun co => na ((am_zero w nc).mpr (.inr co))
  obtain ⟨ee,ef⟩ := ap_coordinates w (zero e).2 am_zero_left am_unit
  have node : Node Q e o f i x e q :=
    ⟨hq,nq,(hs_ball w aff).mpr ⟨pos,live⟩,qx,e,o,ee,ef,
     gaussian_real w hi (.inl (count_one w)),gaussian_real w hi (.inl (rc_null am_refl)),
     fun _ h _ _ _ _ => h⟩
  exact ⟨x,a,n,node,gap,ha,an,b,qb,qd⟩

/-- Every nonzero denominator occurs. Use the origin for units and
    numerator (1,0) for every other class. -/
theorem denominator_total (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hq : Gaussian Q e o i q) (nq : ¬ SameRow Q q o) :
    ∃ x p, Node Q e o f i x p q := by
  obtain ⟨n,qn,_⟩ := gaussian_norm w hi hq
  rcases hs_row_cases w n e with ne|ne
  · obtain ⟨t,qt,m⟩ := qn
    have tq := am_reverse w (am_move w m am_refl am_refl ne)
    have g := an_group w
    have zero := g.reversible.toProbeSum.zero (ra_origin w)
    have aff : hs_pair Q e o false e o e o e :=
      (hs_affine w).mpr ⟨o,o,ap_zero w o,(zero o).1,(zero e).2⟩
    have ho := gaussian_real w hi (.inl (rc_null am_refl))
    refine ⟨o,o,hq,nq,(hs_ball w aff).mpr (ro_unit w),am_zero_right w (gaussian_axis w hq),
      o,o,ap_zero w e,ap_zero w f,ho,ho,?_⟩
    intro S _ _ sq _ mul
    exact mul t q e (gaussian_star w hi hq qt) sq tq
  have non : ¬ LatticeUnit Q e o i q := fun unit => ne (norm_unique w qn (unit_norm w hi unit))
  obtain ⟨x,_,_,node,_⟩ := inverse_node w hi hq nq non
  exact ⟨x,e,node⟩

#print axioms coordinate_cross
#print axioms clearing_divides
#print axioms denominator_divides
#print axioms denominator_class
#print axioms inverse_node
#print axioms denominator_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
