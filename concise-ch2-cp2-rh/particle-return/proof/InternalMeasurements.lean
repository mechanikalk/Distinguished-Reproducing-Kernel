import InternalSelection

set_option autoImplicit false
set_option genInjectivity false

-- RHWhole
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- Count arithmetic adapted from ReturnOrderCount to the modular suppliers. -/
theorem count_move (w : rw_marked Q e o f M D P) (h : rc_count Q e o a)
    (r : SameRow Q a b) : rc_count Q e o b := by
  rcases rc_cases h with ao|⟨x,hx,s⟩
  · exact rc_null (am_trans (am_rev r) ao)
  exact rc_succ hx ((ag_rows w am_refl am_refl r).mp s)


theorem count_one (w : rw_marked Q e o f M D P) : rc_count Q e o e :=
  rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)


theorem count_add (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) (s : IntrinsicSum Q x y z) : rc_count Q e o z := by
  refine rc_induct hy (fun b => ∀ u, IntrinsicSum Q x b u → rc_count Q e o u) ?_ ?_ z s
  · exact fun _ ao _ xu => count_move w hx ((rc_add_zero w ao).mp xu)
  intro a b _ ih step u xu
  obtain ⟨v,xv⟩ := (an_group w).reversible.toProbeSum.total x a
  exact rc_succ (ih v xv) ((rc_add_step w step xv).mp xu)


theorem count_mul (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) (m : am_mul Q e o x y z) : rc_count Q e o z := by
  have rx := ad_axis w m
  refine rc_induct hy (fun b => ∀ u, am_mul Q e o x b u → rc_count Q e o u) ?_ ?_ z m
  · exact fun _ ao _ n => rc_null ((am_zero w n).mpr (.inr ao))
  intro a b _ ih step u n
  obtain ⟨v,xv,_⟩ := am_total w rx a
  exact count_add w (ih v xv) hx (ag_distrib w step xv (am_one_right w rx) n)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHAxisGap
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p q n m a b g x d u v : X}

/-- The diagonal pairing of a scalar is its recovered norm. -/
theorem norm_pair_axis (w : rw_marked Q e o f M D P) (pn : NormAt Q e o p n) :
    ap_value Q e o p p n := by
  obtain ⟨_,star,mul⟩ := pn
  exact hs_pair_product w (am_star_rev w star) mul

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPlaneGap
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p q n m a b x d u v : X}

/-- On the entire plane the two mixed pairings plus the diagonal of the
    difference give the sum of the two original diagonals. -/
theorem plane_gap (w : rw_marked Q e o f M D P)
    (pn : ap_value Q e o p p n) (qm : ap_value Q e o q q m)
    (qx : IntrinsicSum Q q x p) (xd : ap_value Q e o x x d)
    (pq : ap_value Q e o p q a) (qp : ap_value Q e o q p b)
    (sum : IntrinsicSum Q n m u) (cross : IntrinsicSum Q a b v) :
    IntrinsicSum Q v d u := by
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,xq,_⟩ := ap_total w x q
  obtain ⟨_,ml'⟩ := total m l
  have ml := (ag_rows w am_refl am_refl (ap_unique w (ap_add w qm xq qx ml') pq)).mp ml'
  obtain ⟨k,ld⟩ := total l d
  have xp := ah_add_right w xq xd qx ld
  obtain ⟨_,bk'⟩ := total b k
  have bk := (ag_rows w am_refl am_refl (ap_unique w (ap_add w qp xp qx bk') pn)).mp bk'
  obtain ⟨_,bl⟩ := total b l
  have im := defect_assoc w bl (an_swap w ml) (an_swap w cross)
  have id' := defect_assoc w bl ld bk
  exact defect_assoc w (an_swap w im) id' (an_swap w sum)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRadialGram
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {g h : X}

/-- The spread is the mixed product divided by the diagonal product. -/
theorem read_products (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o sign e x e x i) (yy : hs_pair Q e o sign e y e y j)
    (xy : hs_pair Q e o sign e x e y a) (yx : hs_pair Q e o sign e y e x b)
    (ij : am_mul Q e o i j r) (ab : am_mul Q e o a b s)
    (read : hs_read Q e o sign e x e y q t) :
    (¬ SameRow Q r o) ∧ am_mul Q e o t r s ∧ IntrinsicSum Q q t e := by
  obtain ⟨_,_,_,_,_,_,xx',yy',xy',yx',ij',ab',nz,div,qt⟩ := read
  have same := am_congr w ij' ij (hs_unique w xx' xx) (hs_unique w yy' yy)
  have other := am_congr w ab' ab (hs_unique w xy' xy) (hs_unique w yx' yx)
  have ts := (hs_div_exact w (am_closed w ij' (hs_axis w yy')) nz).mp div
  exact ⟨fun h => nz (am_trans same h),am_move w ts am_refl same other,qt⟩


theorem radial_origin (w : rw_marked Q e o f M D P) (sign : Bool) (x : X) :
    hs_pair Q e o sign e x e o e ∧ hs_pair Q e o sign e o e x e := by
  obtain ⟨b,ob⟩ := hs_sign_total w sign o
  have eb := (rc_add_zero w ((hs_sign_zero w ob).mpr am_refl) (x := e) (y := e)).mpr am_refl
  exact ⟨(hs_affine w).mpr ⟨o,b,ap_null w (ra_origin w) x,ob,eb⟩,
    (hs_affine w).mpr ⟨o,b,ap_zero w x,ob,eb⟩⟩


/-- Either sign gives unit numerator at the origin. -/
theorem radial_inverse (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o sign e x e x i) (read : hs_read Q e o sign e x e o q t) :
    am_mul Q e o t i e := by
  obtain ⟨xo,ox⟩ := radial_origin w sign x
  exact (read_products w xx (radial_origin w sign o).1 xo ox
    (am_one_right w (hs_axis w xx)) am_one_left read).2.1


theorem radial_exists (w : rw_marked Q e o f M D P)
    (live : ¬ hs_pair Q e o sign e x e x o) : ∃ a u, hs_read Q e o sign e x e o a u :=
  (hs_domain w am_unit am_unit).mpr
    ⟨live,fun h => am_one_live w (hs_unique w (radial_origin w sign o).1 h)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRound
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- A count x splits into a multiple of d and a remainder r. The
    complementary count b satisfies r + b = d and is nonzero. -/
theorem count_remainder (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ q p r b, rc_count Q e o q ∧ am_mul Q e o d q p ∧ IntrinsicSum Q p r x ∧
      rc_count Q e o r ∧ rc_count Q e o b ∧ IntrinsicSum Q r b d ∧ ¬ SameRow Q b o := by
  have g := an_group w
  have plus := g.reversible.toProbeSum.total
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  have rd := am_star_axis w (rc_self w hd)
  obtain ⟨t,ht,te⟩ := (rc_cases hd).resolve_left nd
  -- Maintain the remainder and the distance to the predecessor of d.
  let R (y : X) := ∃ q p r b, rc_count Q e o q ∧ am_mul Q e o d q p ∧
    IntrinsicSum Q p r y ∧ rc_count Q e o r ∧ rc_count Q e o b ∧ IntrinsicSum Q r b t
  have start : ∀ a, SameRow Q a o → R a := fun a ao =>
    ⟨o,o,o,t,rc_null am_refl,am_zero_right w rd,(rc_add_zero w am_refl).mpr (am_rev ao),
      rc_null am_refl,ht,(zero t).1⟩
  have step : ∀ a y, rc_count Q e o a → R a → IntrinsicSum Q a e y → R y := by
    rintro a y _ ⟨q,p,r,b,hq,dq,pr,hr,hb,rb⟩ ay
    rcases rc_cases hb with bo|⟨v,hv,ve⟩
    · have rt := (rc_add_zero w bo).mp rb
      have re := (ag_rows w rt am_refl am_refl).mpr te
      have pd := (rc_add_step w re pr).mpr ay
      obtain ⟨l,ql⟩ := plus q e
      obtain ⟨u,du,_⟩ := am_total w rd l
      have uy := g.single (ag_distrib w ql dq (am_one_right w rd) du) pd
      exact ⟨l,u,o,t,rc_succ hq ql,du,(rc_add_zero w am_refl).mpr uy,
        rc_null am_refl,ht,(zero t).1⟩
    obtain ⟨s,rs⟩ := plus r e
    exact ⟨q,p,s,v,hq,dq,(rc_add_step w rs pr).mpr ay,rc_succ hr rs,hv,
      an_swap w (az_rotate w ve (an_swap w rs) (an_swap w rb))⟩
  obtain ⟨q,p,r,b,hq,dq,pr,hr,hb,rb⟩ := rc_induct hx R start step
  obtain ⟨u,bu⟩ := plus b e
  exact ⟨q,p,r,u,hq,dq,pr,hr,rc_succ hb bu,(rc_add_step w bu rb).mpr te,roc_live w hb bu⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBounds
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- A count witnesses the gap from x to the upper bound n. -/
def Within (Q : X → X → Prop) (e o x n : X) : Prop :=
  ∃ v, rc_count Q e o v ∧ IntrinsicSum Q x v n

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCubeBound
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Multiply two comparisons whose losses vanish together.
    The new loss is a·k+h·d when b=a+h and d=c+k. -/
theorem product_loss (w : rw_marked Q e o f M D P)
    (na : ro_real_square Q e o a) (pd : ro_positive Q e o d)
    (ac : am_mul Q e o a c i) (bd : am_mul Q e o b d j)
    (ah : IntrinsicSum Q a h b) (ck : IntrinsicSum Q c k d)
    (nh : ro_real_square Q e o h) (nk : ro_real_square Q e o k)
    (eq : SameRow Q h o → SameRow Q k o) :
    ∃ g, IntrinsicSum Q i g j ∧ ro_real_square Q e o g ∧ (SameRow Q g o ↔ SameRow Q h o) := by
  obtain ⟨l,ak,_⟩ := am_total w (ad_axis w ac) k
  obtain ⟨m,hd,_⟩ := am_total w (am_star_axis w (ro_self w nh)) d
  obtain ⟨u,ad,_⟩ := am_total w (ad_axis w ac) d
  obtain ⟨g,lm⟩ := (an_group w).reversible.toProbeSum.total l m
  have nl := ro_product w na nk ak
  have nm := ro_product w nh pd.1 hd
  refine ⟨g,az_rotate w (ag_distrib w ck ac ak ad) lm (ad_right w (an_group w) ah ad hd bd),
    ro_add w nl nm lm,?_,?_⟩
  · intro z
    have mo := (ro_proper w nl nm ((ag_rows w am_refl am_refl z).mp lm)).2
    exact ((am_zero w hd).mp mo).resolve_right pd.2
  intro ho
  exact am_trans (am_rev ((rc_add_zero w ((am_zero w hd).mpr (.inl ho))).mp lm))
    ((am_zero w ak).mpr (.inr (eq ho)))


theorem cube_loss (w : rw_marked Q e o f M D P)
    (na : ro_real_square Q e o a) (pb : ro_positive Q e o b)
    (ar : hs_cube Q e o a r) (bs : hs_cube Q e o b s)
    (ah : IntrinsicSum Q a h b) (nh : ro_real_square Q e o h) :
    ∃ g, IntrinsicSum Q r g s ∧ ro_real_square Q e o g ∧ (SameRow Q g o ↔ SameRow Q h o) := by
  obtain ⟨c,aa,ac⟩ := ar
  obtain ⟨d,bb,bd⟩ := bs
  obtain ⟨k,ck,nk,eq⟩ := product_loss w na pb aa bb ah ah nh nh (fun z => z)
  exact product_loss w na (ro_times w pb pb bb) ac bd ah ck nh nk eq.mpr


theorem inverse_positive (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (ax : am_mul Q e o a x e) : ro_positive Q e o x :=
  ⟨ro_quot w pa.1 (ro_unit w).1 pa.2 (am_reverse w ax),
    fun z => am_one_live w ((am_zero w ax).mpr (.inr z))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSectionSpan
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q R F G H J : X → X → Prop}
variable {K : X → X → X → Prop} {B : X → Prop} {e o a t u : X}

/-- Section content is a graph of the evaluation variable and output.
    Keep the coefficient fixed as the variable changes. -/
def SectionScale (Q : X → X → Prop) (e o a : X) (F : X → X → Prop) (x z : X) :=
  ∃ b, F x b ∧ am_mul Q e o a b z


def SectionAdd (Q F G : X → X → Prop) (x z : X) :=
  ∃ b c, F x b ∧ G x c ∧ IntrinsicSum Q b c z


/-- The algebraic span is the least family containing the columns,
    closed under scalar multiples, addition and equal readings. -/
def SectionSpan (Q : X → X → Prop) (e o : X) (B : X → Prop) (K : X → X → X → Prop) (F : X → X → Prop) :=
  ∀ S : (X → X → Prop) → Prop,
    (∀ t, B t → S (fun x z => B x ∧ K x t z)) →
    (∀ a G, Aligned Q e a → S G → S (SectionScale Q e o a G)) →
    (∀ G H, S G → S H → S (SectionAdd Q G H)) →
    (∀ G H, S G → Equivalent G H → S H) → S F


/-- The ambient action also respects the domain of evaluation. -/
def KeepsDomain (B : X → Prop) (R : X → X → Prop) :=
  ∀ {x y}, R x y → (B x ↔ B y)


/-- Each output label at the old point must recur at the moved point. -/
def SectionMove (R F G : X → X → Prop) :=
  ∀ {x y}, R x y → ∀ z, F x z ↔ G y z


/-- Evaluate at the inverse image, without choosing a name for it. -/
def SectionPull (R F : X → X → Prop) (y z : X) := ∃ x, R x y ∧ F x z


theorem section_column (act : TableAction K R) (dom : KeepsDomain B R) (tu : R t u) :
    SectionMove R (fun x z => B x ∧ K x t z) (fun y z => B y ∧ K y u z) := by
  intro x y xy z
  exact ⟨fun h => ⟨(dom xy).mp h.1,(act.compares xy tu z).mp h.2⟩,
    fun h => ⟨(dom xy).mpr h.1,(act.compares xy tu z).mpr h.2⟩⟩


theorem section_scale (m : SectionMove R F G) :
    SectionMove R (SectionScale Q e o a F) (SectionScale Q e o a G) := by
  intro x y xy z
  exact ⟨by rintro ⟨b,fb,ab⟩; exact ⟨b,(m xy b).mp fb,ab⟩,
    by rintro ⟨b,gb,ab⟩; exact ⟨b,(m xy b).mpr gb,ab⟩⟩


theorem section_add (m : SectionMove R F G) (n : SectionMove R H J) :
    SectionMove R (SectionAdd Q F H) (SectionAdd Q G J) := by
  intro x y xy z
  exact ⟨by rintro ⟨b,c,fb,hc,bc⟩; exact ⟨b,c,(m xy b).mp fb,(n xy c).mp hc,bc⟩,
    by rintro ⟨b,c,gb,jc,bc⟩; exact ⟨b,c,(m xy b).mpr gb,(n xy c).mpr jc,bc⟩⟩


/-- Moving the section labels suffices. The coefficient and the sum
    operations never require inverse choices. -/
theorem section_image (act : TableAction K R) (dom : KeepsDomain B R)
    (f : SectionSpan Q e o B K F) :
    ∃ G, SectionSpan Q e o B K G ∧ SectionMove R F G := by
  refine f (fun H => ∃ J, SectionSpan Q e o B K J ∧ SectionMove R H J) ?_ ?_ ?_ ?_
  · intro t bt
    obtain ⟨u,tu⟩ := act.total t
    exact ⟨fun y z => B y ∧ K y u z,fun _ col _ _ _ => col u ((dom tu).mp bt),
      section_column (B:=B) act dom tu⟩
  · rintro a H ra ⟨G,g,m⟩
    exact ⟨SectionScale Q e o a G,fun _ col mul add eq =>
      mul a G ra (g _ col mul add eq),section_scale (R:=R) (F:=H) (G:=G) m⟩
  · rintro H J ⟨A,h,m⟩ ⟨C,j,n⟩
    exact ⟨SectionAdd Q A C,fun _ col mul add eq =>
      add A C (h _ col mul add eq) (j _ col mul add eq),section_add (R:=R) (F:=H) (G:=A) (H:=J) (J:=C) m n⟩
  rintro H J ⟨G,g,m⟩ same
  refine ⟨G,g,?_⟩
  intro x y xy z
  exact (same x z).symm.trans (m xy z)


/-- An onto action identifies every transported graph with the same
    pullback, even when the input has several finite presentations. -/
theorem section_graph (act : TableAction K R) (m : SectionMove R F G) :
    Equivalent G (SectionPull R F) := by
  intro y z
  obtain ⟨x,xy⟩ := act.onto y
  exact ⟨fun g => ⟨x,xy,(m xy z).mpr g⟩,by rintro ⟨_,wy,h⟩; exact (m wy z).mp h⟩


theorem section_pull (act : TableAction K R) (dom : KeepsDomain B R)
    (f : SectionSpan Q e o B K F) :
    SectionSpan Q e o B K (SectionPull R F) ∧ SectionMove R F (SectionPull R F) ∧
      ∀ G, SectionMove R F G ↔ Equivalent G (SectionPull R F) := by
  obtain ⟨H,h,m⟩ := section_image act dom f
  have same := section_graph act m
  have move : SectionMove R F (SectionPull R F) := by
    intro x y xy z
    exact (m xy z).trans (same y z)
  refine ⟨fun _ col mul add eq => eq H _ (h _ col mul add eq) same,move,?_⟩
  intro G
  refine ⟨section_graph act,?_⟩
  intro g x y xy z
  exact (move xy z).trans (g y z).symm

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHFrameStabilizer
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {R S T : X → X → Prop} {A B C E F G H I J N U V W Y Z : X}

/-- Record a comparison symmetry fixing u by its action on v.
    No phase condition is part of this test. -/
def FixLabel (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (u v : X) (R : X → X → Prop) (a : X) :=
  TableAction K R ∧ R u u ∧ ∃ y, R v y ∧ am_mul Q e o a v y


theorem action_chain (r : TableAction K R) (s : TableAction K S) : TableAction K (Chain R S) := by
  constructor
  · intro x
    obtain ⟨y,xy⟩ := r.total x
    obtain ⟨z,yz⟩ := s.total y
    exact ⟨z,y,xy,yz⟩
  · intro z
    obtain ⟨y,yz⟩ := s.onto z
    obtain ⟨x,xy⟩ := r.onto y
    exact ⟨x,y,xy,yz⟩
  · rintro _ _ _ _ a b ⟨j,h,g⟩
    exact ⟨j,r.respects a am_refl h,s.respects am_refl b g⟩
  rintro _ _ _ _ ⟨p,xp,pu⟩ ⟨q,yq,qv⟩ z
  exact (r.compares xp yq z).trans (s.compares pu qv z)


theorem fix_realize (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : PlaneFrame Q e o n u v) (unit : NormAt Q e o a e) :
    ∃ R, FixLabel Q e o K u v R a ∧ TableAction L R ∧
      ∀ S, FixLabel Q e o K u v S a → Equivalent S R := by
  obtain ⟨b,ab,prod⟩ := unit
  obtain ⟨y,ay,_⟩ := am_total w (am_star_axis w ab) v
  have t := frame_twist w s ⟨b,ab,prod⟩ ay
  obtain ⟨R,r,h,ru,rv⟩ := frame_action w k' l' s t
  refine ⟨R,⟨r,ru,y,rv,ay⟩,h,?_⟩
  rintro S ⟨g,su,z,sv,az⟩
  have sy := g.respects am_refl ((hs_point_rows w k' l' z y).2.mp
    (am_congr w az ay am_refl am_refl)) sv
  exact frame_action_unique w k' l' t g r su sy ru rv

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHShellRadius
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- The same recovered squared radius gives both signed form diagonals. -/
theorem shell_equations (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x r) :
    (hs_pair Q e o true e x e x p ↔ IntrinsicSum Q e r p) ∧
    (hs_pair Q e o false e x e x m ↔ IntrinsicSum Q m r e) := by
  constructor
  · refine ⟨fun h => ?_,fun h => (hs_affine w).mpr ⟨r,r,xx,am_refl,h⟩⟩
    obtain ⟨a,b,xa,ab,eb⟩ := (hs_affine w).mp h
    exact (ag_rows w am_refl (am_trans (am_rev ab) (ap_unique w xa xx)) am_refl).mp eb
  constructor
  · intro h
    obtain ⟨a,b,xa,ab,eb⟩ := (hs_affine w).mp h
    exact (ag_rows w am_refl (ap_unique w xa xx) am_refl).mp (ro_back w eb (an_swap w ab))
  intro mr
  obtain ⟨v,rv⟩ := (an_group w).reversible.onto r o
  exact (hs_affine w).mpr ⟨r,v,xx,rv,ro_back w mr rv⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSectionValue
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {R S T : X → X → Prop} {A B C E F G H I J N U V W Y Z : X}
variable {Dmn : X → Prop} {W : X → X → X → Prop}

theorem section_rows (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    TableAction K (SameRow Q) ∧ TableAction L (SameRow Q) := by
  have g : TableAction K (SameRow Q) := hs_pair_to_action w k' l'
    (fun x => ⟨x,am_refl⟩) am_trans (fun a b h => ap_compat w h a b am_refl)
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
  exact ⟨g,(hs_same_group sol _).2.mp g⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHChartInverse
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

theorem divide_vector (w : rw_marked Q e o f M D P)
    (rd : Aligned Q e d) (nd : ¬ SameRow Q d o) (u : X) :
    ∃ z, am_mul Q e o d z u := by
  obtain ⟨a,ra,_,_,da,_⟩ := am_inverse w rd nd
  obtain ⟨z,au,_⟩ := am_total w ra u
  obtain ⟨_,dz,_⟩ := am_total w rd z
  exact ⟨z,am_move w dz am_refl am_refl (am_rev (am_assoc w da au am_one_left dz))⟩


/-- The signed evaluation of a tilted vector is multiplied by D. -/
theorem tilt_read (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (h : Tilt Q e o sign x y u v)
    (pu : SignedProbe Q e o sign y u a) (da : am_mul Q e o d a b) :
    SignedProbe Q e o sign y v b := by
  obtain ⟨_,z,pu',ax,uz⟩ := h
  have ax' := am_move w ax (signed_unique w pu' pu) am_refl am_refl
  obtain ⟨c,pc⟩ := signed_total w sign y x
  obtain ⟨l,ac,_⟩ := am_total w (signed_axis w pu) c
  have sum := ad_right w (an_group w) (signed_base w base pc)
    am_one_left (aq_comm w ac (signed_axis w pc)) da
  exact signed_sum w pu (signed_scale w pc ax' ac) uz sum


/-- Solve u + φ(u)x = v by first solving D a = φ(v). -/
theorem tilt_solve (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o) (v : X) :
    ∃ u, Tilt Q e o sign x y u v := by
  obtain ⟨b,pb⟩ := signed_total w sign y v
  obtain ⟨a,ad⟩ := ap_divide w (hs_axis w base) (signed_axis w pb) nd
  obtain ⟨z,ax,_⟩ := am_total w (ad_axis w ad) x
  obtain ⟨u,zu⟩ := (an_group w).reversible.onto z v
  obtain ⟨i,pi⟩ := signed_total w sign y u
  obtain ⟨c,pc⟩ := signed_total w sign y x
  obtain ⟨k,ac,_⟩ := am_total w (ad_axis w ad) c
  have ka := an_swap w (ag_distrib w (signed_base w base pc)
    (am_one_right w (ad_axis w ad)) ac ad)
  obtain ⟨l,ki⟩ := (an_group w).reversible.toProbeSum.total k i
  have ia := (an_group w).cancel ki ka
    (signed_unique w (signed_sum w (signed_scale w pc ax ac) pi zu ki) pb)
  exact ⟨u,i,z,pi,am_move w ax (am_rev ia) am_refl am_refl,an_swap w zu⟩


/-- The inverse graph is admitted exactly off the pole. -/
def ChartMetric (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v : X) :=
  ¬ hs_pair Q e o sign e x e y o ∧ ChartBack Q e o sign x y v u


theorem metric_solve (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o) (u : X) :
    ∃ v, ChartMetric Q e o sign x y u v := by
  obtain ⟨z,dz⟩ := divide_vector w (hs_axis w base) nd u
  obtain ⟨v,vz⟩ := tilt_solve w base nd z
  exact ⟨v,fun h => nd (hs_unique w base h),d,z,base,vz,dz⟩


/-- Let p = x / D. Then D times the response to u plus φ(u)p is u. -/
theorem metric_chart (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (dp : am_mul Q e o d p x)
    (h : ChartMetric Q e o sign x y u v) (pu : SignedProbe Q e o sign y u a)
    (dv : am_mul Q e o d v b) (at' : am_mul Q e o a p t) :
    IntrinsicSum Q b t u := by
  obtain ⟨_,_,z,base',tilt,dz'⟩ := h
  have dz := am_move w dz' (hs_unique w base' base) am_refl am_refl
  obtain ⟨i,k,pi,ix,vk⟩ := tilt
  have rd := hs_axis w base
  obtain ⟨j,di,_⟩ := am_total w rd i
  obtain ⟨l,dj,_⟩ := am_total w rd j
  have la := signed_unique w (signed_scale w (tilt_read w base ⟨i,k,pi,ix,vk⟩ pi di) dz dj) pu
  obtain ⟨s,dk,_⟩ := am_total w rd k
  have jx := am_compose w di ix dk
  have jp := am_move w at' (am_rev la) am_refl am_refl
  have st := am_assoc w (aq_comm w dj (am_closed w di (ad_axis w ix))) dp jp jx
  exact ag_distrib w vk dv (am_move w dk am_refl am_refl (am_rev st)) dz


theorem metric_unique (w : rw_marked Q e o f M D P)
    (h : ChartMetric Q e o sign x y u v) (k : ChartMetric Q e o sign x y u z) :
    SameRow Q v z := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
  have nd := fun z => h.1 ((hs_zero w base).mp z)
  have rd := hs_axis w base
  obtain ⟨p,dp⟩ := divide_vector w rd nd x
  obtain ⟨a,pu⟩ := signed_total w sign y u
  obtain ⟨_,dv,_⟩ := am_total w rd v
  obtain ⟨_,dz,_⟩ := am_total w rd z
  obtain ⟨_,at',_⟩ := am_total w (signed_axis w pu) p
  exact (am_cancel w nd dv dz).mpr ((an_group w).cancel
    (an_swap w (metric_chart w base dp h pu dv at'))
    (an_swap w (metric_chart w base dp k pu dz at')) am_refl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHChartDifference
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- The mixed metric expression follows by pairing the response with
    an arbitrary second direction. The evaluation point y can differ from x. -/
theorem metric_tensor (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (h : ChartMetric Q e o sign x y u v)
    (pu : SignedProbe Q e o sign y u a)
    (uk : ap_value Q e o u k b) (xk : ap_value Q e o x k c) (vk : ap_value Q e o v k g)
    (dd : am_mul Q e o d d i) (ig : am_mul Q e o i g j)
    (ac : am_mul Q e o a c m) (db : am_mul Q e o d b n) : IntrinsicSum Q j m n := by
  have rd := hs_axis w base
  obtain ⟨p,dp⟩ := divide_vector w rd (fun z => h.1 ((hs_zero w base).mp z)) x
  obtain ⟨l,dv,_⟩ := am_total w rd v
  obtain ⟨t,at',_⟩ := am_total w (signed_axis w pu) p
  obtain ⟨s,dl,_⟩ := am_total w rd l
  obtain ⟨r,dt,_⟩ := am_total w rd t
  obtain ⟨z,du,_⟩ := am_total w rd u
  have sr := ag_distrib w (metric_chart w base dp h pu dv at') dl dt du
  have iv := am_compose w dd dv dl
  obtain ⟨_,da,_⟩ := am_total w rd a
  obtain ⟨_,ax,_⟩ := am_total w (signed_axis w pu) x
  have eq := am_assoc w (aq_comm w da (signed_axis w pu)) dp (am_compose w da at' dt) ax
  have xr := am_move w ax am_refl am_refl (am_rev eq)
  obtain ⟨_,jm⟩ := (an_group w).reversible.toProbeSum.total j m
  have zn := ap_unique w (ap_add w (ap_linear w vk iv ig) (ap_linear w xk xr ac) sr jm)
    (ap_linear w uk du db)
  exact (ag_rows w am_refl am_refl zn).mp jm

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHChartDensity
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- The determinant of the inverse is a genuine reciprocal. At a zero
    denominator neither side has a witness. -/
theorem metric_det (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (dc : hs_cube Q e o d c) :
    PlaneDet Q e o f (ChartMetric Q e o sign x y) m ↔ am_mul Q e o c m e := by
  have rc := (cube_input w dc).2
  constructor
  · rintro ⟨u,v,eu,fv,uv⟩
    obtain ⟨r,cm,_⟩ := am_total w rc m
    have out := back_area w base uv eu.2 fv.2 dc cm
    exact am_move w cm am_refl am_refl (wa_unique w out (wa_unit w))
  intro cm
  have nc := fun h => am_one_live w ((am_zero w cm).mpr (.inl h))
  have nd := fun z => nc ((hs_cube_zero w dc).mpr z)
  obtain ⟨u,eu⟩ := metric_solve w base nd e
  obtain ⟨v,fv⟩ := metric_solve w base nd f
  obtain ⟨r,uv⟩ := wa_total w u v
  obtain ⟨s,cr,_⟩ := am_total w rc r
  have ef := back_area w base uv eu.2 fv.2 dc cr
  exact ⟨u,v,eu,fv,wa_compat w uv am_refl am_refl
    ((am_cancel w nc cr cm).mpr (wa_unique w ef (wa_unit w)))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHFirstResponse
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- Coefficient equations for (D + a t)(p + v t) = x + u t modulo t²,
    obtained by varying the first point. No inverse operator occurs here. -/
def FirstResponse (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v : X) :=
  ∃ d p a b s, hs_pair Q e o sign e x e y d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d p x ∧
    SignedProbe Q e o sign y u a ∧ am_mul Q e o d v b ∧ am_mul Q e o a p s ∧
    IntrinsicSum Q b s u


theorem response_iff (w : rw_marked Q e o f M D P) :
    FirstResponse Q e o sign x y u v ↔ ChartMetric Q e o sign x y u v := by
  constructor
  · rintro ⟨d,p,a,b,s,base,nd,dp,pa,dv,ap,bs⟩
    obtain ⟨z,h⟩ := metric_solve w base nd u
    obtain ⟨_,dz,_⟩ := am_total w (hs_axis w base) z
    have zv := (am_cancel w nd dz dv).mpr ((an_group w).cancel
      (an_swap w (metric_chart w base dp h pa dz ap)) (an_swap w bs) am_refl)
    obtain ⟨off,j,t,bj,⟨i,k,⟨l,read,sig⟩,ik,zk⟩,jt⟩ := h
    exact ⟨off,j,t,bj,⟨i,k,⟨l,ap_compat w read zv am_refl am_refl,sig⟩,ik,
      (ag_rows w zv am_refl am_refl).mp zk⟩,jt⟩
  intro h
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
  have nd := fun z => h.1 ((hs_zero w base).mp z)
  obtain ⟨p,dp⟩ := divide_vector w (hs_axis w base) nd x
  obtain ⟨a,pa⟩ := signed_total w sign y u
  obtain ⟨b,dv,_⟩ := am_total w (hs_axis w base) v
  obtain ⟨s,ap,_⟩ := am_total w (signed_axis w pa) p
  exact ⟨d,p,a,b,s,base,nd,dp,pa,dv,ap,metric_chart w base dp h pa dv ap⟩


theorem response_det (w : rw_marked Q e o f M D P) :
    PlaneDet Q e o f (FirstResponse Q e o sign x y) m ↔
    PlaneDet Q e o f (ChartMetric Q e o sign x y) m := by
  constructor
  · rintro ⟨u,v,a,b,h⟩
    exact ⟨u,v,(response_iff w).mp a,(response_iff w).mp b,h⟩
  rintro ⟨u,v,a,b,h⟩
  exact ⟨u,v,(response_iff w).mpr a,(response_iff w).mpr b,h⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPlaneTrace
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- For the signed evaluation φ against y, the operator sends
    v to φ(u)v + φ(v)u. -/
def RankShift (Q : X → X → Prop) (e o : X) (sign : Bool) (y u v z : X) :=
  ∃ a b, SignedProbe Q e o sign y u a ∧ SignedProbe Q e o sign y v b ∧
    FrameSum Q e o v u a b z


theorem trace_rank_total (w : rw_marked Q e o f M D P) (sign : Bool) (y u v : X) :
    ∃ z, RankShift Q e o sign y u v z := by
  obtain ⟨a,ha⟩ := signed_total w sign y u
  obtain ⟨b,hb⟩ := signed_total w sign y v
  obtain ⟨z,hz⟩ := frame_sum_total w (signed_axis w ha) (signed_axis w hb) v u
  exact ⟨z,a,b,ha,hb,hz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHIndexSum
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}
variable {ι κ : Type} {I : ι → Prop} {J : κ → Prop}
variable {H : (ι → X → Prop) → X → Prop} {G' : (κ → X → Prop) → X → Prop}
variable {u' v' : ι → X → Prop} {α β : ι}

/-- Insert an index and add its entry on the recovered axis. -/
def SumNext (Q : X → X → Prop) {ι : Type} (H : (ι → X → Prop) → X → Prop)
    (i : ι) (u : ι → X → Prop) (x : X) :=
  ∃ a b, H u a ∧ u i b ∧ IntrinsicSum Q a b x


/-- An enumeration without repetition carries its own summation rule.
    Empty packets and arbitrary index types are allowed. -/
def IndexSum (Q : X → X → Prop) (o : X) {ι : Type} (I : ι → Prop)
    (H : (ι → X → Prop) → X → Prop) :=
  ∀ C : (ι → Prop) → ((ι → X → Prop) → X → Prop) → Prop,
    C (fun _ => False) (fun _ x => x = o) →
    (∀ S F i, C S F → ¬ S i → C (fun j => S j ∨ j = i) (SumNext Q F i)) →
    C I H


theorem index_empty : IndexSum Q o (ι:=ι) (fun _ => False) (fun _ x => x = o) :=
  fun _ start _ => start


theorem index_next (sum : IndexSum Q o I H) (outside : ¬ I α) :
    IndexSum Q o (fun j => I j ∨ j = α) (SumNext Q H α) :=
  fun _ start step => step _ _ _ (sum _ start step) outside

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSixUnit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- The two roots of X²-X+1. There is no primitive root parameter in
    the datum. The witness below uses the recovered square root of -3. -/
def SixthPair (Q : X → X → Prop) (e o u v : X) :=
  Aligned Q e v ∧ IntrinsicSum Q u v e ∧ am_mul Q e o u v e


theorem sixth_pair (w : rw_marked Q e o f M D P) :
    ∃ u v, SixthPair Q e o u v := by
  have g := an_group w
  obtain ⟨d,rd,dd,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨k,rk,dk,_⟩ := ah_sum w rd rd
  obtain ⟨m,km⟩ := g.reversible.onto k e
  obtain ⟨t,rt,sq⟩ := rr_root w (az_diff_axis w rk am_unit km)
  obtain ⟨a,ra,et,_⟩ := ah_sum w am_unit rt
  obtain ⟨b,bt⟩ := g.reversible.onto t e
  have rb := az_diff_axis w rt am_unit bt
  have ab := defect_assoc w et bt dd
  obtain ⟨j,tj,_⟩ := am_total w ra t
  have tj' := ad_right w g et am_one_left sq tj
  obtain ⟨l,al,_⟩ := am_total w ra b
  have ja := ag_distrib w bt tj al (am_one_right w ra)
  have kj := az_rotate w km (an_swap w tj') et
  have prod := am_move w al am_refl am_refl (g.cancel ja (an_swap w kj) am_refl)
  obtain ⟨u,du⟩ := ap_divide w rd ra (ri_two_live w dd)
  obtain ⟨v,dv⟩ := ap_divide w rd rb (ri_two_live w dd)
  have ru := ad_axis w du
  have rv := ad_axis w dv
  have uu := (ri_double w dd).mp (aq_comm w du rd)
  have vv := (ri_double w dd).mp (aq_comm w dv rd)
  obtain ⟨z,uv⟩ := g.reversible.toProbeSum.total u v
  have sum := (ag_rows w am_refl am_refl (ri_half_unique w
    (raq_medial w uu vv uv uv ab) dd am_refl)).mp uv
  obtain ⟨h,ph,_⟩ := am_total w ru v
  obtain ⟨i,hi⟩ := g.reversible.toProbeSum.total h h
  obtain ⟨j,hj,_⟩ := am_total w ra v
  have ij := g.single (ad_right w g uu ph ph hj) hi
  have ie := ri_half_unique w (ag_distrib w vv hj hj prod) dk am_refl
  exact ⟨u,v,rv,sum,am_move w ph am_refl am_refl
    (ri_half_unique w hi dd (am_trans (am_rev ij) ie))⟩


theorem sixth_reverse (w : rw_marked Q e o f M D P) (pair : SixthPair Q e o u v) :
    SixthPair Q e o v u :=
  ⟨ad_axis w pair.2.2,an_swap w pair.2.1,aq_comm w pair.2.2 pair.1⟩


theorem sixth_square (w : rw_marked Q e o f M D P) (pair : SixthPair Q e o u v)
    (neg : IntrinsicSum Q v b o) : am_mul Q e o u u b := by
  obtain ⟨_,sum,uv⟩ := pair
  have ru := ad_axis w uv
  obtain ⟨x,xx,_⟩ := am_total w ru u
  have add := ag_distrib w sum xx uv (am_one_right w ru)
  exact am_move w xx am_refl am_refl (am_rev ((an_group w).cancel
    (ro_back w sum neg) (an_swap w add) am_refl))


theorem sixth_cube (w : rw_marked Q e o f M D P) (pair : SixthPair Q e o u v)
    (neg : IntrinsicSum Q e n o) : hs_cube Q e o u n := by
  obtain ⟨b,vb⟩ := (an_group w).reversible.onto v o
  have ru := ad_axis w pair.2.2
  obtain ⟨_,ub,_⟩ := am_total w ru b
  exact ⟨b,sixth_square w pair vb,am_move w ub am_refl am_refl
    (an_unique w (ag_distrib w vb pair.2.2 ub (am_zero_right w ru)) neg)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSixClass
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- The kernel of the sixth power, without an enumeration. -/
def MuSix (Q : X → X → Prop) (e o z : X) :=
  ∃ t, hs_cube Q e o z t ∧ am_mul Q e o t t e


theorem sign_unit (w : rw_marked Q e o f M D P) (neg : IntrinsicSum Q e n o) :
    am_mul Q e o n n e := by
  have rn := az_diff_axis w am_unit (am_null w) neg
  obtain ⟨x,nn,_⟩ := am_total w rn n
  exact am_move w nn am_refl am_refl (an_unique w
    (ag_distrib w neg (am_one_right w rn) nn (am_zero_right w rn)) (an_swap w neg))


theorem sign_mul (w : rw_marked Q e o f M D P) (neg : IntrinsicSum Q e n o)
    (op : IntrinsicSum Q x y o) : am_mul Q e o n x y := by
  obtain ⟨_,nx,_⟩ := am_total w (az_diff_axis w am_unit (am_null w) neg) x
  exact am_move w nx am_refl am_refl
    (an_unique w (ad_right w (an_group w) neg am_one_left nx am_zero_left) op)


theorem sixth_norm (w : rw_marked Q e o f M D P)
    (root : MuSix Q e o z) : NormAt Q e o z e := by
  obtain ⟨t,cube,tt⟩ := root
  have rt := ad_axis w tt
  have star : am_star Q e o t t := by
    rcases an_order_two w tt with et|et
    · exact am_star_move w am_star_one et et
    exact an_self w et
  obtain ⟨a,zz,za⟩ := cube
  obtain ⟨v,_,zv,_⟩ := am_star_total w (ad_axis w zz)
  exact ⟨v,zv,hs_cube_modulus w star zv ⟨e,tt,am_one_right w rt⟩ ⟨a,zz,za⟩ tt⟩


/-- If z³ = -1 and z is not -1, equal cubes force z²+1=z. -/
theorem sixth_quadratic (w : rw_marked Q e o f M D P)
    (neg : IntrinsicSum Q e n o) (cube : hs_cube Q e o z n) (ne : ¬ SameRow Q z n) :
    ∃ k, am_mul Q e o z z k ∧ IntrinsicSum Q k e z := by
  have rn := az_diff_axis w am_unit (am_null w) neg
  obtain ⟨a,zz,za⟩ := cube
  have rz := ad_axis w zz
  obtain ⟨k,rk,zn,_⟩ := ah_sum w rz rn
  obtain ⟨p,zp,_⟩ := am_total w rz n
  have kk := hs_equal_cubes w ⟨a,zz,za⟩
    ⟨e,sign_unit w neg,am_one_right w rn⟩ ne am_refl zn zp
  have ke := ro_back w zn (an_swap w neg)
  obtain ⟨q,kz',_⟩ := am_total w rk z
  have pn := az_rotate w (ag_distrib w (an_swap w neg) zp (am_one_right w rz)
    (am_zero_right w rz)) zn ((an_group w).reversible.toProbeSum.zero (ra_origin w) n).1
  have kz := am_move w kz' am_refl am_refl
    ((an_group w).single (ag_distrib w ke kk (am_one_right w rk) kz') pn)
  have na := ad_right w (an_group w) ke kz am_one_left zz
  exact ⟨k,am_move w zz am_refl am_refl ((an_group w).single na (an_swap w zn)),ke⟩


theorem sixth_odd (w : rw_marked Q e o f M D P) (pair : SixthPair Q e o u v)
    (neg : IntrinsicSum Q e n o) (cube : hs_cube Q e o z n) :
    SameRow Q z n ∨ SameRow Q z u ∨ SameRow Q z v := by
  rcases hs_row_cases w z n with eq|ne
  · exact .inl eq
  obtain ⟨k,zz,ke⟩ := sixth_quadratic w neg cube ne
  have g := an_group w
  obtain ⟨b,vb⟩ := g.reversible.onto v o
  have uu := sixth_square w pair vb
  have be := an_swap w (ro_back w pair.2.1 vb)
  obtain ⟨p,up⟩ := g.reversible.onto u z
  obtain ⟨t,uz⟩ := g.reversible.toProbeSum.total u z
  rcases hs_row_cases w e t with eq|ne
  · exact .inr (.inr (g.cancel uz pair.2.1 (am_rev eq)))
  obtain ⟨i,bp⟩ := g.reversible.toProbeSum.total b p
  obtain ⟨j,ep⟩ := g.reversible.toProbeSum.total e p
  have ie := defect_assoc w bp (an_swap w ep) (az_rotate w be ep up)
  have ik := g.cancel (an_swap w ie) (an_swap w ke) am_refl
  have po := hs_square_gap w zz uu up ((ag_rows w am_refl am_refl ik).mp bp) uz ne
  exact .inr (.inl (am_rev ((rc_add_zero w po).mp up)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBandGrid
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- A square of internal count labels. The complements u,v certify the
    two upper bounds without introducing subtraction on the carrier. -/
def BandCell (Q : X → X → Prop) (e o l r s u v : X) :=
  rc_count Q e o r ∧ rc_count Q e o s ∧ rc_count Q e o u ∧ rc_count Q e o v ∧
    IntrinsicSum Q r u l ∧ IntrinsicSum Q s v l


theorem band_cell_iff :
    (∃ u v, BandCell Q e o l r s u v) ↔
      rc_count Q e o r ∧ rc_count Q e o s ∧ Within Q e o r l ∧ Within Q e o s l := by
  constructor
  · rintro ⟨u,v,hr,hs,hu,hv,ru,sv⟩
    exact ⟨hr,hs,⟨u,hu,ru⟩,⟨v,hv,sv⟩⟩
  rintro ⟨hr,hs,⟨u,hu,ru⟩,⟨v,hv,sv⟩⟩
  exact ⟨u,v,hr,hs,hu,hv,ru,sv⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHZonalCoordinate
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a d q s t u x y : X} {sign : Bool}
variable {R : (X × X) → (X × X) → Prop}

/-- At the origin the numerator is one. Here s is the squared length,
    a is εs, d is 1+εs and t is η. Retain the non-null domain of the
    actual reading, including on the negative face outside the ball. -/
theorem zonal_coordinate (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x s) (sgn : hs_sign Q o sign s a) (base : IntrinsicSum Q e a d) :
    hs_read Q e o sign e x e o q t ↔
      ¬ SameRow Q d o ∧ IntrinsicSum Q q t e ∧ am_mul Q e o d t e ∧ am_mul Q e o d q a := by
  have diag : hs_pair Q e o sign e x e x d := (hs_affine w).mpr ⟨s,a,xx,sgn,base⟩
  have rd := hs_axis w diag
  have oo := (radial_origin w sign o).1
  obtain ⟨xo,ox⟩ := radial_origin w sign x
  constructor
  · intro read
    obtain ⟨nd,td,qt⟩ := read_products w diag oo xo ox (am_one_right w rd) am_one_left read
    have dt := am_reverse w td
    obtain ⟨b,dq,_⟩ := am_total w rd q
    have eb := ag_distrib w (an_swap w qt) dt dq (am_one_right w rd)
    exact ⟨nd,qt,dt,am_move w dq am_refl am_refl ((an_group w).cancel eb base am_refl)⟩
  rintro ⟨nd,qt,dt,_⟩
  exact ⟨d,e,e,e,d,e,diag,oo,xo,ox,am_one_right w rd,am_one_left,nd,
    (hs_div_exact w rd nd).mpr (am_reverse w dt),qt⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHZonalDensity
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {h : X}

/-- Cubing the reciprocal t of D gives the reciprocal of D³. -/
theorem zonal_cube_inverse (w : rw_marked Q e o f M D P)
    (dt : am_mul Q e o d t e) (dc : hs_cube Q e o d c) (tm : hs_cube Q e o t m) :
    am_mul Q e o c m e := by
  obtain ⟨r,cm,_⟩ := am_total w (cube_input w dc).2 m
  have er := hs_cube_product w dc tm dt cm
  exact am_move w cm am_refl am_refl (cube_same w er ⟨e,am_one_left,am_one_left⟩)


/-- On either radial face, the determinant of the actual metric is t³.
    A signed reading has already excluded the singular denominator. -/
theorem zonal_metric_iff (w : rw_marked Q e o f M D P)
    (read : hs_read Q e o sign e x e o q t) :
    PlaneDet Q e o f (ChartMetric Q e o sign x x) m ↔ hs_cube Q e o t m := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x x
  have td := radial_inverse w base read
  have dt := am_reverse w td
  obtain ⟨c,dc,_⟩ := denominator_cube w (ad_axis w dt)
  refine (metric_det w base dc).trans ⟨?_,zonal_cube_inverse w dt dc⟩
  intro cm
  obtain ⟨u,tu,_⟩ := denominator_cube w (ad_axis w td)
  have cu := zonal_cube_inverse w dt dc tu
  have nc := fun z => am_one_live w ((am_zero w cm).mpr (.inl z))
  obtain ⟨b,tt,tb⟩ := tu
  exact ⟨b,tt,am_move w tb am_refl am_refl ((am_cancel w nc cu cm).mpr am_refl)⟩


theorem zonal_response_iff (w : rw_marked Q e o f M D P)
    (read : hs_read Q e o sign e x e o q t) :
    PlaneDet Q e o f (FirstResponse Q e o sign x x) m ↔ hs_cube Q e o t m :=
  (response_det w).trans (zonal_metric_iff w read)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ThermalShell
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j m q r t u x y : X}

/-- The shell difference is characterized equally by the cubic diagonal
    and by the measured quadrance after multiplication by the determinant.
    No division by the radius occurs, so the origin is included. -/
theorem thermal_balance (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x r) (base : IntrinsicSum Q e r h)
    (hh : am_mul Q e o h h c) (hc : am_mul Q e o h c d)
    (hq : am_mul Q e o h q r) (dm : am_mul Q e o d m e) :
    ∃ j, am_mul Q e o c r j ∧ IntrinsicSum Q c j d ∧
      am_mul Q e o d q j ∧ am_mul Q e o m j q ∧
      ro_real_square Q e o j ∧ ro_less Q e o j d ∧
      (SameRow Q j o ↔ SameRow Q x o) ∧
      ∀ u, (IntrinsicSum Q c u d ↔ SameRow Q u j) ∧
        (am_mul Q e o m u q ↔ SameRow Q u j) := by
  have ph := ro_rise w (ro_diag w xx) (ro_unit w) (an_swap w base)
  have pc := ro_times w ph ph hh
  have pm := inverse_positive w (ro_times w ph pc hc) dm
  have rc := am_closed w hh (ad_axis w hh)
  obtain ⟨j,cr,_⟩ := am_total w rc r
  have ch := aq_comm w hc rc
  have cj := ag_distrib w base (am_one_right w rc) cr ch
  have dq := am_compose w ch hq cr
  obtain ⟨a,ma,_⟩ := am_total w (ad_axis w (am_reverse w dm)) j
  have mj := am_move w ma am_refl am_refl (am_rev
    (am_assoc w (am_reverse w dm) dq am_one_left ma))
  refine ⟨j,cr,cj,dq,mj,ro_product w pc.1 (ro_diag w xx) cr,⟨c,pc,an_swap w cj⟩,?_,?_⟩
  · exact (am_zero w cr).trans (Iff.trans
      ⟨fun z => z.resolve_left pc.2, Or.inr⟩ (ah_anisotropic w xx))
  intro u
  exact ⟨⟨fun cu => (an_group w).cancel cu cj am_refl,
            fun uj => (ag_rows w am_refl uj am_refl).mpr cj⟩,
         ⟨fun mu => (am_cancel w pm.2 mu mj).mpr am_refl,
            fun uj => am_move w mj am_refl (am_rev uj) am_refl⟩⟩


/-- Realize the compact quadrance as a squared radius on the open ball.
    The partner there has exactly the original diagonal, measured also
    by its forward determinant. No identification of point names is used. -/
theorem thermal_partner (w : rw_marked Q e o f M D P)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (sq : ro_real_square Q e o q) (pt : ro_positive Q e o t)
    (qt : IntrinsicSum Q q t e) (tm : hs_cube Q e o t m) (dm : am_mul Q e o d m e) :
    ∃ y, rball Q e o y ∧ ap_value Q e o y y q ∧ hs_pair Q e o false e y e y t ∧
      L y y d ∧ PlaneDet Q e o f (ChartMetric Q e o false y y) d := by
  obtain ⟨y,star,yy⟩ := sq
  have pair := norm_pair_axis w (p:=y) (n:=q) ⟨y,star,yy⟩
  have minus := (shell_equations (p:=e) w pair).2.mpr (an_swap w qt)
  have md := am_reverse w dm
  exact ⟨y,(hs_ball w minus).mpr pt,pair,minus,
    (l' _ _ _).mpr ((hs_partner w).mpr ⟨t,m,minus,tm,.inr md⟩),
    (metric_det w minus tm).mpr md⟩


/-- If x is the actual compact output at a, its squared norm r is
    at least one, with equality precisely on the origin row of a. -/
theorem thermal_output (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (aa : K a a x) (xx : ap_value Q e o x x r) :
    ∃ v, IntrinsicSum Q e v r ∧ ro_real_square Q e o v ∧
      (SameRow Q v o ↔ SameRow Q a o) := by
  obtain ⟨h,plus,hx⟩ := (hs_compact w).mp ((k' _ _ _).mp aa)
  obtain ⟨s,pair,_⟩ := ap_total w a a
  have es := (shell_equations (m:=o) w pair).1.mp plus
  have ph := compact_positive w plus
  have px := cube_positive w hx ph
  have one : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  obtain ⟨b,eb,nb,bz⟩ := cube_loss w (ro_unit w).1 ph one hx es (ro_diag w pair)
  obtain ⟨u,xu,_⟩ := am_total w (cube_input w hx).2 x
  have norm := norm_pair_axis w (p:=x) ⟨x,ro_self w px.1,xu⟩
  have xr := am_move w xu am_refl am_refl (ap_unique w norm xx)
  obtain ⟨v,ev,nv,vz⟩ := product_loss w (ro_unit w).1 px am_one_left xr eb eb nb nb (fun z => z)
  exact ⟨v,ev,nv,vz.trans (bz.trans (ah_anisotropic w pair))⟩


/-- The same excess over one controls q − t and J − h². Multiplying
    by any positive recovered scalar keeps the equality case. -/
theorem thermal_excess (w : rw_marked Q e o f M D P)
    (pb : ro_positive Q e o b) (br : am_mul Q e o b r j)
    (ev : IntrinsicSum Q e u r) (nv : ro_real_square Q e o u)
    (vz : SameRow Q u o ↔ SameRow Q a o) :
    (∃ i, IntrinsicSum Q b i j ∧ ro_real_square Q e o i) ∧
      (SameRow Q b j ↔ SameRow Q a o) := by
  obtain ⟨i,bi,_⟩ := am_total w (ad_axis w br) u
  have add := ag_distrib w ev (am_one_right w (ad_axis w br)) bi br
  refine ⟨⟨i,add,ro_product w pb.1 nv bi⟩,?_,?_⟩
  · intro eq
    have iz := (an_group w).cancel add
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).2 (am_rev eq)
    exact vz.mp (((am_zero w bi).mp iz).resolve_left pb.2)
  intro az
  exact (rc_add_zero w ((am_zero w bi).mpr (.inr (vz.mpr az)))).mp add

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRay
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Value of the two parity pairs after a scalar displacement.
    The four entries are unrestricted, including zero. -/
def RayValue (Q : X → X → Prop) (e o s a b c d z : X) : Prop :=
  ∃ t u v g h k, am_mul Q e o s s t ∧ am_mul Q e o t c u ∧ am_mul Q e o t d v ∧
    IntrinsicSum Q a u g ∧ IntrinsicSum Q b v h ∧ am_mul Q e o s h k ∧ IntrinsicSum Q g k z

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLinear
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The two parity sums give a single output row. -/
theorem particle_ray_same (w : rw_marked Q e o f M D₀ P)
    (left : RayValue Q e o s a b c d x) (right : RayValue Q e o s a b c d y) :
    SameRow Q x y := by
  obtain ⟨_,_,_,_,_,_,ss,tc,td,au,bv,sh,gk⟩ := left
  obtain ⟨_,_,_,_,_,_,ss',tc',td',au',bv',sh',gk'⟩ := right
  have eq := am_congr w ss ss' am_refl am_refl
  have eu := am_congr w tc tc' eq am_refl
  have ev := am_congr w td td' eq am_refl
  have eg := (an_group w).single ((ag_rows w am_refl eu am_refl).mp au) au'
  have eh := (an_group w).single ((ag_rows w am_refl ev am_refl).mp bv) bv'
  have ek := am_congr w sh sh' am_refl eh
  exact (an_group w).single ((ag_rows w eg ek am_refl).mp gk) gk'


/-- Adding two responses adds their coefficients in each slot. -/
theorem particle_ray_add (w : rw_marked Q e o f M D₀ P)
    (left : RayValue Q e o s a b c d x) (right : RayValue Q e o s A B C D y)
    (aa : IntrinsicSum Q a A i) (bb : IntrinsicSum Q b B j)
    (cc : IntrinsicSum Q c C l) (dd : IntrinsicSum Q d D p)
    (xy : IntrinsicSum Q x y z) : RayValue Q e o s i j l p z := by
  obtain ⟨t,u,v,g,h,k,ss,tc,td,au,bv,sh,gk⟩ := left
  obtain ⟨_,_,_,G,H,_,ss',tC,tD,AU,BV,sH,GK⟩ := right
  have eq := am_congr w ss' ss am_refl am_refl
  have rs := ad_axis w ss
  have rt := ad_axis w tc
  obtain ⟨_,tl,_⟩ := am_total w rt l
  obtain ⟨_,tp,_⟩ := am_total w rt p
  obtain ⟨_,gG⟩ := (an_group w).reversible.toProbeSum.total g G
  obtain ⟨h',hH⟩ := (an_group w).reversible.toProbeSum.total h H
  obtain ⟨_,sk,_⟩ := am_total w rs h'
  have uU := ag_distrib w cc tc (am_move w tC eq am_refl am_refl) tl
  have vV := ag_distrib w dd td (am_move w tD eq am_refl am_refl) tp
  exact ⟨t,_,_,_,_,_,ss,tl,tp,raq_medial w au AU aa uU gG,raq_medial w bv BV bb vV hH,
    sk,raq_medial w gk GK gG (ag_distrib w hH sh sH sk) xy⟩


/-- A common scalar on the output commutes with the input displacement. -/
theorem particle_ray_scale (w : rw_marked Q e o f M D₀ P)
    (read : RayValue Q e o s a b c d x)
    (la : am_mul Q e o l a A) (lb : am_mul Q e o l b B)
    (lc : am_mul Q e o l c C) (ld : am_mul Q e o l d D)
    (lx : am_mul Q e o l x y) : RayValue Q e o s A B C D y := by
  obtain ⟨t,u,v,g,h,k,ss,tc,td,au,bv,sh,gk⟩ := read
  have rl := ad_axis w lx
  obtain ⟨_,lu,_⟩ := am_total w rl u
  obtain ⟨_,lv,_⟩ := am_total w rl v
  obtain ⟨_,lg,_⟩ := am_total w rl g
  obtain ⟨_,lh,_⟩ := am_total w rl h
  obtain ⟨_,lk,_⟩ := am_total w rl k
  exact ⟨t,_,_,_,_,_,ss,raq_cross w lc tc lu,raq_cross w ld td lv,
    ag_distrib w au la lu lg,ag_distrib w bv lb lv lh,raq_cross w lh sh lk,ag_distrib w gk lg lk lx⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleExpand
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f b c d r s t u v x y z B C W Y : X}

/-- Group the square as (1 + u²) + 2u. Multiplication by 1 + u
    then puts 1 + 3u² and 3u + u³ in the two parity classes. -/
theorem particle_cube_parts (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (uu : am_mul Q e o u u Y) (uy : am_mul Q e o u Y W)
    (tu : am_mul Q e o t u B) (ty : am_mul Q e o t Y C)
    (eu : IntrinsicSum Q e u v) (cube : hs_cube Q e o v z) :
    ∃ g k, IntrinsicSum Q e C g ∧ IntrinsicSum Q B W k ∧ IntrinsicSum Q g k z := by
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  have ar := an_sum_axis w am_unit am_unit two
  have au := ad_axis w uu
  obtain ⟨A,vv,va⟩ := cube
  obtain ⟨D,ru,_⟩ := am_total w ar u
  obtain ⟨T,ry,_⟩ := am_total w ar Y
  obtain ⟨E,ey⟩ := add e Y
  obtain ⟨_,uv,_⟩ := am_total w au v
  have double := ad_right w law two am_one_left am_one_left ru
  have plus := ag_distrib w eu (am_one_right w au) uu uv
  have ed := raq_medial w eu (an_swap w plus) ey double
    (ad_right w law eu am_one_left uv vv)
  obtain ⟨F,ue,_⟩ := am_total w au E
  obtain ⟨_,ua,_⟩ := am_total w au A
  have uw := ag_distrib w ey (am_one_right w au) uy ue
  have ft := ag_distrib w ed ue (raq_cross w ru uu ry) ua
  obtain ⟨g,et⟩ := add E T
  obtain ⟨k,bw⟩ := add B W
  have ec := az_rotate w ey (ad_right w law (an_swap w three) am_one_left ry ty) et
  have df := az_rotate w (ad_right w law three ru am_one_left tu) uw bw
  exact ⟨g,k,ec,bw,raq_medial w ed (an_swap w ft) et df
    (ad_right w law eu am_one_left ua va)⟩


/-- At every scalar displacement s, the selected compact cubic
    evaluates the same four coefficients 1, 3x, 3x² and x³.
    The calculation needs no division by s or x. -/
theorem particle_expand (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (xx : am_mul Q e o x x y) (xy : am_mul Q e o x y d)
    (tx : am_mul Q e o t x b) (ty : am_mul Q e o t y c)
    (sx : am_mul Q e o s x u) (eu : IntrinsicSum Q e u v)
    (cube : hs_cube Q e o v z) : RayValue Q e o s e b c d z := by
  have rs := ad_axis w sx
  obtain ⟨S,ss,_⟩ := am_total w rs s
  have rS := am_closed w ss rs
  obtain ⟨Y,sy,_⟩ := am_total w rS y
  obtain ⟨C,sc,_⟩ := am_total w rS c
  obtain ⟨V,sd,_⟩ := am_total w rS d
  obtain ⟨B,sb,_⟩ := am_total w rs b
  obtain ⟨W,sv,_⟩ := am_total w rs V
  have uu := aq_quad w ss xx sx sx sy
  have uy := am_compose w sx (raq_cross w sy xy sd) sv
  obtain ⟨g,k,ec,bw,gk⟩ := particle_cube_parts w two three uu uy
    (raq_cross w sx tx sb) (raq_cross w sy ty sc) eu cube
  obtain ⟨h,bv⟩ := (an_group w).reversible.toProbeSum.total b V
  obtain ⟨_,sh,_⟩ := am_total w rs h
  have sk := am_move w sh am_refl am_refl ((an_group w).single (ag_distrib w bv sb sv sh) bw)
  exact ⟨S,C,V,g,h,k,ss,sc,sd,ec,bv,sk,gk⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSpan
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}

/-- Test proposed coefficients on every scalar displacement of x. -/
def RayLaw (Q : X → X → Prop) (e o : X) (F' : X → X → Prop) (x a b c d : X) : Prop :=
  ∀ s y z, am_mul Q e o s x y → F' y z → RayValue Q e o s a b c d z


/-- A column is a section on the whole recovered carrier. -/
theorem particle_column (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (y : X) :
    SectionSpan Q e o (fun _ => True) K (fun x z => K x y z) :=
  fun _ col _ _ eq => eq _ _ (col y True.intro)
    (fun _ _ => ⟨fun h => h.2,fun h => ⟨True.intro,h⟩⟩)


/-- Follow the actual pairing at one input through the compact
    cubic on the entire ray, including the origin and zero shifts. -/
theorem particle_column_law (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : ap_value Q e o x y a) (aa : am_mul Q e o a a h)
    (ah : am_mul Q e o a h d) (ta : am_mul Q e o t a b) (th : am_mul Q e o t h c) :
    RayLaw Q e o (fun u z => K u y z) x e b c d := by
  intro s u z sx hit
  obtain ⟨v,diag,cube⟩ := (hs_compact w).mp ((kc _ _ _).mp hit)
  obtain ⟨j,l,uy,jl,el⟩ := (hs_affine w).mp diag
  obtain ⟨_,sa,_⟩ := am_total w (ad_axis w sx) a
  have same := am_trans (ap_unique w (ap_linear w pair sx sa) uy) jl
  exact particle_expand w two three aa ah ta th (am_move w sa am_refl am_refl same) el cube


/-- Column formation, scalar action, addition and equivalent
    readings all preserve the full ray equation. -/
theorem particle_span (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F') (x : X) :
    (∃ z, F' x z) ∧ ∃ a b c d, RayLaw Q e o F' x a b c d := by
  have add := (an_group w).reversible.toProbeSum.total
  refine sec (fun H => (∃ z, H x z) ∧ ∃ a b c d, RayLaw Q e o H x a b c d) ?_ ?_ ?_ ?_
  · intro y _
    obtain ⟨_,hit,_⟩ := (ac_total w x y).1
    obtain ⟨a,pair,_⟩ := ap_total w x y
    obtain ⟨_,other,_⟩ := ap_total w y x
    have ra := am_star_axis w (aq_star w pair other)
    have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
    obtain ⟨h,aa,_⟩ := am_total w ra a
    obtain ⟨_,ah,_⟩ := am_total w ra h
    obtain ⟨_,ta,_⟩ := am_total w rt a
    obtain ⟨_,th,_⟩ := am_total w rt h
    exact ⟨⟨_,True.intro,(kc _ _ _).mpr hit⟩,e,_,_,_,
      fun s u z sx hz => particle_column_law w kc two three pair aa ah ta th s u z sx hz.2⟩
  · rintro l H rl ⟨⟨z,hz⟩,a,b,c,d,law⟩
    obtain ⟨_,lz,_⟩ := am_total w rl z
    obtain ⟨A,la,_⟩ := am_total w rl a
    obtain ⟨B,lb,_⟩ := am_total w rl b
    obtain ⟨C,lc,_⟩ := am_total w rl c
    obtain ⟨D,ld,_⟩ := am_total w rl d
    refine ⟨⟨_,z,hz,lz⟩,A,B,C,D,?_⟩
    rintro s y _ sx ⟨v,hv,lv⟩
    exact particle_ray_scale w (law s y v sx hv) la lb lc ld lv
  · rintro H J ⟨⟨z,hz⟩,a,b,c,d,law⟩ ⟨⟨v,jv⟩,A,B,C,D,law'⟩
    obtain ⟨_,zv⟩ := add z v
    obtain ⟨a₁,aa⟩ := add a A
    obtain ⟨b₁,bb⟩ := add b B
    obtain ⟨c₁,cc⟩ := add c C
    obtain ⟨d₁,dd⟩ := add d D
    refine ⟨⟨_,z,v,hz,jv,zv⟩,a₁,b₁,c₁,d₁,?_⟩
    rintro s y _ sx ⟨i,j,hi,jj,ij⟩
    exact particle_ray_add w (law _ _ _ sx hi) (law' _ _ _ sx jj) aa bb cc dd ij
  rintro H J ⟨⟨z,hz⟩,a,b,c,d,law⟩ eq
  exact ⟨⟨z,(eq x z).mp hz⟩,a,b,c,d,fun s y v sx jv => law s y v sx ((eq y v).mpr jv)⟩


theorem particle_section_single (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F') (fx : F' x y) (gx : F' x z) :
    SameRow Q y z := by
  obtain ⟨_,_,_,_,law⟩ := (particle_span w kc two three sec x).2
  exact particle_ray_same w (law e x y am_one_left fx) (law e x z am_one_left gx)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleDilation
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}

/-- Recover the outer multiplication in a two-step evaluation. -/
theorem particle_reassociate (w : rw_marked Q e o f M D₀ P)
    (ab : am_mul Q e o a b c) (bx : am_mul Q e o b x y) (cx : am_mul Q e o c x z) :
    am_mul Q e o a y z := by
  obtain ⟨_,ay,_⟩ := am_total w (ad_axis w ab) y
  exact am_move w ay am_refl am_refl (am_rev (am_assoc w ab bx cx ay))


/-- Apply a second displacement to the same input. Moving the
    first displacement through the two pairs gives its successive
    powers on the four coefficients. This includes a zero factor. -/
theorem particle_dilate (w : rw_marked Q e o f M D₀ P)
    (rr : am_mul Q e o r r u) (ru : am_mul Q e o r u v)
    (rb : am_mul Q e o r b B) (uc : am_mul Q e o u c C) (vd : am_mul Q e o v d D)
    (rs : Aligned Q e s) (sr : am_mul Q e o s r h)
    (read : RayValue Q e o h a b c d z) : RayValue Q e o s a B C D z := by
  obtain ⟨_,i,j,g,l,k,hh,ic,id',ai,bj,hl,gk⟩ := read
  obtain ⟨t,ss,_⟩ := am_total w rs s
  obtain ⟨_,tu,_⟩ := am_total w (am_closed w ss rs) u
  have eq := am_congr w hh (aq_quad w ss rr sr sr tu) am_refl am_refl
  have tC := particle_reassociate w tu uc (am_move w ic eq am_refl am_refl)
  obtain ⟨_,ud,_⟩ := am_total w (ad_axis w uc) d
  have td := particle_reassociate w tu ud (am_move w id' eq am_refl am_refl)
  have rd := particle_reassociate w ru ud vd
  obtain ⟨_,rj,_⟩ := am_total w (ad_axis w rr) j
  obtain ⟨_,rl,_⟩ := am_total w (ad_axis w rr) l
  exact ⟨t,i,_,g,_,k,ss,tC,raq_cross w rd td rj,ai,ag_distrib w bj rb rj rl,
    particle_reassociate w sr rl hl,gk⟩


theorem particle_dilate_law (w : rw_marked Q e o f M D₀ P) (law : RayLaw Q e o F' x a b c d)
    (rx : am_mul Q e o r x y)
    (rr : am_mul Q e o r r u) (ru : am_mul Q e o r u v)
    (rb : am_mul Q e o r b B) (uc : am_mul Q e o u c C) (vd : am_mul Q e o v d D) :
    RayLaw Q e o F' y a B C D := by
  intro s j z sy val
  have rs := ad_axis w sy
  obtain ⟨h,sr,_⟩ := am_total w rs r
  exact particle_dilate w rr ru rb uc vd rs sr (law h j z (am_compose w sr rx sy) val)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleInterpolate
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d i n p r s t y z A B C D : X}

/-- At opposite arguments the sum of the two readings doubles the
    constant term. Once it is recovered, a single cancellation recovers
    the linear term. Only the argument has to be a nonzero scalar. -/
theorem particle_opposites (w : rw_marked Q e o f M D₀ P)
    (st : IntrinsicSum Q s t o) (ns : ¬ SameRow Q s o)
    (first : ∃ z u v, am_mul Q e o s b u ∧ am_mul Q e o s B v ∧
      IntrinsicSum Q a u z ∧ IntrinsicSum Q A v z)
    (second : ∃ y x l, am_mul Q e o t b x ∧ am_mul Q e o t B l ∧
      IntrinsicSum Q a x y ∧ IntrinsicSum Q A l y) :
    SameRow Q a A ∧ SameRow Q b B := by
  obtain ⟨z,u,v,sb,sB,au,Av⟩ := first
  obtain ⟨y,x,l,tb,tB,ax,Al⟩ := second
  have g := an_group w
  have plus := g.reversible.toProbeSum.total
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨j,aa⟩ := plus a a
  obtain ⟨k,AA⟩ := plus A A
  have left := raq_medial w aa (ad_right w g st sb tb am_zero_left) au ax (zero j).2
  have right := raq_medial w AA (ad_right w g st sB tB am_zero_left) Av Al (zero k).2
  have aA := ri_half_unique w aa AA (g.single left right)
  exact ⟨aA,(am_cancel w ns sb sB).mpr
    (g.cancel ((ag_rows w aA am_refl am_refl).mp au) Av am_refl)⟩


/-- Opposite arguments have the same square. Both readings therefore
    use the same two parity sums, even if all their witnesses differ. -/
theorem particle_ray_factor (w : rw_marked Q e o f M D₀ P)
    (st : IntrinsicSum Q s t o) (ss : am_mul Q e o s s r)
    (first : RayValue Q e o s a b c d z) (second : RayValue Q e o t a b c d y) :
    ∃ u v g h k l, am_mul Q e o r c u ∧ am_mul Q e o r d v ∧
      IntrinsicSum Q a u g ∧ IntrinsicSum Q b v h ∧
      am_mul Q e o s h k ∧ am_mul Q e o t h l ∧
      IntrinsicSum Q g k z ∧ IntrinsicSum Q g l y := by
  obtain ⟨j,u,v,g,h,k,sj,jc,jd,au,bv,sh,gk⟩ := first
  obtain ⟨m,U,V,G,H,l,tm,mc,md,aU,bV,tH,Gl⟩ := second
  have group := an_group w
  have jr := am_congr w sj ss am_refl am_refl
  have rc := am_move w jc jr am_refl am_refl
  have rd := am_move w jd jr am_refl am_refl
  obtain ⟨x,sx,_⟩ := am_total w (ad_axis w ss) t
  have rx := ag_distrib w st ss sx (am_zero_right w (ad_axis w ss))
  have xm := ad_right w group st sx tm am_zero_left
  have mr := an_unique w xm (an_swap w rx)
  have Uu := am_congr w mc rc mr am_refl
  have Vv := am_congr w md rd mr am_refl
  have Gg := group.single ((ag_rows w am_refl Uu am_refl).mp aU) au
  have Hh := group.single ((ag_rows w am_refl Vv am_refl).mp bV) bv
  exact ⟨u,v,g,h,k,l,rc,rd,au,bv,sh,am_move w tH am_refl Hh am_refl,gk,
    (ag_rows w Gg am_refl am_refl).mp Gl⟩


/-- Agreement on an opposite pair gives separate agreement on the
    even and odd polynomials evaluated at the common square. -/
theorem particle_parity (w : rw_marked Q e o f M D₀ P)
    (st : IntrinsicSum Q s t o) (ns : ¬ SameRow Q s o) (ss : am_mul Q e o s s r)
    (first : ∃ z, RayValue Q e o s a b c d z ∧ RayValue Q e o s A B C D z)
    (second : ∃ z, RayValue Q e o t a b c d z ∧ RayValue Q e o t A B C D z) :
    (∃ g u U, am_mul Q e o r c u ∧ am_mul Q e o r C U ∧
      IntrinsicSum Q a u g ∧ IntrinsicSum Q A U g) ∧
    (∃ h v V, am_mul Q e o r d v ∧ am_mul Q e o r D V ∧
      IntrinsicSum Q b v h ∧ IntrinsicSum Q B V h) := by
  obtain ⟨z,sz,sZ⟩ := first
  obtain ⟨y,ty,tY⟩ := second
  obtain ⟨u,v,g,h,k,l,rc,rd,au,bv,sh,th,gk,gl⟩ := particle_ray_factor w st ss sz ty
  obtain ⟨U,V,G,H,K,L,rC,rD,AU,BV,sH,tH,GK,GL⟩ := particle_ray_factor w st ss sZ tY
  obtain ⟨gG,hH⟩ := particle_opposites (a:=g) (A:=G) (b:=h) (B:=H) w st ns
    ⟨z,k,K,sh,sH,gk,GK⟩ ⟨y,l,L,th,tH,gl,GL⟩
  exact ⟨⟨G,u,U,rc,rC,(ag_rows w am_refl am_refl gG).mp au,AU⟩,
    ⟨H,v,V,rd,rD,(ag_rows w am_refl am_refl hH).mp bv,BV⟩⟩


/-- The four readings at the unit, its opposite, a quarter turn and
    its opposite determine all four coefficient rows. -/
theorem particle_interpolate (w : rw_marked Q e o f M D₀ P)
    (hi : Turn Q e o i) (en : IntrinsicSum Q e n o) (ip : IntrinsicSum Q i p o)
    (one : ∃ z, RayValue Q e o e a b c d z ∧ RayValue Q e o e A B C D z)
    (minus : ∃ z, RayValue Q e o n a b c d z ∧ RayValue Q e o n A B C D z)
    (turn : ∃ z, RayValue Q e o i a b c d z ∧ RayValue Q e o i A B C D z)
    (back : ∃ z, RayValue Q e o p a b c d z ∧ RayValue Q e o p A B C D z) :
    SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D := by
  obtain ⟨m,em,im⟩ := hi
  have ii := am_move w im am_refl am_refl (an_unique w em en)
  have ni : ¬ SameRow Q i o := fun io =>
    am_one_live w ((am_zero w (an_square_inverse w en ii ip)).mpr (.inl io))
  obtain ⟨ac,bd⟩ := particle_parity w en (am_one_live w) am_one_left one minus
  obtain ⟨AC,BD⟩ := particle_parity w ip ni ii turn back
  obtain ⟨aA,cC⟩ := particle_opposites w en (am_one_live w) ac AC
  obtain ⟨bB,dD⟩ := particle_opposites w en (am_one_live w) bd BD
  exact ⟨aA,bB,cC,dD⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSample
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}

/-- A single displaced measurement agrees with a proposed reading. -/
def RaySample (Q : X → X → Prop) (e o : X) (F' : X → X → Prop) (x s a b c d : X) :=
  ∃ v z, am_mul Q e o s x v ∧ F' v z ∧ RayValue Q e o s a b c d z


theorem particle_sample (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F')
    (law : RayLaw Q e o F' x a b c d) (rs : Aligned Q e s) :
    RaySample Q e o F' x s a b c d := by
  obtain ⟨v,sx,_⟩ := am_total w rs x
  obtain ⟨z,fz⟩ := (particle_span w kc two three sec v).1
  exact ⟨v,z,sx,fz,law s v z sx fz⟩


theorem particle_sample_unique (w : rw_marked Q e o f M D₀ P) (hi : Turn Q e o i) (en : IntrinsicSum Q e n o) (ip : IntrinsicSum Q i p o)
    (law : RayLaw Q e o F' x a b c d)
    (read : RaySample Q e o F' x e A B C D ∧ RaySample Q e o F' x n A B C D ∧
      RaySample Q e o F' x i A B C D ∧ RaySample Q e o F' x p A B C D) :
    SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D := by
  have agree : ∀ {s}, RaySample Q e o F' x s A B C D →
      ∃ z, RayValue Q e o s a b c d z ∧ RayValue Q e o s A B C D z := by
    rintro s ⟨v,z,sx,fz,hit⟩
    exact ⟨z,law s v z sx fz,hit⟩
  exact particle_interpolate w hi en ip (agree read.1) (agree read.2.1)
    (agree read.2.2.1) (agree read.2.2.2)


/-- Agreement on the four samples is equivalent to agreement on
    every scalar. Membership in the original column span supplies
    the extension from these tests to the whole ray. -/
theorem particle_samples (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F')
    (hi : Turn Q e o i) (en : IntrinsicSum Q e n o) (ip : IntrinsicSum Q i p o) :
    RayLaw Q e o F' x a b c d ↔
      RaySample Q e o F' x e a b c d ∧ RaySample Q e o F' x n a b c d ∧
      RaySample Q e o F' x i a b c d ∧ RaySample Q e o F' x p a b c d := by
  have ri := turn_axis w hi
  constructor
  · intro law
    have sample := fun s => particle_sample (s:=s) w kc two three sec law
    exact ⟨sample e am_unit,sample n (az_diff_axis w am_unit (am_null w) en),
      sample i ri,sample p (az_diff_axis w ri (am_null w) ip)⟩
  intro hit s y z sx fy
  obtain ⟨_,_,_,_,law⟩ := (particle_span w kc two three sec x).2
  obtain ⟨aa,bb,cc,dd⟩ := particle_sample_unique w hi en ip law hit
  obtain ⟨_,_,_,_,_,_,ss,tc,td,au,bv,sh,gk⟩ := law s y z sx fy
  exact ⟨_,_,_,_,_,_,ss,am_move w tc am_refl cc am_refl,am_move w td am_refl dd am_refl,
    (ag_rows w aa am_refl am_refl).mp au,(ag_rows w bb am_refl am_refl).mp bv,sh,gk⟩


theorem particle_law_unique (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F')
    (law : RayLaw Q e o F' x a b c d) (other : RayLaw Q e o F' x A B C D) :
    SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D := by
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨p,ip,_⟩ := (an_group w).inverse i
  exact particle_sample_unique w hi en ip law ((particle_samples w kc two three sec hi en ip).mp other)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOrders
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d j l r t u v x y : X}

/-- Two scalar actions agreeing on the same nonzero component have
    the same multiplier. The component need not lie on the axis. -/
theorem particle_action_cancel (w : rw_marked Q e o f M D₀ P)
    (live : ¬ SameRow Q x o)
    (ax : am_mul Q e o a x y) (bx : am_mul Q e o b x y) : SameRow Q a b := by
  obtain ⟨k,ak⟩ := (an_group w).reversible.onto a b
  obtain ⟨z,kx,_⟩ := am_total w (az_diff_axis w (ad_axis w ax) (ad_axis w bx) ak) x
  have yz := ad_right w (an_group w) ak ax kx bx
  have zo := (an_group w).cancel yz ((an_group w).reversible.toProbeSum.zero (ra_origin w) y).2 am_refl
  exact (rc_add_zero w (((am_zero w kx).mp zo).resolve_right live)).mp ak


/-- A live value requires at least one live component, for every
    scalar displacement, even when contributions cancel in pairs. -/
theorem particle_ray_live (w : rw_marked Q e o f M D₀ P)
    (live : ¬ SameRow Q x o) (sum : RayValue Q e o r a b c d x) :
    ¬ SameRow Q a o ∨ ¬ SameRow Q b o ∨ ¬ SameRow Q c o ∨ ¬ SameRow Q d o := by
  rcases ro_cases w a with ao|na
  · rcases ro_cases w b with bo|nb
    · rcases ro_cases w c with co|nc
      · refine .inr (.inr (.inr ?_))
        intro dz
        obtain ⟨_,_,_,_,_,_,_,tc,td,au,bv,rh,gk⟩ := sum
        have uo := (am_zero w tc).mpr (.inr co)
        have vo := (am_zero w td).mpr (.inr dz)
        have go := am_trans (am_rev ((rc_add_zero w uo).mp au)) ao
        have ho := am_trans (am_rev ((rc_add_zero w vo).mp bv)) bo
        have ko := (am_zero w rh).mpr (.inr ho)
        exact live (am_trans (am_rev ((rc_add_zero w ko).mp gk)) go)
      exact .inr (.inr (.inl nc))
    exact .inr (.inl nb)
  exact .inl na


/-- Any nonzero component fixes the common doubling order.
    The four possible orders are rows of the recovered counts. -/
theorem particle_orders (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rr : am_mul Q e o r r u) (ru : am_mul Q e o r u v)
    (pow : rpow_at Q e o r j l) (live : ¬ SameRow Q x o)
    (sum : RayValue Q e o e a b c d x)
    (a0 : am_mul Q e o l a a)
    (a1 : ∃ y, am_mul Q e o l b y ∧ am_mul Q e o r b y)
    (a2 : ∃ y, am_mul Q e o l c y ∧ am_mul Q e o u c y)
    (a3 : ∃ y, am_mul Q e o l d y ∧ am_mul Q e o v d y) :
    SameRow Q j o ∨ SameRow Q j e ∨ SameRow Q j r ∨ SameRow Q j t := by
  have one := rpow_one w (ad_axis w rr)
  have square := rpow_succ one two rr
  rcases particle_ray_live w live sum with na|nb|nc|nd
  · exact .inl ((rpow_faithful w two pow (rpow_zero (ad_axis w rr))).mp
      (particle_action_cancel w na a0 am_one_left))
  · obtain ⟨_,lb,rb⟩ := a1
    exact .inr (.inl ((rpow_faithful w two pow one).mp (particle_action_cancel w nb lb rb)))
  · obtain ⟨_,lc,uc⟩ := a2
    exact .inr (.inr (.inl ((rpow_faithful w two pow square).mp
      (particle_action_cancel w nc lc uc))))
  obtain ⟨_,ld,vd⟩ := a3
  exact .inr (.inr (.inr ((rpow_faithful w two pow (rpow_succ square three ru)).mp
    (particle_action_cancel w nd ld vd))))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCutoff
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}

/-- A single count describes the response of the section to
    every scalar displacement. No candidate orders occur here. -/
def SectionPower (Q : X → X → Prop) (e o : X) (F' : X → X → Prop) (j : X) : Prop :=
  ∀ s x y z, am_mul Q e o s x y → F' x z →
    ∃ u v, rpow_at Q e o s j u ∧ am_mul Q e o u z v ∧ F' y v


/-- Test whether that response can be observed at a nonblank
    value in the span of the actual compact columns. -/
def SectionOrder (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (j : X) : Prop :=
  ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧
    (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧ SectionPower Q e o F' j


/-- A common response at one displacement only. No count,
    scaling exponent or iteration is part of this test. -/
def SectionGain (Q : X → X → Prop) (e o : X) (F' : X → X → Prop) (r l : X) : Prop :=
  ∀ x y z, am_mul Q e o r x y → F' x z → ∃ v, am_mul Q e o l z v ∧ F' y v


theorem particle_power_gain (w : rw_marked Q e o f M D₀ P)
    (power : SectionPower Q e o F' j) (pow : rpow_at Q e o r j l) :
    SectionGain Q e o F' r l := by
  intro x y z rx fx
  obtain ⟨_,v,other,mul,fy⟩ := power _ _ _ _ rx fx
  exact ⟨v,am_move w mul (rpow_congr w other pow am_refl am_refl) am_refl am_refl,fy⟩


/-- Transport the whole ray using the common power on its outputs. -/
theorem particle_output_law (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F')
    (law : RayLaw Q e o F' x a b c d) (gain : SectionGain Q e o F' r l)
    (rx : am_mul Q e o r x y)
    (la : am_mul Q e o l a A) (lb : am_mul Q e o l b B)
    (lc : am_mul Q e o l c C) (ld : am_mul Q e o l d D) :
    RayLaw Q e o F' y A B C D := by
  intro s u z sy fz
  obtain ⟨v,sx,_⟩ := am_total w (ad_axis w sy) x
  obtain ⟨p,fp⟩ := (particle_span w kc two three sec v).1
  obtain ⟨_,mul,hit⟩ := gain v u p (raq_cross w sx rx sy) fp
  have eq := particle_section_single w kc two three sec hit fz
  have lp := am_move w mul am_refl am_refl eq
  exact particle_ray_scale w (law s v p sx fp) la lb lc ld lp


/-- Compare the same response by acting on the input and the
    output. The four coefficient comparisons hold even at zero. -/
theorem particle_gain_terms (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F')
    (gain : SectionGain Q e o F' r l) (fx : F' x z) (law : RayLaw Q e o F' x a b c d)
    (rr : am_mul Q e o r r u) (ru : am_mul Q e o r u v) :
    am_mul Q e o l a a ∧
      (∃ y, am_mul Q e o l b y ∧ am_mul Q e o r b y) ∧
      (∃ y, am_mul Q e o l c y ∧ am_mul Q e o u c y) ∧
      ∃ y, am_mul Q e o l d y ∧ am_mul Q e o v d y := by
  have rr' := an_sum_axis w am_unit am_unit two
  obtain ⟨y,rx,_⟩ := am_total w rr' x
  have ru' := am_closed w rr rr'
  have rv' := am_closed w ru ru'
  obtain ⟨_,rb,_⟩ := am_total w rr' b
  obtain ⟨_,uc,_⟩ := am_total w ru' c
  obtain ⟨_,vd,_⟩ := am_total w rv' d
  have input := particle_dilate_law w law rx rr ru rb uc vd
  obtain ⟨_,mul,_⟩ := gain x y z rx fx
  have rl := ad_axis w mul
  obtain ⟨_,la,_⟩ := am_total w rl a
  obtain ⟨_,lb,_⟩ := am_total w rl b
  obtain ⟨_,lc,_⟩ := am_total w rl c
  obtain ⟨_,ld,_⟩ := am_total w rl d
  have output := particle_output_law w kc two three sec law gain rx la lb lc ld
  obtain ⟨aa,bb,cc,dd⟩ := particle_law_unique w kc two three sec output input
  exact ⟨am_move w la am_refl am_refl aa,⟨_,am_move w lb am_refl am_refl bb,rb⟩,
    ⟨_,am_move w lc am_refl am_refl cc,uc⟩,⟨_,am_move w ld am_refl am_refl dd,vd⟩⟩


/-- Doubling the argument and doubling before evaluation must
    give the same response on the entire ray. A nonblank component
    therefore fixes the order, even beyond the four probe arguments. -/
theorem particle_cutoff (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (mode : SectionOrder Q e o K j) :
    SameRow Q j o ∨ SameRow Q j e ∨ SameRow Q j r ∨ SameRow Q j t := by
  obtain ⟨F',sec,⟨x,z,fx,live⟩,power⟩ := mode
  obtain ⟨a,b,c,d,law⟩ := (particle_span w kc two three sec x).2
  have rr' := an_sum_axis w am_unit am_unit two
  obtain ⟨y,rx,_⟩ := am_total w rr' x
  obtain ⟨l,_,pow,_,_⟩ := power r x y z rx fx
  obtain ⟨u,rr,_⟩ := am_total w rr' r
  obtain ⟨v,ru,_⟩ := am_total w rr' u
  obtain ⟨a0,a1,a2,a3⟩ := particle_gain_terms w kc two three sec (particle_power_gain w power pow)
    fx law rr ru
  exact particle_orders w two three rr ru pow live (law e x z am_one_left fx) a0 a1 a2 a3

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePull
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P F G : X → X → Prop}
variable {K : X → X → X → Prop} {e o f s : X}

/-- Scalar displacement pulls a compact section back into the same span.
    The adjoint acts on the column label, so the construction also
    covers zero displacement and requires no inverse or choice of names. -/
theorem particle_pull (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (sec : SectionSpan Q e o (fun _ => True) K F) (rs : Aligned Q e s) :
    ∃ G, SectionSpan Q e o (fun _ => True) K G ∧
      ∀ x y z, am_mul Q e o s x y → (G x z ↔ F y z) := by
  have move : ∃ G, SectionSpan Q e o (fun _ => True) K G ∧ SectionMove (am_mul Q e o s) G F := by
    refine sec (fun H => ∃ G, SectionSpan Q e o (fun _ => True) K G ∧
      SectionMove (am_mul Q e o s) G H) ?_ ?_ ?_ ?_
    · intro t ok
      obtain ⟨_,rm,_,ms,_⟩ := am_star_total w rs
      obtain ⟨u,mt,_⟩ := am_total w rm t
      refine ⟨fun x z => True ∧ K x u z,fun _ col _ _ _ => col u ok,?_⟩
      intro x y sx z
      obtain ⟨a,xt,_⟩ := ap_total w x t
      obtain ⟨_,sa,_⟩ := am_total w rs a
      have xu := aq_second w xt ms mt sa
      have yt := ap_linear w xt sx sa
      constructor
      · rintro ⟨tx,hit⟩
        obtain ⟨j,p,shift⟩ := (kc x u z).mp hit
        exact ⟨tx,(kc y t z).mpr ⟨j,ap_compat w yt am_refl am_refl (ap_unique w xu p),shift⟩⟩
      rintro ⟨ty,hit⟩
      obtain ⟨j,p,shift⟩ := (kc y t z).mp hit
      exact ⟨ty,(kc x u z).mpr ⟨j,ap_compat w xu am_refl am_refl (ap_unique w yt p),shift⟩⟩
    · rintro a H ra ⟨G,g,m⟩
      exact ⟨SectionScale Q e o a G,fun _ col mul add eq =>
        mul a G ra (g _ col mul add eq),section_scale (R:=am_mul Q e o s) (F:=G) (G:=H) m⟩
    · rintro H J ⟨A,h,m⟩ ⟨C,j,n⟩
      exact ⟨SectionAdd Q A C,fun _ col mul add eq =>
        add A C (h _ col mul add eq) (j _ col mul add eq),
        section_add (R:=am_mul Q e o s) (F:=A) (G:=H) (H:=C) (J:=J) m n⟩
    rintro H J ⟨G,g,m⟩ same
    refine ⟨G,g,?_⟩
    intro x y sx z
    exact (m sx z).trans (same y z)
  obtain ⟨G,g,m⟩ := move
  exact ⟨G,g,fun _ _ z sx => m sx z⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleBisect
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P F G : X → X → Prop}
variable {K : X → X → X → Prop} {e o f s t : X}

/-- Two opposite readings recover two sections in the same span.
    The constructions are fixed for the whole domain. At each point
    the input readings themselves witness membership in the new graphs. -/
theorem particle_bisect (w : rw_marked Q e o f M D₀ P)
    (st : IntrinsicSum Q s t o) (rs : Aligned Q e s) (ns : ¬ SameRow Q s o)
    (left : SectionSpan Q e o (fun _ => True) K F)
    (right : SectionSpan Q e o (fun _ => True) K G) :
    ∃ U V, SectionSpan Q e o (fun _ => True) K U ∧
      SectionSpan Q e o (fun _ => True) K V ∧
      ∀ x a b k l y z, F x y → G x z → am_mul Q e o s b k → am_mul Q e o t b l →
        IntrinsicSum Q a k y → IntrinsicSum Q a l z → U x a ∧ V x b := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨d,ee⟩ := g.reversible.toProbeSum.total e e
  obtain ⟨h,rh,_,_,_,hd,_⟩ :=
    am_inverse w (an_sum_axis w am_unit am_unit ee) (ri_two_live w ee)
  obtain ⟨r,rr,_,_,_,rS,_⟩ := am_inverse w rs ns
  obtain ⟨n,en,_⟩ := g.inverse e
  have rn := am_star_axis w (an_self w en)
  let U := SectionScale Q e o h (SectionAdd Q F G)
  let V := SectionScale Q e o r (SectionAdd Q (SectionScale Q e o n U) F)
  have spanU : SectionSpan Q e o (fun _ => True) K U := by
    intro S col scale add eq
    exact scale h _ rh (add F G (left S col scale add eq) (right S col scale add eq))
  refine ⟨U,V,spanU,?_,?_⟩
  · intro S col scale add eq
    exact scale r _ rr (add _ F (scale n U rn (spanU S col scale add eq))
      (left S col scale add eq))
  have undo : ∀ {u v a b}, am_mul Q e o u v e → am_mul Q e o v a b →
      am_mul Q e o u b a := by
    intro u v a b uv va
    obtain ⟨c,ub,_⟩ := am_total w (ad_axis w uv) b
    exact am_move w ub am_refl am_refl (am_rev (am_assoc w uv va am_one_left ub))
  intro x a b k l y z fy gz sb tb ak al
  obtain ⟨m,aa⟩ := g.reversible.toProbeSum.total a a
  have kl := ad_right w g st sb tb am_zero_left
  have yz := raq_medial w aa kl ak al (zero m).2
  have ua : U x a := ⟨m,⟨y,z,fy,gz,yz⟩,undo hd ((ri_double w ee).mpr aa)⟩
  obtain ⟨p,na,_⟩ := am_total w rn a
  have ap := ad_right w g en am_one_left na am_zero_left
  have py := az_rotate w (an_swap w ap) ak (zero k).1
  exact ⟨ua,k,⟨p,y,⟨a,ua,na⟩,fy,py⟩,undo rS sb⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSplit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}

/-- A pair of opposite samples separates the even and odd responses
    at the square of the common scale. Both are actual sections. -/
theorem particle_split_pair (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F')
    (sp : IntrinsicSum Q s p o) (ns : ¬ SameRow Q s o) (ss : am_mul Q e o s s n) :
    ∃ G' H', SectionSpan Q e o (fun _ => True) K G' ∧ SectionSpan Q e o (fun _ => True) K H' ∧
      ∀ x a b c d, RayLaw Q e o F' x a b c d →
        ∃ g h k l, G' x g ∧ H' x h ∧ am_mul Q e o n c k ∧ am_mul Q e o n d l ∧
          IntrinsicSum Q a k g ∧ IntrinsicSum Q b l h := by
  have rs := ad_axis w ss
  have rp := az_diff_axis w rs (am_null w) sp
  obtain ⟨U',left,move⟩ := particle_pull w kc sec rs
  obtain ⟨V',right,back⟩ := particle_pull w kc sec rp
  obtain ⟨G',H',gg,hh,split⟩ := particle_bisect w sp rs ns left right
  refine ⟨G',H',gg,hh,?_⟩
  intro x a b c d law
  obtain ⟨u,sx,_⟩ := am_total w rs x
  obtain ⟨v,px,_⟩ := am_total w rp x
  obtain ⟨y,fy⟩ := (particle_span w kc two three sec u).1
  obtain ⟨z,fz⟩ := (particle_span w kc two three sec v).1
  obtain ⟨k,l,g,h,_,_,nc,nd,ak,bl,sh,ph,gy,gz⟩ :=
    particle_ray_factor w sp ss (law s u y sx fy) (law p v z px fz)
  obtain ⟨gx,hx⟩ := split x g h _ _ y z ((move x u y sx).mpr fy)
    ((back x v z px).mpr fz) sh ph gy gz
  exact ⟨g,h,k,l,gx,hx,nc,nd,ak,bl⟩


/-- Extract all four components within the span. The same four
    sections work at every input, including singular columns.
    Either scalar quarter turn may be used. -/
theorem particle_split (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F') (hi : Turn Q e o i) :
    ∃ A' B' C' D' : X → X → Prop,
      SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
      SectionSpan Q e o (fun _ => True) K C' ∧ SectionSpan Q e o (fun _ => True) K D' ∧
      ∀ x a b c d, RayLaw Q e o F' x a b c d → A' x a ∧ B' x b ∧ C' x c ∧ D' x d := by
  obtain ⟨n,en,ii⟩ := hi
  obtain ⟨p,ip,_⟩ := (an_group w).inverse i
  have ni : ¬ SameRow Q i o := fun io =>
    am_one_live w ((am_zero w (an_square_inverse w en ii ip)).mpr (.inl io))
  obtain ⟨G',H',gg,hh,plus⟩ :=
    particle_split_pair w kc two three sec en (am_one_live w) am_one_left
  obtain ⟨I',J',ii',jj,minus⟩ := particle_split_pair w kc two three sec ip ni ii
  obtain ⟨A',C',aa,cc,even⟩ := particle_bisect w en am_unit (am_one_live w) gg ii'
  obtain ⟨B',D',bb,dd,odd⟩ := particle_bisect w en am_unit (am_one_live w) hh jj
  refine ⟨A',B',C',D',aa,bb,cc,dd,?_⟩
  intro x a b c d law
  obtain ⟨g,h,_,_,gx,hx,ec,ed,ac,bd⟩ := plus _ _ _ _ _ law
  obtain ⟨u,v,_,_,ix,jx,nc,nd,ac',bd'⟩ := minus _ _ _ _ _ law
  obtain ⟨ax,cx⟩ := even x a c _ _ g u gx ix ec nc ac ac'
  obtain ⟨bx,dx⟩ := odd x b d _ _ h v hx jx ed nd bd bd'
  exact ⟨ax,bx,cx,dx⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleComponents
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}

/-- A fixed choice of four sections recovers the original
    section at every point. Each obeys its own scaling law for
    all displacements. A component may vanish identically. -/
theorem particle_components (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F') (hi : Turn Q e o i) :
    ∃ A' B' C' D' : X → X → Prop,
      SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
      SectionSpan Q e o (fun _ => True) K C' ∧ SectionSpan Q e o (fun _ => True) K D' ∧
      SectionPower Q e o A' o ∧ SectionPower Q e o B' e ∧
      SectionPower Q e o C' r ∧ SectionPower Q e o D' t ∧
      (∀ x a b c d, RayLaw Q e o F' x a b c d → A' x a ∧ B' x b ∧ C' x c ∧ D' x d) ∧
      ∀ x z, F' x z → ∃ a b c d g h, A' x a ∧ B' x b ∧ C' x c ∧ D' x d ∧
        IntrinsicSum Q a c g ∧ IntrinsicSum Q b d h ∧ IntrinsicSum Q g h z := by
  obtain ⟨A',B',C',D',aa,bb,cc,dd,take⟩ := particle_split w kc two three sec hi
  have scale : ∀ s x y, am_mul Q e o s x y →
      ∃ a b c d B C D u v, A' x a ∧ B' x b ∧ C' x c ∧ D' x d ∧
        A' y a ∧ B' y B ∧ C' y C ∧ D' y D ∧
        am_mul Q e o s s u ∧ am_mul Q e o s u v ∧
        am_mul Q e o s b B ∧ am_mul Q e o u c C ∧ am_mul Q e o v d D := by
    intro s x y sx
    obtain ⟨a,b,c,d,law⟩ := (particle_span w kc two three sec x).2
    obtain ⟨ax,bx,cx,dx⟩ := take x a b c d law
    have rs := ad_axis w sx
    obtain ⟨u,ss,_⟩ := am_total w rs s
    obtain ⟨v,su,_⟩ := am_total w rs u
    have ru := am_closed w ss rs
    obtain ⟨B,sb,_⟩ := am_total w rs b
    obtain ⟨C,uc,_⟩ := am_total w ru c
    obtain ⟨D,vd,_⟩ := am_total w (am_closed w su ru) d
    obtain ⟨ay,by',cy,dy⟩ := take _ _ _ _ _ (particle_dilate_law w law sx ss su sb uc vd)
    exact ⟨a,b,c,d,B,C,D,u,v,ax,bx,cx,dx,ay,by',cy,dy,ss,su,sb,uc,vd⟩
  refine ⟨A',B',C',D',aa,bb,cc,dd,?_,?_,?_,?_,take,?_⟩
  · intro s x y z sx zz
    obtain ⟨a,_,_,_,_,_,_,_,_,ax,_,_,_,ay,_⟩ := scale s x y sx
    have za := particle_section_single w kc two three aa zz ax
    exact ⟨e,a,rpow_zero (ad_axis w sx),am_move w am_one_left am_refl am_refl za,ay⟩
  · intro s x y z sx zz
    obtain ⟨_,_,_,_,B,_,_,_,_,_,bx,_,_,_,by',_,_,_,_,sb,_⟩ := scale s x y sx
    have bz := particle_section_single w kc two three bb bx zz
    exact ⟨s,B,rpow_one w (ad_axis w sx),am_move w sb am_refl bz am_refl,by'⟩
  · intro s x y z sx zz
    obtain ⟨_,_,_,_,_,C,_,u,_,_,_,cx,_,_,_,cy,_,ss,_,_,uc,_⟩ := scale s x y sx
    have cz := particle_section_single w kc two three cc cx zz
    exact ⟨u,C,rpow_succ (rpow_one w (ad_axis w sx)) two ss,am_move w uc am_refl cz am_refl,cy⟩
  · intro s x y z sx zz
    obtain ⟨_,_,_,_,_,_,D,_,v,_,_,_,dx,_,_,_,dy,ss,su,_,_,vd⟩ := scale s x y sx
    have dz := particle_section_single w kc two three dd dx zz
    have square := rpow_succ (rpow_one w (ad_axis w sx)) two ss
    exact ⟨v,D,rpow_succ square three su,am_move w vd am_refl dz am_refl,dy⟩
  intro x z fz
  obtain ⟨a,b,c,d,law⟩ := (particle_span w kc two three sec x).2
  obtain ⟨ax,bx,cx,dx⟩ := take x a b c d law
  obtain ⟨_,_,_,g,h,_,ee,ec,ed,au,bv,eh,gk⟩ := law e x z am_one_left fz
  have unit := am_congr w ee am_one_left am_refl am_refl
  have uc := am_congr w ec am_one_left unit am_refl
  have vd := am_congr w ed am_one_left unit am_refl
  have kh := am_congr w eh am_one_left am_refl am_refl
  exact ⟨a,b,c,d,g,h,ax,bx,cx,dx,(ag_rows w am_refl uc am_refl).mp au,
    (ag_rows w am_refl vd am_refl).mp bv,(ag_rows w am_refl kh am_refl).mp gk⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSpectrum
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}
variable {F' G' H' I' J' : X → X → Prop}

/-- No separately chosen columns are necessary to realize all
    four orders. At the unit input, the single column labelled
    by the unit has four nonblank components. -/
theorem particle_reference (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∃ A' B' C' D' : X → X → Prop,
      SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
      SectionSpan Q e o (fun _ => True) K C' ∧ SectionSpan Q e o (fun _ => True) K D' ∧
      SectionPower Q e o A' o ∧ SectionPower Q e o B' e ∧
      SectionPower Q e o C' r ∧ SectionPower Q e o D' t ∧
      A' e e ∧ B' e t ∧ C' e t ∧ D' e e ∧
      ∀ x a b c d, RayLaw Q e o (fun u z => K u e z) x a b c d →
        A' x a ∧ B' x b ∧ C' x c ∧ D' x d := by
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,take,_⟩ :=
    particle_components w kc two three (particle_column Q e o K e) hi
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  have law := particle_column_law w kc two three (ap_scalar w am_unit)
    am_one_left am_one_left (am_one_right w rt) (am_one_right w rt)
  obtain ⟨ax,bx,cx,dx⟩ := take e e t t e law
  exact ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,ax,bx,cx,dx,take⟩


theorem particle_order_at (w : rw_marked Q e o f M D₀ P) (sec : SectionSpan Q e o (fun _ => True) K F')
    (power : SectionPower Q e o F' j) (hit : F' e z) (nz : ¬ SameRow Q z o)
    (mj : SameRow Q m j) :
    SectionOrder Q e o K m := by
  refine ⟨F',sec,⟨e,z,hit,nz⟩,?_⟩
  intro s x y b sx fb
  obtain ⟨u,v,pow,ub,fv⟩ := power s x y b sx fb
  exact ⟨u,v,rpow_move w pow am_refl (am_rev mj) am_refl,ub,fv⟩


/-- Necessity and sufficiency for an arbitrary proposed count,
    expressed as row agreement with the recovered orders. -/
theorem particle_spectrum (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    SectionOrder Q e o K j ↔ SameRow Q j o ∨ SameRow Q j e ∨ SameRow Q j r ∨ SameRow Q j t := by
  refine ⟨particle_cutoff w kc two three,?_⟩
  obtain ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,ax,bx,cx,dx,_⟩ :=
    particle_reference w kc two three
  have nt := roc_live w (rc_succ (count_one w) two) three
  rintro (j0|j1|j2|j3)
  · exact particle_order_at w aa pa ax (am_one_live w) j0
  · exact particle_order_at w bb pb bx nt j1
  · exact particle_order_at w cc pc cx nt j2
  exact particle_order_at w dd pd dx (am_one_live w) j3

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleNormalize
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f x y d t b c h s q m : X}

/-- The spread s and quadrance q satisfy sx = q. Multiplying the
    four coefficients by the same determinant m = s³ therefore gives
    s³, tqs², tsq² and q³, including at zero quadrance. -/
theorem particle_normalize (w : rw_marked Q e o f M D₀ P)
    (xx : am_mul Q e o x x y) (xy : am_mul Q e o x y d)
    (tx : am_mul Q e o t x b) (ty : am_mul Q e o t y c)
    (hs : am_mul Q e o h s e) (hq : am_mul Q e o h q x)
    (sm : hs_cube Q e o s m) :
    ∃ u v B C D, am_mul Q e o s s u ∧ am_mul Q e o q q v ∧
      am_mul Q e o m b B ∧ am_mul Q e o m c C ∧ am_mul Q e o m d D ∧
      hs_cube Q e o q D ∧ (∃ i, am_mul Q e o q u i ∧ am_mul Q e o t i B) ∧
      (∃ i, am_mul Q e o s v i ∧ am_mul Q e o t i C) := by
  obtain ⟨u,ss,su⟩ := sm
  have rs := ad_axis w ss
  have ru := am_closed w ss rs
  have rm := am_closed w su ru
  obtain ⟨_,sx,_⟩ := am_total w rs x
  have sq := am_move w sx am_refl am_refl
    (am_rev (am_assoc w (am_reverse w hs) hq am_one_left sx))
  obtain ⟨v,uy,_⟩ := am_total w ru y
  obtain ⟨B,mb,_⟩ := am_total w rm b
  obtain ⟨C,mc,_⟩ := am_total w rm c
  obtain ⟨D,md,_⟩ := am_total w rm d
  obtain ⟨i,mx,_⟩ := am_total w rm x
  obtain ⟨j,my,_⟩ := am_total w rm y
  have qq := aq_quad w ss xx sq sq uy
  have qv := aq_quad w su xy sq uy md
  have qu := aq_quad w su (am_one_right w (ad_axis w xx)) sq (am_one_right w ru) mx
  have sv := aq_quad w su am_one_left (am_one_right w rs) uy my
  exact ⟨u,v,B,C,D,ss,qq,mb,mc,md,⟨v,qq,qv⟩,
    ⟨i,qu,raq_cross w mx tx mb⟩,⟨j,sv,raq_cross w my ty mc⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHResponseLinear
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

theorem blend_unique (w : rw_marked Q e o f M D P)
    (p : FrameSum Q e o x y a b u) (q : FrameSum Q e o x y c d v)
    (ac : SameRow Q a c) (bd : SameRow Q b d) : SameRow Q u v := by
  obtain ⟨_,_,ax,by',sum⟩ := p
  obtain ⟨_,_,cx,dy,other⟩ := q
  exact (an_group w).single ((ag_rows w (am_congr w ax cx ac am_refl)
    (am_congr w by' dy bd am_refl) am_refl).mp sum) other


theorem blend_move (w : rw_marked Q e o f M D P)
    (p : FrameSum Q e o x y a b u) (xz : SameRow Q x z)
    (yt : SameRow Q y t) (uv : SameRow Q u v) : FrameSum Q e o z t a b v := by
  obtain ⟨_,_,ax,by',sum⟩ := p
  exact ⟨_,_,am_move w ax am_refl xz am_refl,am_move w by' am_refl yt am_refl,
    (ag_rows w am_refl am_refl uv).mp sum⟩


theorem blend_scale (w : rw_marked Q e o f M D P)
    (p : FrameSum Q e o x y a b u) (ta : am_mul Q e o t a i) (tb : am_mul Q e o t b j)
    (tu : am_mul Q e o t u v) : FrameSum Q e o x y i j v := by
  obtain ⟨l,m,ax,by',sum⟩ := p
  obtain ⟨_,tl,_⟩ := am_total w (ad_axis w tu) l
  obtain ⟨_,tm,_⟩ := am_total w (ad_axis w tu) m
  exact ⟨_,_,am_compose w ta ax tl,am_compose w tb by' tm,ag_distrib w sum tl tm tu⟩


theorem blend_sum (w : rw_marked Q e o f M D P)
    (p : FrameSum Q e o x y a b u) (q : FrameSum Q e o x y c d v)
    (ac : IntrinsicSum Q a c i) (bd : IntrinsicSum Q b d j)
    (uv : IntrinsicSum Q u v z) : FrameSum Q e o x y i j z := by
  obtain ⟨_,_,ax,by',sum⟩ := p
  obtain ⟨_,_,cx,dy,other⟩ := q
  obtain ⟨_,ix,_⟩ := am_total w (an_sum_axis w (ad_axis w ax) (ad_axis w cx) ac) x
  obtain ⟨_,jy,_⟩ := am_total w (an_sum_axis w (ad_axis w by') (ad_axis w dy) bd) y
  exact ⟨_,_,ix,jy,raq_medial w sum other (ad_right w (an_group w) ac ax cx ix)
    (ad_right w (an_group w) bd by' dy jy) uv⟩


theorem scalar_swap (w : rw_marked Q e o f M D P)
    (ax : am_mul Q e o a x i) (bx : am_mul Q e o b x j) (bi : am_mul Q e o b i t) :
    am_mul Q e o a j t := by
  obtain ⟨_,ab,_⟩ := am_total w (ad_axis w ax) b
  exact az_exchange w (aq_comm w ab (ad_axis w bx)) ab ax bx bi


theorem back_scale_vector (w : rw_marked Q e o f M D P)
    (p : ChartBack Q e o sign x y u v) (au : am_mul Q e o a u i)
    (av : am_mul Q e o a v j) : ChartBack Q e o sign x y i j := by
  obtain ⟨_,t,base,h,dt⟩ := p
  obtain ⟨_,at',_⟩ := am_total w (ad_axis w au) t
  exact ⟨_,_,base,tilt_scale w h au at',scalar_swap w dt at' av⟩


theorem back_sum_vector (w : rw_marked Q e o f M D P)
    (p : ChartBack Q e o sign x y u v) (q : ChartBack Q e o sign x y i j)
    (ui : IntrinsicSum Q u i a) (vj : IntrinsicSum Q v j b) :
    ChartBack Q e o sign x y a b := by
  obtain ⟨d,t,base,h,dt⟩ := p
  obtain ⟨_,s,other,g,ls⟩ := q
  obtain ⟨k,ts⟩ := (an_group w).reversible.toProbeSum.total t s
  obtain ⟨_,dk,_⟩ := am_total w (hs_axis w base) k
  have eq := (an_group w).single
    (ag_distrib w ts dt (am_move w ls (hs_unique w other base) am_refl am_refl) dk) vj
  exact ⟨d,k,base,tilt_sum w h g ui ts,am_move w dk am_refl am_refl eq⟩


theorem response_linear (w : rw_marked Q e o f M D P)
    (p : FirstResponse Q e o sign x y u i) (q : FirstResponse Q e o sign x y v j)
    (r : FrameSum Q e o u v a b t) (s : FrameSum Q e o i j a b z) :
    FirstResponse Q e o sign x y t z := by
  obtain ⟨live,h⟩ := (response_iff w).mp p
  obtain ⟨_,g⟩ := (response_iff w).mp q
  obtain ⟨_,_,au,bv,uv⟩ := r
  obtain ⟨_,_,ai,bj,ij⟩ := s
  exact (response_iff w).mpr ⟨live,back_sum_vector w
    (back_scale_vector w h ai au) (back_scale_vector w g bj bv) ij uv⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBackVariation
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- First coefficient of B(x + t u,y) applied to a fixed vector v.
    Differentiate the outside scalar and the tilted column separately. -/
def BackVariation (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v c : X) :=
  ∃ d p a b k, hs_pair Q e o sign e x e y d ∧ Tilt Q e o sign x y v p ∧
    SignedProbe Q e o sign y u a ∧ SignedProbe Q e o sign y v b ∧
    am_mul Q e o d b k ∧ FrameSum Q e o p u a k c


theorem variation_total (w : rw_marked Q e o f M D P) (sign : Bool) (x y u v : X) :
    ∃ c, BackVariation Q e o sign x y u v c := by
  obtain ⟨d,h⟩ := hs_total w sign am_unit am_unit x y
  obtain ⟨p,g⟩ := tilt_total w sign x y v
  obtain ⟨a,ua⟩ := signed_total w sign y u
  obtain ⟨b,vb⟩ := signed_total w sign y v
  obtain ⟨k,db,_⟩ := am_total w (hs_axis w h) b
  obtain ⟨c,t⟩ := frame_sum_total w (signed_axis w ua) (am_closed w db (signed_axis w vb)) p u
  exact ⟨c,d,p,a,b,k,h,g,ua,vb,db,t⟩


/-- C is the negative of the connection matrix in the convention
    G = B⁻¹, so C(u)v = (∂ᵤB)(Gv). -/
def ConnectionRead (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v c : X) :=
  ∃ p, FirstResponse Q e o sign x y v p ∧ BackVariation Q e o sign x y u p c


theorem connection_total (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o) (u v : X) :
    ∃ c, ConnectionRead Q e o sign x y u v c := by
  obtain ⟨p,g⟩ := metric_solve w base nd v
  obtain ⟨c,k⟩ := variation_total w sign x y u p
  exact ⟨c,p,(response_iff w).mpr g,k⟩


theorem connection_cleared (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (h : ConnectionRead Q e o sign x y u v c)
    (pu : SignedProbe Q e o sign y u a) (pv : SignedProbe Q e o sign y v b)
    (dc : am_mul Q e o d c t) : FrameSum Q e o v u a b t := by
  obtain ⟨g,hg,_,p,_,_,k,other,hp,ua,gb,dk,_,l,ap,ku,sum⟩ := h
  obtain ⟨_,_,_,prior,pg,prod⟩ := (response_iff w).mp hg
  have dp := am_move w prod (hs_unique w prior base) (tilt_unique w pg hp) am_refl
  have dk' := am_move w dk (hs_unique w other base) am_refl am_refl
  obtain ⟨_,db,_⟩ := am_total w (hs_axis w base) k
  have kb := signed_unique w (signed_scale w (tilt_read w base hp gb dk') dp db) pv
  obtain ⟨_,av,_⟩ := am_total w (signed_axis w pu) v
  obtain ⟨_,lu,_⟩ := am_total w (hs_axis w base) l
  exact ⟨_,_,av,am_move w (am_compose w db ku lu) kb am_refl am_refl,
    ag_distrib w sum (scalar_swap w dp (am_move w ap (signed_unique w ua pu) am_refl am_refl) av) lu dc⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHConnectionChange
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

theorem connection_divide (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o)
    (h : ConnectionRead Q e o sign x y u v c) (pu : SignedProbe Q e o sign y u a)
    (pv : SignedProbe Q e o sign y v b) (id' : am_mul Q e o i d a)
    (kd : am_mul Q e o k d b) : FrameSum Q e o v u i k c := by
  obtain ⟨z,sum⟩ := frame_sum_total w (ad_axis w id') (ad_axis w kd) v u
  have rd := hs_axis w base
  obtain ⟨_,dz,_⟩ := am_total w rd z
  obtain ⟨_,dc,_⟩ := am_total w rd c
  have scaled := blend_scale w sum (aq_comm w id' rd) (aq_comm w kd rd) dz
  have eq := blend_unique w scaled (connection_cleared w base h pu pv dc) am_refl am_refl
  exact blend_move w sum am_refl am_refl ((am_cancel w nd dz dc).mpr eq)


theorem connection_unique (w : rw_marked Q e o f M D P)
    (h : ConnectionRead Q e o sign x y u v c) (g : ConnectionRead Q e o sign x y u v t) :
    SameRow Q c t := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
  have live : ¬ SameRow Q d o := by
    obtain ⟨_,resp,_⟩ := g
    exact fun z => ((response_iff w).mp resp).1 ((hs_zero w base).mp z)
  obtain ⟨_,a⟩ := signed_total w sign y u
  obtain ⟨_,b⟩ := signed_total w sign y v
  obtain ⟨_,dc,_⟩ := am_total w (hs_axis w base) c
  obtain ⟨_,dt,_⟩ := am_total w (hs_axis w base) t
  exact (am_cancel w live dc dt).mpr (blend_unique w
    (connection_cleared w base h a b dc) (connection_cleared w base g a b dt) am_refl am_refl)


/-- Change the second point by j in D C = φ(u)v + φ(v)u.
    The coefficient rule is D r + ψ(x) C = ψ(u)v + ψ(v)u.
    Neither the tensor formula nor any metric contraction is an input. -/
def CurvatureStep (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u j v r : X) :=
  ∃ d c a p q t, hs_pair Q e o sign e x e y d ∧ ConnectionRead Q e o sign x y u v c ∧
    SignedProbe Q e o sign j x a ∧ am_mul Q e o d r p ∧ am_mul Q e o a c q ∧
    RankShift Q e o sign j u v t ∧ IntrinsicSum Q p q t


theorem curvature_total (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o) (u j v : X) :
    ∃ r, CurvatureStep Q e o sign x y u j v r := by
  obtain ⟨c,h⟩ := connection_total w base nd u v
  obtain ⟨a,g⟩ := signed_total w sign j x
  obtain ⟨q,ac,_⟩ := am_total w (signed_axis w g) c
  obtain ⟨t,m⟩ := trace_rank_total w sign j u v
  obtain ⟨p,qp⟩ := (an_group w).reversible.onto q t
  obtain ⟨r,dr⟩ := divide_vector w (hs_axis w base) nd p
  exact ⟨r,d,c,a,p,q,t,base,h,g,dr,ac,m,an_swap w qp⟩


theorem curvature_unique (w : rw_marked Q e o f M D P)
    (h : CurvatureStep Q e o sign x y u j v r) (g : CurvatureStep Q e o sign x y u j v s) :
    SameRow Q r s := by
  obtain ⟨d,_,_,_,_,_,base,first,pa,dr,ac,⟨_,_,pu,pv,t⟩,sum⟩ := h
  obtain ⟨_,_,_,_,_,_,other,second,pb,ks,bc,⟨_,_,gu,gv,l⟩,pair⟩ := g
  have qs := am_congr w ac bc (signed_unique w pa pb) (connection_unique w first second)
  have tl := blend_unique w t l (signed_unique w pu gu) (signed_unique w pv gv)
  have rs := (an_group w).cancel ((ag_rows w qs am_refl am_refl).mp (an_swap w sum))
    (an_swap w pair) tl
  obtain ⟨_,resp,_⟩ := first
  have live := fun z => ((response_iff w).mp resp).1 ((hs_zero w base).mp z)
  exact (am_cancel w live dr (am_move w ks (hs_unique w other base) am_refl am_refl)).mpr rs

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCurvatureOperator
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- Evaluate D G u + (φ(u)/D) x = u against the new direction. -/
theorem response_probed (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o)
    (h : FirstResponse Q e o sign x y u p) (pu : SignedProbe Q e o sign y u a)
    (id' : am_mul Q e o i d a)
    (jp : SignedProbe Q e o sign j p b) (jx : SignedProbe Q e o sign j x c)
    (ju : SignedProbe Q e o sign j u t)
    (db : am_mul Q e o d b k) (ci : am_mul Q e o c i l) : IntrinsicSum Q k l t := by
  have rd := hs_axis w base
  obtain ⟨z,dz⟩ := divide_vector w rd nd x
  obtain ⟨_,dp,_⟩ := am_total w rd p
  obtain ⟨_,ix,_⟩ := am_total w (ad_axis w id') x
  have sum := metric_chart w base dz ((response_iff w).mp h) pu dp (am_compose w id' dz ix)
  obtain ⟨_,kl⟩ := (an_group w).reversible.toProbeSum.total k l
  have val := signed_sum w (signed_scale w jp dp db)
    (signed_scale w jx ix (aq_comm w ci (ad_axis w ix))) sum kl
  exact (ag_rows w am_refl am_refl (signed_unique w val ju)).mp kl


/-- The combination uses signed probes of the two independent responses.
    Substitution in the defining coefficient equation proves it is the change. -/
theorem curvature_build (w : rw_marked Q e o f M D P)
    (gu : FirstResponse Q e o sign x y u p) (gv : FirstResponse Q e o sign x y v q)
    (jp : SignedProbe Q e o sign j p a) (jq : SignedProbe Q e o sign j q b)
    (r' : FrameSum Q e o v u a b r) : CurvatureStep Q e o sign x y u j v r := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
  have rd := hs_axis w base
  have nd := fun z => ((response_iff w).mp gu).1 ((hs_zero w base).mp z)
  obtain ⟨c,h⟩ := connection_total w base nd u v
  obtain ⟨m,pu⟩ := signed_total w sign y u
  obtain ⟨n,pv⟩ := signed_total w sign y v
  obtain ⟨i,id'⟩ := ap_divide w rd (signed_axis w pu) nd
  obtain ⟨k,kd⟩ := ap_divide w rd (signed_axis w pv) nd
  obtain ⟨z,jx⟩ := signed_total w sign j x
  obtain ⟨_,ju⟩ := signed_total w sign j u
  obtain ⟨_,jv⟩ := signed_total w sign j v
  have rz := signed_axis w jx
  obtain ⟨_,da,_⟩ := am_total w rd a
  obtain ⟨_,db,_⟩ := am_total w rd b
  obtain ⟨_,zi,_⟩ := am_total w rz i
  obtain ⟨_,zk,_⟩ := am_total w rz k
  obtain ⟨A,dr,_⟩ := am_total w rd r
  obtain ⟨B,zc,_⟩ := am_total w rz c
  obtain ⟨_,ab⟩ := (an_group w).reversible.toProbeSum.total A B
  exact ⟨d,c,z,A,B,_,base,h,jx,dr,zc,⟨_,_,ju,jv,blend_sum w
    (blend_scale w r' da db dr)
    (blend_scale w (connection_divide w base nd h pu pv id' kd) zi zk zc)
    (response_probed w base nd gu pu id' jp jx ju da zi)
    (response_probed w base nd gv pv kd jq jx jv db zk) ab⟩,ab⟩


theorem curvature_operator (w : rw_marked Q e o f M D P)
    (gu : FirstResponse Q e o sign x y u p) (gv : FirstResponse Q e o sign x y v q)
    (jp : SignedProbe Q e o sign j p a) (jq : SignedProbe Q e o sign j q b) :
    CurvatureStep Q e o sign x y u j v r ↔ FrameSum Q e o v u a b r := by
  refine ⟨?_,curvature_build w gu gv jp jq⟩
  intro h
  obtain ⟨_,g⟩ := frame_sum_total w (signed_axis w jp) (signed_axis w jq) v u
  exact blend_move w g am_refl am_refl (curvature_unique w (curvature_build w gu gv jp jq g) h)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHTangentForm
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- Pair the chart response to a displacement with a second direction.
    The two chart points may differ. -/
def TangentPair (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v a : X) :=
  ∃ p, FirstResponse Q e o sign x y u p ∧ ap_value Q e o p v a


theorem tangent_axis (_w : rw_marked Q e o f M D P)
    (h : TangentPair Q e o sign x y u v a) : Aligned Q e a := by
  obtain ⟨_,_,r⟩ := h
  exact r.1


theorem tangent_unique (w : rw_marked Q e o f M D P)
    (h : TangentPair Q e o sign x y u v a) (g : TangentPair Q e o sign x y u v b) :
    SameRow Q a b := by
  obtain ⟨_,s,r⟩ := h
  obtain ⟨_,t,z⟩ := g
  have same := metric_unique w ((response_iff w).mp s) ((response_iff w).mp t)
  exact ap_unique w (ap_compat w r same am_refl am_refl) z


theorem tangent_total (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o) (u v : X) :
    ∃ a, TangentPair Q e o sign x y u v a := by
  obtain ⟨p,up⟩ := metric_solve w base nd u
  obtain ⟨a,pv,_⟩ := ap_total w p v
  exact ⟨a,p,(response_iff w).mpr up,pv⟩


/-- Clearing the two denominators leaves one signed product. -/
theorem tangent_formula (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (h : TangentPair Q e o sign x y u v a)
    (uv : ap_value Q e o u v b) (uy : ap_value Q e o u y l) (xv : ap_value Q e o x v r)
    (lr : am_mul Q e o l r t) (tm : hs_sign Q o sign t m)
    (dd : am_mul Q e o d d i) (ia : am_mul Q e o i a j) (db : am_mul Q e o d b n) :
    IntrinsicSum Q j m n := by
  obtain ⟨_,first,pv⟩ := h
  obtain ⟨s,ls⟩ := hs_sign_total w sign l
  have rs := hs_sign_axis w uy.1 ls
  obtain ⟨k,sk,_⟩ := am_total w rs r
  have km := hs_sign_unique w (hs_sign_scale w ls (aq_comm w lr xv.1)
    (aq_comm w sk xv.1)) tm am_refl
  exact metric_tensor w base ((response_iff w).mp first) ⟨l,uy,ls⟩ uv xv pv
    dd ia (am_move w sk am_refl am_refl km) db


/-- Swapping both the chart points and directions gives the adjoint.
    This includes Hermitian symmetry on each regular diagonal. -/
theorem tangent_adjoint (w : rw_marked Q e o f M D P)
    (h : TangentPair Q e o sign x y u v a) (g : TangentPair Q e o sign y x v u b) :
    am_star Q e o a b := by
  obtain ⟨d,xy⟩ := hs_total w sign am_unit am_unit x y
  obtain ⟨c,yx⟩ := hs_total w sign am_unit am_unit y x
  have dc := hs_adjoint w xy yx
  have rd := hs_axis w xy
  have rc := hs_axis w yx
  obtain ⟨i,dd,_⟩ := am_total w rd d
  obtain ⟨k,cc,_⟩ := am_total w rc c
  have ik := ac_star_product w dc dc dd cc
  have rk := am_closed w cc rc
  obtain ⟨p,uv,_⟩ := ap_total w u v
  obtain ⟨q,vu,_⟩ := ap_total w v u
  obtain ⟨l,uy,_⟩ := ap_total w u y
  obtain ⟨r,xv,_⟩ := ap_total w x v
  obtain ⟨L,yu,_⟩ := ap_total w y u
  obtain ⟨R,vx,_⟩ := ap_total w v x
  obtain ⟨t,lr,_⟩ := am_total w uy.1 r
  obtain ⟨T,RL,_⟩ := am_total w vx.1 L
  obtain ⟨m,tm⟩ := hs_sign_total w sign t
  obtain ⟨M',TM⟩ := hs_sign_total w sign T
  have mM := hs_sign_star w (am_anti w (ah_symmetric w uy yu)
    (ah_symmetric w xv vx) lr RL) tm TM
  obtain ⟨j,ia,_⟩ := am_total w (am_closed w dd rd) a
  obtain ⟨J,kb,_⟩ := am_total w rk b
  obtain ⟨n,dp,_⟩ := am_total w rd p
  obtain ⟨N',cq,_⟩ := am_total w rc q
  have nN := ac_star_product w dc (ah_symmetric w uv vu) dp cq
  have left := tangent_formula w xy h uv uy xv lr tm dd ia dp
  have right := tangent_formula w yx g vu vx yu RL TM cc kb cq
  obtain ⟨z,_,az,_⟩ := am_star_total w (tangent_axis w h)
  obtain ⟨s,kz,_⟩ := am_total w rk z
  obtain ⟨U,sM⟩ := (an_group w).reversible.toProbeSum.total s M'
  have uN := am_star_congr w (ap_star_add w (ac_star_product w ik az ia kz) mM left sM) nN am_refl
  have sJ := (an_group w).cancel (an_swap w sM) (an_swap w right) uN
  obtain ⟨_,first,_⟩ := g
  have nc := fun zero => ((response_iff w).mp first).1 ((hs_zero w yx).mp zero)
  have nk := fun zero => ((am_zero w cc).mp zero).elim nc nc
  exact am_star_move w az am_refl ((am_cancel w nk kz kb).mpr sJ)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHScalarTrace
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

theorem trace_sign_sum (w : rw_marked Q e o f M D P)
    (ai : hs_sign Q o sign a i) (bj : hs_sign Q o sign b j) (ab : IntrinsicSum Q a b c) :
    IntrinsicSum Q i j s ↔ hs_sign Q o sign c s := by
  obtain ⟨k,ij,kc⟩ := hp_sign_sum w ai bj ab
  have ck := hs_reverse_sign w kc
  constructor
  · intro h
    have ks := (an_group w).single ij h
    exact hs_sign_scale w ck am_one_left (am_move w am_one_left am_refl am_refl ks)
  intro cs
  exact (ag_rows w am_refl am_refl (hs_sign_unique w ck cs am_refl)).mp ij

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSectionals
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- The signed sum of the two products of metric readings. -/
def SpaceValue (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u j v l s : X) :=
  ∃ a b c d i k t, TangentPair Q e o sign x y u j a ∧ TangentPair Q e o sign x y v l b ∧
    TangentPair Q e o sign x y v j c ∧ TangentPair Q e o sign x y u l d ∧
    am_mul Q e o a b i ∧ am_mul Q e o c d k ∧ IntrinsicSum Q i k t ∧ hs_sign Q o sign t s


/-- The crossed term is the scalar norm of the mixed reading.
    A regular chart follows from the supplied first response. -/
theorem space_bisection (w : rw_marked Q e o f M D P)
    (hu : TangentPair Q e o sign x x u u a) (hv : TangentPair Q e o sign x x v v b)
    (hvU : TangentPair Q e o sign x x v u c) :
    SpaceValue Q e o sign x x u u v v s ↔ ∃ i k t, am_mul Q e o a b i ∧
      NormAt Q e o c k ∧ IntrinsicSum Q i k t ∧ hs_sign Q o sign t s := by
  constructor
  · rintro ⟨_,_,_,d,i,k,t,uu,vv,vu,uv,ab,cd,ik,ts⟩
    exact ⟨i,k,t,am_move w ab (tangent_unique w uu hu) (tangent_unique w vv hv) am_refl,
      ⟨d,tangent_adjoint w hvU uv,am_move w cd (tangent_unique w vu hvU) am_refl am_refl⟩,
      ik,ts⟩
  rintro ⟨i,k,t,ab,⟨d,star,cd⟩,ik,ts⟩
  have regular := hu
  obtain ⟨_,⟨_,_,_,_,_,base,nd,_⟩,_⟩ := regular
  obtain ⟨z,uv⟩ := tangent_total w base nd u v
  have dz := am_star_congr w star (tangent_adjoint w hvU uv) am_refl
  exact ⟨a,b,c,z,i,k,t,hu,hv,hvU,uv,ab,am_move w cd am_refl dz am_refl,ik,ts⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCurvatureTensor
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- Lower the last index of the mixed coefficient of the connection. -/
def CurvatureTensor (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u j v l s : X) :=
  ∃ r, CurvatureStep Q e o sign x y u j v r ∧ TangentPair Q e o sign x y r l s


theorem tangent_read (w : rw_marked Q e o f M D P)
    (h : TangentPair Q e o sign x y u j a) (gu : FirstResponse Q e o sign x y u p) :
    ap_value Q e o p j a := by
  obtain ⟨_,g,r⟩ := h
  exact ap_compat w r (metric_unique w ((response_iff w).mp g) ((response_iff w).mp gu))
    am_refl am_refl


theorem signed_term (w : rw_marked Q e o f M D P) (h : hs_sign Q o sign a c)
    (ab : am_mul Q e o a b i) (cb : am_mul Q e o c b k) (rb : Aligned Q e b) :
    hs_sign Q o sign i k := hs_sign_scale w h (aq_comm w ab rb) (aq_comm w cb rb)


/-- Evaluate a given change against l, without choosing a preferred
    representative for any of the four metric readings. -/
theorem curvature_evaluate (w : rw_marked Q e o f M D P)
    (h : CurvatureStep Q e o sign x y u j v r)
    (uj : TangentPair Q e o sign x y u j a) (vl : TangentPair Q e o sign x y v l b)
    (vj : TangentPair Q e o sign x y v j c) (ul : TangentPair Q e o sign x y u l d)
    (ab : am_mul Q e o a b i) (cd : am_mul Q e o c d k) (ik : IntrinsicSum Q i k t) :
    TangentPair Q e o sign x y r l s ↔ hs_sign Q o sign t s := by
  obtain ⟨p,gu,pj⟩ := uj
  obtain ⟨q,gv,qj⟩ := vj
  obtain ⟨A,sa⟩ := hs_sign_total w sign a
  obtain ⟨C,sc⟩ := hs_sign_total w sign c
  have jp : SignedProbe Q e o sign j p A := ⟨a,pj,sa⟩
  have jq : SignedProbe Q e o sign j q C := ⟨c,qj,sc⟩
  have ra := signed_axis w jp
  have rc := signed_axis w jq
  obtain ⟨z,sum⟩ := frame_sum_total w ra rc q p
  have gz := response_linear w gv gu ((curvature_operator w gu gv jp jq).mp h) sum
  obtain ⟨_,_,aq,cp,zsum⟩ := sum
  obtain ⟨B,Ab,_⟩ := am_total w ra b
  obtain ⟨E,Cd,_⟩ := am_total w rc d
  have iff' := trace_sign_sum (s:=s) w (signed_term w sa ab Ab (tangent_axis w vl))
    (signed_term w sc cd Cd (tangent_axis w ul)) ik
  have pair {m : X} (add : IntrinsicSum Q B E m) : ap_value Q e o z l m :=
    ap_add w (ap_linear w (tangent_read w vl gv) aq Ab)
      (ap_linear w (tangent_read w ul gu) cp Cd) zsum add
  constructor
  · intro sl
    obtain ⟨_,add⟩ := (an_group w).reversible.toProbeSum.total B E
    exact iff'.mp ((ag_rows w am_refl am_refl
      (ap_unique w (pair add) (tangent_read w sl gz))).mp add)
  exact fun ts => ⟨z,gz,pair (iff'.mpr ts)⟩


/-- The full four-direction formula. Regularity is recovered from
    either side of the equivalence. -/
theorem curvature_tensor (w : rw_marked Q e o f M D P) :
    CurvatureTensor Q e o sign x y u j v l s ↔ SpaceValue Q e o sign x y u j v l s := by
  constructor
  · rintro ⟨r,h,sl⟩
    have regular := sl
    obtain ⟨_,⟨_,_,_,_,_,base,nd,_⟩,_⟩ := regular
    obtain ⟨a,uj⟩ := tangent_total w base nd u j
    obtain ⟨b,vl⟩ := tangent_total w base nd v l
    obtain ⟨c,vj⟩ := tangent_total w base nd v j
    obtain ⟨d,ul⟩ := tangent_total w base nd u l
    obtain ⟨i,ab,_⟩ := am_total w (tangent_axis w uj) b
    obtain ⟨k,cd,_⟩ := am_total w (tangent_axis w vj) d
    obtain ⟨t,ik⟩ := (an_group w).reversible.toProbeSum.total i k
    exact ⟨a,b,c,d,i,k,t,uj,vl,vj,ul,ab,cd,ik,(curvature_evaluate w h uj vl vj ul ab cd ik).mp sl⟩
  rintro ⟨_,_,_,_,_,_,_,uj,vl,vj,ul,ab,cd,ik,ts⟩
  have regular := uj
  obtain ⟨_,⟨_,_,_,_,_,base,nd,_⟩,_⟩ := regular
  obtain ⟨r,h⟩ := curvature_total w base nd u j v
  exact ⟨r,h,(curvature_evaluate w h uj vl vj ul ab cd ik).mpr ts⟩


theorem tensor_bisection (w : rw_marked Q e o f M D P)
    (hu : TangentPair Q e o sign x x u u a) (hv : TangentPair Q e o sign x x v v b)
    (vu : TangentPair Q e o sign x x v u c) :
    CurvatureTensor Q e o sign x x u u v v s ↔ ∃ i k t, am_mul Q e o a b i ∧
      NormAt Q e o c k ∧ IntrinsicSum Q i k t ∧ hs_sign Q o sign t s :=
  (curvature_tensor w).trans (space_bisection w hu hv vu)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHMetricDomain
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

theorem normal_direction (w : rw_marked Q e o f M D P) (x : X) :
    ∃ v a, ap_value Q e o v x o ∧ ap_value Q e o v v a ∧ ¬ SameRow Q a o := by
  rcases ro_cases w x with z|live
  · exact ⟨e,e,ap_compat w (ap_null w (ra_origin w) e) am_refl (am_rev z) am_refl,
      ap_scalar w am_unit,am_one_live w⟩
  obtain ⟨n,xx,_⟩ := ap_total w x x
  obtain ⟨v,⟨nz,_,vv,xv⟩,_⟩ := frame_complete w xx (fun h => live ((ah_anisotropic w xx).mp h))
  exact ⟨v,n,ap_swap w xv am_star_zero,vv,nz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ThermalCurvature
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

/-- The negative curvature component in the radial vector and a
    perpendicular unit, on the ball face. -/
def ResponseShell (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop) (d j : X) : Prop :=
  ∃ y u s, rball Q e o y ∧ L y y d ∧ ap_value Q e o u u e ∧ ap_value Q e o u y o ∧
    CurvatureTensor Q e o false y y y y u u s ∧ IntrinsicSum Q j s o


/-- Normalize a nonzero perpendicular vector at an arbitrary point. -/
theorem thermal_normal (w : rw_marked Q e o f M D P) (y : X) :
    ∃ u, ap_value Q e o u u e ∧ ap_value Q e o u y o := by
  obtain ⟨v,a,vy,vv,na⟩ := normal_direction w y
  obtain ⟨p,star,pp⟩ := ro_diag w vv
  have rp := ad_axis w pp
  have np := fun z => na ((am_zero w pp).mpr (.inl z))
  obtain ⟨u,pu⟩ := divide_vector w rp np v
  obtain ⟨r,uy,_⟩ := ap_total w u y
  obtain ⟨_,pr,_⟩ := am_total w rp r
  have rz := ((am_zero w pr).mp (ap_unique w (ap_linear w uy pu pr) vy)).resolve_left np
  obtain ⟨q,uu,_⟩ := ap_total w u u
  obtain ⟨k,pq,_⟩ := am_total w rp q
  obtain ⟨_,pk,_⟩ := am_total w rp k
  have eq := ap_unique w (aq_second w (ap_linear w uu pu pq) star pu pk) vv
  have qe := (am_cancel w np pq (am_one_right w rp)).mpr ((am_cancel w np pk pp).mpr eq)
  exact ⟨u,ap_compat w uu am_refl am_refl qe,ap_compat w uy am_refl am_refl rz⟩


/-- Every perpendicular unit has the same tangent reading. Its mixed
    reading with the radial vector vanishes before taking curvature. -/
theorem thermal_transverse (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o false e y e y t) (th : am_mul Q e o t h e)
    (uu : ap_value Q e o u u e) (uy : ap_value Q e o u y o) :
    TangentPair Q e o false y y u u h ∧ TangentPair Q e o false y y u y o := by
  have nt := fun z => am_one_live w ((am_zero w th).mpr (.inl z))
  have rh := ad_axis w (am_reverse w th)
  obtain ⟨p,hu,_⟩ := am_total w rh u
  obtain ⟨_,tp,_⟩ := am_total w (ad_axis w th) p
  have tu := am_move w tp am_refl am_refl (am_rev (am_assoc w th hu am_one_left tp))
  have py := ap_linear w uy hu (am_zero_right w rh)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have tilt : Tilt Q e o false y y p p :=
    ⟨o,o,⟨o,py,(zero o).2⟩,am_zero_left,(zero p).2⟩
  have first : FirstResponse Q e o false y y u p :=
    (response_iff w).mpr ⟨fun hit => nt (hs_unique w base hit),t,p,base,tilt,tu⟩
  exact ⟨⟨p,first,ap_linear w uu hu (am_one_right w rh)⟩,p,first,py⟩


/-- The radial vector itself, without a unit rescaling, reads h² q. -/
theorem thermal_radial (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o false e y e y t) (th : am_mul Q e o t h e)
    (yy : ap_value Q e o y y q) (qt : IntrinsicSum Q q t e)
    (hh : am_mul Q e o h h c) (cq : am_mul Q e o c q r) :
    TangentPair Q e o false y y y y r := by
  have nt := fun z => am_one_live w ((am_zero w th).mpr (.inl z))
  obtain ⟨a,read⟩ := tangent_total w base nt y y
  obtain ⟨b,qq,_⟩ := am_total w yy.1 q
  obtain ⟨n,neg⟩ := hs_sign_total w false b
  have rt := ad_axis w th
  obtain ⟨k,tt,_⟩ := am_total w rt t
  obtain ⟨i,ka,_⟩ := am_total w (am_closed w tt rt) a
  obtain ⟨p,tq,_⟩ := am_total w rt q
  have left := tangent_formula w base read yy yy yy qq neg tt ka tq
  have right := ad_right w (an_group w) (an_swap w qt) tq qq am_one_left
  have iq := (an_group w).cancel (an_swap w left) (an_swap w (ro_back w right neg)) am_refl
  have kc := aq_quad w th th tt hh am_one_left
  have ar := am_assoc w (am_reverse w kc) (am_move w ka am_refl am_refl iq) am_one_left cq
  obtain ⟨v,first,vy⟩ := read
  exact ⟨v,first,ap_compat w vy am_refl am_refl ar⟩


/-- The connection variation determines the negative product of the two
    readings, in every transverse unit direction. -/
theorem thermal_section (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o false e y e y t) (th : am_mul Q e o t h e)
    (yy : ap_value Q e o y y q) (qt : IntrinsicSum Q q t e)
    (hh : am_mul Q e o h h c) (cq : am_mul Q e o c q r) (hr : am_mul Q e o h r j)
    (uu : ap_value Q e o u u e) (uy : ap_value Q e o u y o) :
    CurvatureTensor Q e o false y y y y u u s ↔ IntrinsicSum Q j s o := by
  have radial := thermal_radial w base th yy qt hh cq
  obtain ⟨transverse,mixed⟩ := thermal_transverse w base th uu uy
  have rh := aq_comm w hr (tangent_axis w radial)
  refine (tensor_bisection w radial transverse mixed).trans ⟨?_,?_⟩
  · rintro ⟨i,k,z,prod,norm,add,neg⟩
    have kz := (norm_zero w norm).mpr am_refl
    have zj := am_trans (am_rev ((rc_add_zero w kz).mp add))
      (am_congr w prod rh am_refl am_refl)
    exact (ag_rows w zj am_refl am_refl).mp neg
  intro neg
  exact ⟨j,o,j,rh,⟨o,am_star_zero,am_zero_left⟩,
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) j).2,neg⟩


/-- On matching diagonals the curvature test and the shell difference
    pick out one row. The partner point and the transverse unit may vary. -/
theorem thermal_curvature (w : rw_marked Q e o f M D P)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ht : am_mul Q e o h t e) (qt : IntrinsicSum Q q t e)
    (yy : ap_value Q e o y y q) (ly : L y y d) (ball : rball Q e o y)
    (er : IntrinsicSum Q e r h) (hq : am_mul Q e o h q r)
    (hh : am_mul Q e o h h c) (cr : am_mul Q e o c r j) :
    ∃ p, IntrinsicSum Q h p c ∧ am_mul Q e o h p j ∧
      (∀ z u, L z z d → ap_value Q e o u u e → ap_value Q e o u z o →
        TangentPair Q e o false z z z z p ∧ TangentPair Q e o false z z u u h ∧
        ∀ s, CurvatureTensor Q e o false z z z z u u s ↔ IntrinsicSum Q j s o) ∧
      ∀ b, ResponseShell Q e o L d b ↔ SameRow Q b j := by
  have rh := ad_axis w ht
  obtain ⟨p,hr,_⟩ := am_total w rh r
  obtain ⟨_,hp,_⟩ := am_total w rh p
  have hj := am_move w hp am_refl am_refl (am_rev (am_assoc w hh hr cr hp))
  have cq := am_compose w hh hq hr
  have th := am_reverse w ht
  have law : ∀ z u, L z z d → ap_value Q e o u u e → ap_value Q e o u z o →
      TangentPair Q e o false z z z z p ∧ TangentPair Q e o false z z u u h ∧
      ∀ s, CurvatureTensor Q e o false z z z z u u s ↔ IntrinsicSum Q j s o := by
    intro z u lz uu uz
    have zz := hs_single_diagonal w (.inr l') ⟨d,ly,lz⟩ yy
    have base := (shell_equations (p:=e) w zz).2.mpr (an_swap w qt)
    exact ⟨thermal_radial w base th zz qt hh cq,(thermal_transverse w base th uu uz).1,
      fun _ => thermal_section w base th zz qt hh cq hj uu uz⟩
  refine ⟨p,ag_distrib w er (am_one_right w rh) hr hh,hj,law,?_⟩
  intro b
  constructor
  · rintro ⟨z,u,s,_,lz,uu,uz,curve,bs⟩
    have js := ((law z u lz uu uz).2.2 s).mp curve
    exact (an_group w).cancel (an_swap w bs) (an_swap w js) am_refl
  intro bj
  obtain ⟨u,uu,uy⟩ := thermal_normal w y
  obtain ⟨s,js⟩ := (an_group w).reversible.onto j o
  have curve := ((law y u ly uu uy).2.2 s).mpr js
  exact ⟨y,u,s,ball,ly,uu,uy,curve,(ag_rows w (am_rev bj) am_refl am_refl).mp js⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ThermalGrowth
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j m q r t u x y : X}

/-- Read the output d as a point of the same relation. Its squared
    norm exceeds the input squared norm by at least one unit.
    Equality in that bound occurs exactly at the origin. -/
theorem thermal_radius_step (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x r) (er : IntrinsicSum Q e r h)
    (hh : am_mul Q e o h h c) (hc : am_mul Q e o h c d) :
    ∃ s g, ap_value Q e o d d s ∧ ro_less Q e o r s ∧
      IntrinsicSum Q h g s ∧ ro_real_square Q e o g ∧
      (SameRow Q g o ↔ SameRow Q x o) := by
  have nr := ro_diag w xx
  have ph := ro_rise w nr (ro_unit w) (an_swap w er)
  have pd := ro_times w ph (ro_times w ph ph hh) hc
  have one : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  obtain ⟨a,ea,na,az⟩ := product_loss w (ro_unit w).1 ph am_one_left hh er er nr nr (fun z => z)
  obtain ⟨b,eb,nb,bz⟩ := cube_loss w (ro_unit w).1 ph one ⟨c,hh,hc⟩ er nr
  have rh := ad_axis w hh
  obtain ⟨p,ha,_⟩ := am_total w rh a
  have hp := ag_distrib w ea (am_one_right w rh) ha hc
  have np := ro_product w ph.1 na ha
  have pz : SameRow Q p o ↔ SameRow Q r o :=
    ⟨fun z => az.mp (((am_zero w ha).mp z).resolve_left ph.2),
     fun z => (am_zero w ha).mpr (.inr (az.mpr z))⟩
  obtain ⟨s,dd,_⟩ := am_total w (am_star_axis w (ro_self w pd.1)) d
  have pair := norm_pair_axis w (p:=d) ⟨d,ro_self w pd.1,dd⟩
  obtain ⟨g,hg,ng,gz⟩ := product_loss w ph.1 pd (am_one_right w rh) dd hp eb np nb
    (fun z => bz.mpr (pz.mp z))
  obtain ⟨v,eg⟩ := (an_group w).reversible.toProbeSum.total e g
  have pv := ro_rise w ng (ro_unit w) (an_swap w eg)
  exact ⟨s,g,pair,⟨v,pv,az_rotate w (an_swap w er) eg hg⟩,
    hg,ng,gz.trans (pz.trans (ah_anisotropic w xx))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ThermalReading
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

/-- Start at any actual compact entry. The matched response of the
    other face determines the same shell, including the case J=0. -/
theorem thermal_reading (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (compact : K x x d) :
    ∃ r h c q t m j y,
      ap_value Q e o x x r ∧ IntrinsicSum Q e r h ∧
      am_mul Q e o h h c ∧ am_mul Q e o h c d ∧ K x x d ∧
      hs_read Q e o true e x e o q t ∧ IntrinsicSum Q q t e ∧
      am_mul Q e o h t e ∧ hs_cube Q e o t m ∧
      PlaneDet Q e o f (ChartMetric Q e o true x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o true x x) m ∧
      ro_positive Q e o m ∧ am_mul Q e o d m e ∧
      rball Q e o y ∧ ap_value Q e o y y q ∧ hs_pair Q e o false e y e y t ∧
      L y y d ∧ PlaneDet Q e o f (ChartMetric Q e o false y y) d ∧
      am_mul Q e o c r j ∧ IntrinsicSum Q c j d ∧
      am_mul Q e o d q j ∧ am_mul Q e o m j q ∧
      ro_real_square Q e o j ∧ ro_less Q e o j d ∧
      (SameRow Q j o ↔ SameRow Q x o) ∧
      (∀ u, (IntrinsicSum Q c u d ↔ SameRow Q u j) ∧
        (am_mul Q e o m u q ↔ SameRow Q u j)) ∧
      (∃ s g, ap_value Q e o d d s ∧ ro_less Q e o r s ∧
        IntrinsicSum Q h g s ∧ ro_real_square Q e o g ∧
        (SameRow Q g o ↔ SameRow Q x o)) ∧
      (∃ p, IntrinsicSum Q h p c ∧ am_mul Q e o h p j ∧
        (∀ z u, L z z d → ap_value Q e o u u e → ap_value Q e o u z o →
          TangentPair Q e o false z z z z p ∧ TangentPair Q e o false z z u u h ∧
          ∀ s, CurvatureTensor Q e o false z z z z u u s ↔ IntrinsicSum Q j s o) ∧
        ∀ b, ResponseShell Q e o L d b ↔ SameRow Q b j) ∧
      ∀ a, K a a x →
        ((∃ i, IntrinsicSum Q t i q ∧ ro_real_square Q e o i) ∧
          (SameRow Q t q ↔ SameRow Q a o)) ∧
        ((∃ i, IntrinsicSum Q c i j ∧ ro_real_square Q e o i) ∧
          (SameRow Q c j ↔ SameRow Q a o)) := by
  obtain ⟨q,t,read⟩ := radial_exists (x:=x) (sign:=true) w
    (fun hit => (compact_positive w hit).2 am_refl)
  obtain ⟨h,plus,hd⟩ := (hs_compact w).mp ((k' _ _ _).mp compact)
  obtain ⟨r,xx,_⟩ := ap_total w x x
  have base := (shell_equations (m:=o) w xx).1.mp plus
  have ph := compact_positive w plus
  obtain ⟨_,qt,ht,hq⟩ := (zonal_coordinate (sign:=true) w xx am_refl base).mp read
  have rq := az_diff_axis w (ad_axis w (am_reverse w ht)) am_unit (an_swap w qt)
  have sq := ro_quot w ph.1 (ro_diag w xx) ph.2 (aq_comm w hq rq)
  obtain ⟨m,tm,_⟩ := denominator_cube w (ad_axis w (am_reverse w ht))
  have dm := zonal_cube_inverse w ht hd tm
  have pm := inverse_positive w (cube_positive w hd ph) dm
  obtain ⟨y,ball,yy,minus,partner,area⟩ := thermal_partner w l' sq
    (inverse_positive w ph ht) qt tm dm
  obtain ⟨c,hh,hc⟩ := hd
  obtain ⟨j,cr,cj,dq,mj,nj,lt,zero,uniq⟩ := thermal_balance w xx base hh hc hq dm
  refine ⟨r,h,c,q,t,m,j,y,xx,base,hh,hc,compact,read,qt,ht,tm,
    (zonal_metric_iff w read).mpr tm,(zonal_response_iff w read).mpr tm,
    pm,dm,ball,yy,minus,partner,area,cr,cj,dq,mj,nj,lt,zero,uniq,
    thermal_radius_step w xx base hh hc,
    thermal_curvature w l' ht qt yy partner ball base hq hh cr,?_⟩
  intro a aa
  obtain ⟨v,ev,nv,vz⟩ := thermal_output w k' aa xx
  obtain ⟨b,tb,_⟩ := am_total w (ad_axis w (am_reverse w ht)) r
  have tr := am_move w tb am_refl am_refl (am_rev
    (am_assoc w (am_reverse w ht) hq am_one_left tb))
  exact ⟨thermal_excess w (inverse_positive w ph ht) tr ev nv vz,
    thermal_excess w (ro_times w ph ph hh) cr ev nv vz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSymbols
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Read the scale of the diagonal from both charts. Its
    reciprocal is the measured determinant. It normalizes the
    four recovered terms to a unit total, also at the origin. -/
theorem particle_symbols (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (hit : K x x z) :
    ∃ a b c d h q s m y B C D,
      ap_value Q e o x x a ∧ IntrinsicSum Q e a h ∧
      RayLaw Q e o (fun v u => K v x u) x e b c d ∧
      hs_read Q e o true e x e o q s ∧ IntrinsicSum Q q s e ∧
      am_mul Q e o h s e ∧ am_mul Q e o h q a ∧
      PlaneDet Q e o f (ChartMetric Q e o true x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o true x x) m ∧
      ro_positive Q e o m ∧ am_mul Q e o z m e ∧
      rball Q e o y ∧ ap_value Q e o y y q ∧ L y y z ∧
      am_mul Q e o m b B ∧ am_mul Q e o m c C ∧ am_mul Q e o m d D ∧
      hs_cube Q e o s m ∧ hs_cube Q e o q D ∧
      (∃ u v i j, am_mul Q e o s s u ∧ am_mul Q e o q q v ∧
        am_mul Q e o q u i ∧ am_mul Q e o s v j ∧
        am_mul Q e o t i B ∧ am_mul Q e o t j C) ∧
      RayValue Q e o e m B C D e := by
  obtain ⟨a,h,_,q,s,m,_,y,xx,ea,_,_,_,read,qs,hs,sm,metric,response,pm,zm,
    ball,yy,_,ly,_⟩ := thermal_reading w kc lp hit
  obtain ⟨_,_,_,hq⟩ := (zonal_coordinate (sign:=true) w xx am_refl ea).mp read
  have ra := am_star_axis w (ro_self w (ro_diag w xx))
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  obtain ⟨k,aa,_⟩ := am_total w ra a
  obtain ⟨d,ak,_⟩ := am_total w ra k
  obtain ⟨b,ta,_⟩ := am_total w rt a
  obtain ⟨c,tk,_⟩ := am_total w rt k
  have law := particle_column_law w kc two three xx aa ak ta tk
  obtain ⟨u,v,B,C,D,ss,qq,mb,mc,md,qD,⟨i,qu,ti⟩,⟨j,sv,tj⟩⟩ :=
    particle_normalize w aa ak ta tk hs hq sm
  have total := particle_ray_scale w (law e x z am_one_left hit)
    (am_one_right w (ad_axis w mb)) mb mc md (am_reverse w zm)
  exact ⟨a,b,c,d,h,q,s,m,y,B,C,D,xx,ea,law,read,qs,hs,hq,metric,response,pm,zm,
    ball,yy,ly,mb,mc,md,sm,qD,⟨u,v,i,j,ss,qq,qu,sv,ti,tj⟩,total⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHBalance
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop} {e o f s t a b m n q : X}

/-- Conjugation preserves the split of the selected unit. -/
theorem conjugate_split (w : rw_marked Q e o f M D P)
    (st : IntrinsicSum Q s t e) (sa : am_star Q e o s a) (tb : am_star Q e o t b) :
    IntrinsicSum Q a b e := by
  obtain ⟨j,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  have je := am_star_congr w (ap_star_add w sa tb st ab) am_star_one am_refl
  exact (ag_rows w am_refl am_refl je).mp ab

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCasimir
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d x y z t s q u v k m n j : X}
variable {K L : X → X → X → Prop}

/-- Intrinsic form of the critical line. The unit comes from the datum. -/
def Critical (Q : X → X → Prop) (e o s : X) : Prop :=
  ∃ a, am_star Q e o s a ∧ IntrinsicSum Q s a e


theorem line_at (w : rw_marked Q e o f M D P) (sa : am_star Q e o s a) :
    Critical Q e o s ↔ IntrinsicSum Q s a e :=
  ⟨fun ⟨_,sb,h⟩ => (ag_rows w am_refl (am_star_congr w sb sa am_refl) am_refl).mp h,
   fun h => ⟨a,sa,h⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHResidualLine
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

/-- d=s−t with s+t=1. Its trace vanishes precisely on the critical line.
    Only equality of whole rows is needed for the cancellation of two. -/
theorem residual_line (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (st : IntrinsicSum Q s t e) (td : IntrinsicSum Q t d s)
    (dc : am_star Q e o d c) (dx : IntrinsicSum Q d c x) :
    SameRow Q x o ↔ Critical Q e o s := by
  have g := an_group w
  have plus := g.reversible.toProbeSum.total
  obtain ⟨b,_,tb,_⟩ := am_star_total w (az_diff_axis w rs am_unit st)
  obtain ⟨a,bc⟩ := plus b c
  have sa := ap_star_add w tb dc td bc
  have ab := conjugate_split w st sa tb
  obtain ⟨u,ua⟩ := plus s a
  obtain ⟨v,vb⟩ := plus t b
  obtain ⟨l,ee⟩ := plus e e
  have uv := raq_medial w st ab ua vb ee
  have vx := raq_medial w td bc vb dx ua
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  constructor
  · intro xo
    have vu := (rc_add_zero w xo).mp vx
    have ue := ri_half_unique w ((ag_rows w am_refl vu am_refl).mp uv) ee am_refl
    exact ⟨a,sa,(ag_rows w am_refl am_refl ue).mp ua⟩
  intro line
  have ue := g.single ua ((line_at w sa).mp line)
  have ve := g.cancel ((ag_rows w ue am_refl am_refl).mp uv) ee am_refl
  exact g.cancel vx (zero v).2 (am_trans ue (am_rev ve))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHGraphPair
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}
variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E G H I J N U V W Y Z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

/-- Compare (a,d x) with (b,d* y) by reading both faces in each slot.
    The four labels a,b,x,y can be arbitrary points. -/
def GraphPair (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (d a x b y t : X) : Prop :=
  ∃ c u v A B, am_star Q e o d c ∧ am_mul Q e o d x u ∧ am_mul Q e o c y v ∧
    hs_decode Q e K L a b A ∧ hs_decode Q e K L u v B ∧ IntrinsicSum Q A B t


/-- Evaluating the two adjoint slots produces d squared, including
    when d is zero. -/
theorem graph_pair_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (ab : ap_value Q e o a b A)
    (xy : ap_value Q e o x y m) (zm : am_mul Q e o z m B) :
    GraphPair Q e o K L d a x b y t ↔ IntrinsicSum Q A B t := by
  have read := fun {x y r : X} => hs_decode_pair (x:=x) (y:=y) (a:=r) w k' l' am_refl
  have rd := ad_axis w dd
  obtain ⟨r,dm,_⟩ := am_total w rd m
  obtain ⟨s,dr,_⟩ := am_total w rd r
  have db := am_move w dr am_refl am_refl
    (am_congr w (am_compose w dd dm dr) zm am_refl am_refl)
  have value : ∀ {c u v}, am_star Q e o d c → am_mul Q e o d x u →
      am_mul Q e o c y v → ap_value Q e o u v B :=
    fun dc du cv => aq_second w (ap_linear w xy du dm) (am_star_rev w dc) cv db
  constructor
  · rintro ⟨c,u,v,_,_,dc,du,cv,h,k,add⟩
    exact (ag_rows w (ap_unique w (read.mpr h) ab)
      (ap_unique w (read.mpr k) (value dc du cv)) am_refl).mp add
  intro add
  obtain ⟨c,rc,dc,_⟩ := am_star_total w rd
  obtain ⟨u,du,_⟩ := am_total w rd x
  obtain ⟨v,cv,_⟩ := am_total w rc y
  exact ⟨c,u,v,A,B,dc,du,cv,read.mp ab,read.mp (value dc du cv),add⟩


/-- The family R can be any relation between two finite tables of points.
    It need not be linear, single-valued, or closed under any operation.
    The witness must be a member, tested against every member. -/
def GraphNull (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (d : X) {α : Type} (I : α → Prop) (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) : Prop :=
  ∃ φ ρ, R φ ρ ∧ (∃ i, I i ∧ ¬ SameRow Q (φ i) o) ∧
    ∀ ψ σ, R ψ σ → F (fun i => GraphPair Q e o K L d (ρ i) (φ i) (σ i) (ψ i)) o


/-- The two total diagonals are nonnegative, and the mass vanishes
    precisely when every included input row is blank. -/
theorem graph_diagonal (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (idx : IndexSum Q o I F)
    (terms : F (fun i => GraphPair Q e o K L d (ρ i) (φ i) (ρ i) (φ i)) t) :
    ∃ A m B, ro_real_square Q e o A ∧ ro_real_square Q e o m ∧
      (SameRow Q m o ↔ ∀ i, I i → SameRow Q (φ i) o) ∧
      am_mul Q e o z m B ∧ IntrinsicSum Q A B t := by
  have grp := an_group w
  have rz := am_closed w dd (ad_axis w dd)
  refine idx (fun I F => ∀ t,
    F (fun i => GraphPair Q e o K L d (ρ i) (φ i) (ρ i) (φ i)) t →
      ∃ A m B, ro_real_square Q e o A ∧ ro_real_square Q e o m ∧
        (SameRow Q m o ↔ ∀ i, I i → SameRow Q (φ i) o) ∧
        am_mul Q e o z m B ∧ IntrinsicSum Q A B t) ?_ ?_ t terms
  · intro l h
    change l = o at h
    subst l
    exact ⟨o,o,o,ro_zero,ro_zero,⟨fun _ _ h => h.elim,fun _ => am_refl⟩,
      am_zero_right w rz,(grp.reversible.toProbeSum.zero (ra_origin w) o).1⟩
  rintro J G i ih _ t ⟨l,r,prev,last,add⟩
  obtain ⟨a,m,b,pa,pm,test,zm,ab⟩ := ih l prev
  obtain ⟨c,rr,_⟩ := ap_total w (ρ i) (ρ i)
  obtain ⟨n,ff,_⟩ := ap_total w (φ i) (φ i)
  obtain ⟨v,zn,_⟩ := am_total w rz n
  have cv := (graph_pair_iff w k' l' dd rr ff zn).mp last
  obtain ⟨A,ac⟩ := grp.reversible.toProbeSum.total a c
  obtain ⟨M',mn⟩ := grp.reversible.toProbeSum.total m n
  obtain ⟨B,zM,_⟩ := am_total w rz M'
  have pn := ro_diag w ff
  refine ⟨A,M',B,ro_add w pa (ro_diag w rr) ac,ro_add w pm pn mn,?_,zM,
    raq_medial w ab cv ac (ag_distrib w mn zm zn zM) add⟩
  constructor
  · intro h j hj
    have split := ro_proper w pm pn ((ag_rows w am_refl am_refl h).mp mn)
    rcases hj with old|rfl
    · exact test.mp split.1 j old
    exact (ah_anisotropic w ff).mp split.2
  intro all
  have mo := test.mpr (fun j hj => all j (.inl hj))
  have no := (ah_anisotropic w ff).mpr (all i (.inr rfl))
  exact grp.single ((ag_rows w mo no am_refl).mp mn)
    ((grp.reversible.toProbeSum.zero (ra_origin w) o).1)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHGraphLine
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}
variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E G H I J N U V W Y Z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

/-- If a nonzero real factor times a scalar is self-adjoint, the scalar
    is self-adjoint as well. -/
theorem graph_real_factor (w : rw_marked Q e o f M D P)
    (sm : am_star Q e o m m) (live : ¬ SameRow Q m o)
    (zm : am_mul Q e o z m p) (sp : am_star Q e o p p) :
    am_star Q e o z z := by
  obtain ⟨u,ru,zu,_⟩ := am_star_total w (ad_axis w zm)
  obtain ⟨v,um,_⟩ := am_total w ru m
  have same := am_star_congr w (ac_star_product w zu sm zm um) sp am_refl
  have rm := am_star_axis w sm
  exact am_star_move w zu am_refl
    ((am_cancel w live (aq_comm w um rm) (aq_comm w zm rm)).mpr same)


/-- A + d² M = 0 with A nonnegative and M positive forces d + d* = 0.
    This covers A=0 too. If d + d* were nonzero, then the reality of
    d(d+d*) = d² + N(d) would make d real. Both summands would vanish. -/
theorem graph_skew (w : rw_marked Q e o f M D P)
    (pa : ro_real_square Q e o a) (pm : ro_positive Q e o m)
    (dd : am_mul Q e o d d z) (zm : am_mul Q e o z m p)
    (ap : IntrinsicSum Q a p o) (dc : am_star Q e o d c) :
    IntrinsicSum Q d c o := by
  have sz := graph_real_factor w (ro_self w pm.1) pm.2 zm
    (ro_difference w (ro_self w pa) am_star_zero ap)
  have grp := an_group w
  obtain ⟨x,dx⟩ := grp.reversible.toProbeSum.total d c
  have sx := ap_star_add w dc (am_star_rev w dc) dx (an_swap w dx)
  rcases ro_cases w x with xo|live
  · exact (ag_rows w am_refl am_refl xo).mp dx
  obtain ⟨n,dn,_⟩ := am_total w (ad_axis w dd) c
  obtain ⟨b,db,_⟩ := am_total w (ad_axis w dd) x
  have split := ag_distrib w dx dd dn db
  have sn := ro_self w (rr_norm w dc dn)
  have sd := graph_real_factor w sx live db (ap_star_add w sz sn split split)
  have pp := ro_product w (show ro_real_square Q e o z from ⟨d,sd,dd⟩) pm.1 zm
  have po := (ro_proper w pa pp ap).2
  have zo := ((am_zero w zm).mp po).resolve_right pm.2
  have dz := ((am_zero w dd).mp zo).elim id id
  have cz := (aq_star_zero w dc).mpr dz
  exact (ag_rows w dz cz am_refl).mpr ((grp.reversible.toProbeSum.zero (ra_origin w) o).1)


/-- A null vector pairs to zero against itself. This uses no special
    feature of the relation R beyond membership of the witness. -/
theorem graph_null_line (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rs : Aligned Q e s) (sa : IntrinsicSum Q s a e) (ad : IntrinsicSum Q a d s)
    (idx : IndexSum Q o I F) (null : GraphNull Q e o K L d I F R) :
    Critical Q e o s := by
  have rd := az_diff_axis w (az_diff_axis w rs am_unit sa) rs ad
  obtain ⟨z,dd,_⟩ := am_total w rd d
  obtain ⟨c,_,dc,_⟩ := am_star_total w rd
  obtain ⟨φ,ρ,mem,⟨i,hi,live⟩,all⟩ := null
  obtain ⟨A,m,B,pA,pm,test,zm,ab⟩ :=
    graph_diagonal (φ:=φ) (ρ:=ρ) w k' l' dd idx (all φ ρ mem)
  have skew := graph_skew w pA ⟨pm,fun h => live (test.mp h i hi)⟩ dd zm ab dc
  exact (residual_line w rs sa ad dc skew).mp am_refl


/-- Every point on the line is realized by an entire graph. Over one
    index take all inputs and the graph of a scalar multiplier. -/
theorem graph_line_witness (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rs : Aligned Q e s) (sa : IntrinsicSum Q s a e) (ad : IntrinsicSum Q a d s)
    (line : Critical Q e o s) :
    ∃ (I : X → Prop) (F : (X → X → Prop) → X → Prop) (r : X),
      IndexSum Q o I F ∧ Aligned Q e r ∧
        GraphNull Q e o K L d I F (fun φ ρ => ∀ i, am_mul Q e o r (φ i) (ρ i)) := by
  have rd := az_diff_axis w (az_diff_axis w rs am_unit sa) rs ad
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨c,rc,dc,_⟩ := am_star_total w rd
  obtain ⟨x,dx⟩ := grp.reversible.toProbeSum.total d c
  have xo := (residual_line w rs sa ad dc dx).mpr line
  have skew := (ag_rows w am_refl am_refl xo).mp dx
  have idx := index_next (Q:=Q) (o:=o) (α:=e) index_empty (fun h => h.elim)
  refine ⟨_,_,d,idx,rd,(fun _ => e),(fun _ => d),fun _ => am_one_right w rd,
    ⟨e,.inr rfl,am_one_live w⟩,?_⟩
  intro ψ σ all
  obtain ⟨v,cv,_⟩ := am_total w rc (ψ e)
  obtain ⟨A,ds,_⟩ := ap_total w d (σ e)
  obtain ⟨B,dv,_⟩ := ap_total w d v
  obtain ⟨u,ab⟩ := grp.reversible.toProbeSum.total A B
  have sum := ad_right w grp skew (all e) cv am_zero_left
  have du := ah_add_right w ds dv sum ab
  have uo := (aq_star_zero w (aq_star w du (ap_zero w d))).mp am_refl
  have read := fun {x y r : X} => hs_decode_pair (x:=x) (y:=y) (a:=r) w k' l' am_refl
  exact ⟨o,o,rfl,⟨c,d,v,A,B,dc,am_one_right w rd,cv,read.mp ds,read.mp dv,
    (ag_rows w am_refl am_refl uo).mp ab⟩,(zero o).1⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleReversal
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C D E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Reversing the four measured components preserves the readings
    exactly at critical spread, equivalently at unit squared radius.
    The endpoint comparison excludes the blank quadrance where
    the middle components both vanish. -/
theorem particle_reversal (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (hit : K x x z) :
    ∃ a b c d h q s m y B C D,
      ap_value Q e o x x a ∧ IntrinsicSum Q e a h ∧
      RayLaw Q e o (fun v u => K v x u) x e b c d ∧
      hs_read Q e o true e x e o q s ∧ IntrinsicSum Q q s e ∧
      am_mul Q e o h s e ∧ am_mul Q e o h q a ∧
      PlaneDet Q e o f (ChartMetric Q e o true x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o true x x) m ∧
      ro_positive Q e o m ∧ am_mul Q e o z m e ∧
      rball Q e o y ∧ ap_value Q e o y y q ∧ L y y z ∧
      am_mul Q e o m b B ∧ am_mul Q e o m c C ∧ am_mul Q e o m d D ∧
      hs_cube Q e o s m ∧ hs_cube Q e o q D ∧
      (∃ u v i j, am_mul Q e o s s u ∧ am_mul Q e o q q v ∧
        am_mul Q e o q u i ∧ am_mul Q e o s v j ∧
        am_mul Q e o t i B ∧ am_mul Q e o t j C) ∧
      RayValue Q e o e m B C D e ∧
      ((SameRow Q m D ∧ SameRow Q B C) ↔ Critical Q e o s) ∧
      (Critical Q e o s ↔ SameRow Q a e) ∧
      ∃ h', IntrinsicSum Q q h' s ∧
        (Critical Q e o s ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
          (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L h' I F R) := by
  obtain ⟨a,b,c,d,h,q,s,m,y,B,C,D,xx,ea,law,read,qs,hs,hq,metric,response,pm,zm,
    ball,yy,ly,mb,mc,md,sm,qD,⟨u,v,i,j,ss,qq,qu,sv,ti,tj⟩,total⟩ :=
    particle_symbols w kc lp two three hit
  have ph := ro_rise w (ro_diag w xx) (ro_unit w) (an_swap w ea)
  have ps := inverse_positive w ph hs
  have critical : Critical Q e o s ↔ SameRow Q q s := by
    refine (line_at w (ro_self w ps.1)).trans ?_
    exact ⟨fun pair => (an_group w).cancel (an_swap w qs) pair am_refl,
      fun same => (ag_rows w same am_refl am_refl).mp qs⟩
  obtain ⟨h',qh⟩ := (an_group w).reversible.onto q s
  have rs := am_star_axis w (ro_self w ps.1)
  have joined : Critical Q e o s ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
          (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L h' I F R := by
    constructor
    · intro line
      obtain ⟨I,F,_,idx,_,null⟩ :=
        graph_line_witness w kc lp rs (an_swap w qs) qh line
      exact ⟨X,I,F,_,idx,null⟩
    rintro ⟨_,_,_,_,idx,null⟩
    exact graph_null_line w kc lp rs (an_swap w qs) qh idx null
  refine ⟨a,b,c,d,h,q,s,m,y,B,C,D,xx,ea,law,read,qs,hs,hq,metric,response,pm,zm,
    ball,yy,ly,mb,mc,md,sm,qD,⟨u,v,i,j,ss,qq,qu,sv,ti,tj⟩,total,?_,
    critical.trans (am_cancel w ph.2 hq hs),h',qh,joined⟩
  refine Iff.trans ?_ critical.symm
  constructor
  · rintro ⟨ends,middle⟩
    have nq : ¬ SameRow Q q o := fun qo =>
      pm.2 (am_trans ends ((hs_cube_zero w qD).mpr qo))
    have nt := roc_live w (rc_succ (count_one w) two) three
    have ij := (am_cancel w nt ti tj).mpr middle
    obtain ⟨p,qp,_⟩ := am_total w (ad_axis w qq) s
    have sp := aq_comm w qp (ad_axis w ss)
    have si := raq_cross w qp ss qu
    have qj := raq_cross w sp qq sv
    have rp := am_closed w qp (ad_axis w ss)
    exact (am_cancel w (aq_live w qp nq ps.2) (aq_comm w qj rp) (aq_comm w si rp)).mpr
      (am_rev ij)
  intro same
  obtain ⟨_,uu,smul⟩ := sm
  obtain ⟨_,vv,qmul⟩ := qD
  have ends := am_congr w smul qmul (am_rev same) (am_congr w uu vv (am_rev same) (am_rev same))
  have ij := am_congr w qu sv same (am_congr w ss qq (am_rev same) (am_rev same))
  exact ⟨ends,am_congr w ti tj am_refl ij⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
