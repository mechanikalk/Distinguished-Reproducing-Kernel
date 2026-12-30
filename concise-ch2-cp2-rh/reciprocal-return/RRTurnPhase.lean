import RRTurnChart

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/- The next three steps recover the motion argument of
   SignedMotionSections in the reduced import closure. -/

/-- Moving one scalar between the area columns preserves the section. -/
theorem rr_section_balance (w : rw_marked Q e o f M D P) (s : hs_sections Q S)
    (ax : am_mul Q e o a x u) (ay : am_mul Q e o a y v) : S u y ↔ S x v := by
  obtain ⟨b,p⟩ := wa_total w x y
  obtain ⟨c,ac,_⟩ := am_total w (ad_axis w ax) b
  obtain ⟨_,_,read⟩ := hs_section_scalar w s
  exact (read (wa_scale w p ax ac)).trans (read (area_scale_right w p ay ac)).symm

theorem rr_motion_scale (w : rw_marked Q e o f M D P) (h : hs_perp_motion Q R)
    (xu : R x u) (yv : R y v) (ab : am_star Q e o a b)
    (ax : am_mul Q e o a x y) : am_mul Q e o b u v := by
  obtain ⟨S,s,_,col,_⟩ := hs_motion_sections w h
  obtain ⟨t,bt,_⟩ := am_total w (am_star_axis w (am_star_rev w ab)) u
  apply am_move w bt am_refl am_refl
  intro k
  obtain ⟨l,ak,_⟩ := am_total w (ad_axis w ax) k
  have eq := (am_adjoint w ab ak bt).symm.trans ((col xu l).symm.trans
    ((rr_section_balance w s ak ax).trans (col yv k)))
  exact ⟨fun p => w.1 _ _ (eq.mp (w.1 _ _ p)),fun p => w.1 _ _ (eq.mpr (w.1 _ _ p))⟩

theorem rr_motion_pair (w : rw_marked Q e o f M D P) (h : hs_perp_motion Q R)
    (xu : R x u) (yv : R y v) : ap_value Q e o x y a ↔ ap_value Q e o v u a := by
  have go {a : X} (p : ap_value Q e o x y a) : ap_value Q e o v u a := by
    refine ⟨p.1,?_⟩
    intro t b tu
    obtain ⟨l,_,tl,_,_⟩ := am_star_total w (ad_axis w tu)
    obtain ⟨k,tk,_⟩ := am_total w (ad_axis w tu) y
    obtain ⟨m,km⟩ := h.1.left k
    have lv := rr_motion_scale w h yv km tl tk
    exact (am_adjoint w (am_star_rev w tl) lv tu).symm.trans
      ((h.1.edge km xu).symm.trans ((Iff.intro (w.1 k x) (w.1 x k)).trans (p.2 tk)))
  refine ⟨go,?_⟩
  intro p
  obtain ⟨b,q,_⟩ := ap_total w x y
  exact ap_compat w q am_refl am_refl (ap_unique w (go q) p)

/-- Agreement at the mark is enough for agreement at every point.
    Each area tested on an arbitrary pair is reproduced on a pair
    whose second column is the mark. -/
theorem rr_first_column (w : rw_marked Q e o f M D P)
    (h : hs_perp_motion Q R) (g : hs_perp_motion Q S)
    (ej : R e j) (ek : S e k) (jk : SameRow Q j k)
    (xu : R x u) (xv : S x v) : SameRow Q u v := by
  obtain ⟨A,p,_,col,_⟩ := hs_motion_sections w h
  obtain ⟨B,q,_,other,_⟩ := hs_motion_sections w g
  obtain ⟨_,_,ra⟩ := hs_section_scalar w p
  obtain ⟨_,_,rb⟩ := hs_section_scalar w q
  intro t
  obtain ⟨a,tx⟩ := wa_total w t x
  obtain ⟨b,ab,_⟩ := (an_group w).inverse a
  have r := hs_sign_axis w (wa_aligned w tx) (show hs_sign Q o false a b from ab)
  obtain ⟨y,by',_⟩ := am_total w r f
  have ye := wa_flip w (area_scale_right w (wa_unit w) by' (am_one_right w r)) (an_swap w ab)
  have move : Q y j ↔ Q y k :=
    ⟨fun yj => w.1 _ _ ((jk y).mp (w.1 _ _ yj)),fun yk => w.1 _ _ ((jk y).mpr (w.1 _ _ yk))⟩
  have left := (col xu t).symm.trans ((ra tx).trans ((ra ye).symm.trans (col ej y)))
  have right := (other xv t).symm.trans ((rb tx).trans ((rb ye).symm.trans (other ek y)))
  have uv := left.trans (move.trans right.symm)
  exact ⟨fun ut => w.1 _ _ (uv.mp (w.1 _ _ ut)),fun vt => w.1 _ _ (uv.mpr (w.1 _ _ vt))⟩

/-- A phase is a recovered scalar whose product with its adjoint is one. -/
def RRPhase (Q : X → X → Prop) (e o a : X) : Prop :=
  ∃ b, am_star Q e o a b ∧ am_mul Q e o a b e

def RRRotated (Q : X → X → Prop) (e o a : X) (R : X → X → Prop) (x z : X) : Prop :=
  ∃ y, R x y ∧ am_mul Q e o a y z

theorem rr_undo (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b e) (by' : am_mul Q e o b y t) :
    am_mul Q e o a t y := by
  obtain ⟨v,av,_⟩ := am_total w (ad_axis w ab) t
  exact am_move w av am_refl am_refl
    (am_congr w (am_compose w ab by' av) am_one_left am_refl am_refl)

/-- Every phase acts on the family of perpendicular motions. -/
theorem rr_phase_action (w : rw_marked Q e o f M D P) (h : hs_perp_motion Q R)
    (p : RRPhase Q e o a) : hs_perp_motion Q (RRRotated Q e o a R) := by
  obtain ⟨b,star,ab⟩ := p
  have ra := ad_axis w ab
  have rb := am_star_axis w (am_star_rev w star)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨u,xu⟩ := h.1.left x
    obtain ⟨v,av,_⟩ := am_total w ra u
    exact ⟨v,u,xu,av⟩
  · intro y
    obtain ⟨t,bt,_⟩ := am_total w rb y
    obtain ⟨x,xt⟩ := h.1.right t
    exact ⟨x,t,xt,rr_undo w ab bt⟩
  · rintro x y z t ⟨u,xu,au⟩ ⟨v,yv,av⟩
    exact (h.1.edge xu yv).trans (am_adjoint w star au (rr_undo w (aq_comm w ab rb) av)).symm
  rintro x z ⟨u,xu,au⟩ y yx yz
  obtain ⟨t,bt,_⟩ := am_total w rb y
  have hit := (am_adjoint w (am_star_rev w star) bt au).mpr yz
  rcases bt with ⟨bo,_⟩|⟨H,G,m,_,yt⟩
  · exact am_one_live w ((am_zero w ab).mpr (.inr bo))
  exact h.2 x u xu t (total_aligned_flip ((m.1.2.2 yt x).mp (total_aligned_flip yx))) hit

theorem rr_first_scale (w : rw_marked Q e o f M D P) (ee : Q e e)
    (h : hs_perp_motion Q R) (ej : R e j) :
    ∃ U V, sc_pair Q U V ∧ U f j := by
  have nj : ¬ Origin Q j := fun z => z j ((h.1.edge ej ej).mp ee)
  exact rsl_orbit w (rsl_nf w) nj ((rsl_reverse_line w j).mp
    (fun t et jt => h.2 e j ej t (total_aligned_flip (rw_align et)) (w.1 _ _ jt)))

/-- The phase is read by pairing the two first images. Every other
    pair of corresponding images is related by the very same scalar. -/
theorem rr_phase_compare (w : rw_marked Q e o f M D P) (ee : Q e e)
    (h : hs_perp_motion Q R) (g : hs_perp_motion Q S) (ej : R e j) (ek : S e k) :
    ∃ a, RRPhase Q e o a ∧ ap_value Q e o k j a ∧
      (∀ x y z, R x y → S x z → am_mul Q e o a y z) ∧
      ∀ b, am_mul Q e o b j k → SameRow Q b a := by
  obtain ⟨U,V,p,fj⟩ := rr_first_scale w ee h ej
  obtain ⟨A,B,q,fk⟩ := rr_first_scale w ee g ek
  have rel := sc_join (rb_shift_back p) q
  obtain ⟨a,ea⟩ := rel.1.1 e
  have aj : am_mul Q e o a j k := am_of rel ea ⟨f,fj,fk⟩
  have ra := ad_axis w aj
  have jj := (rr_motion_pair w h ej ej).mp (ap_scalar w am_unit)
  have kk := (rr_motion_pair w g ek ek).mp (ap_scalar w am_unit)
  obtain ⟨b,rb,star,_⟩ := am_star_total w ra
  obtain ⟨c,ab,_⟩ := am_total w ra b
  have ce := ap_unique w (aq_norm w jj aj star ab (am_one_right w (am_closed w ab rb))) kk
  have phase : RRPhase Q e o a := ⟨b,star,am_move w ab am_refl am_refl ce⟩
  have kj := ap_linear w jj aj (am_one_right w ra)
  refine ⟨a,phase,kj,?_,fun _ t => ap_unique w (ap_linear w jj t (am_one_right w (ad_axis w t))) kj⟩
  intro x y z xy xz
  obtain ⟨u,ay,_⟩ := am_total w ra y
  have uz := rr_first_column w (rr_phase_action w h phase) g ⟨j,ej,aj⟩ ek am_refl ⟨y,xy,ay⟩ xz
  exact am_move w ay am_refl am_refl uz

/-- The four steps at the mark for a self-paired motion. -/
def RRPairedCycle (Q : X → X → Prop) (e : X) (H : X → X → Prop) (i n j : X) : Prop :=
  Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n j ∧ H j e ∧ ¬ SameRow Q e n

theorem rr_paired_square (w : rw_marked Q e o f M D P)
    (h : RRPairedCycle Q e H i n j) :
    IntrinsicSum Q e n o ∧ am_mul Q e o i i n ∧ ∀ x y, H x y → am_mul Q e o i x y := by
  obtain ⟨p,ei,step,nj,je,ne⟩ := h
  have move := repeat_paired.mp p
  have sq := sc_join move move
  have nn : am_mul Q e o n n e := am_of sq ⟨i,ei,step⟩ ⟨j,nj,je⟩
  exact ⟨(an_order_two w nn).resolve_left ne,am_of move ei step,fun _ _ => am_of move ei⟩

theorem rr_paired_iff (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    (∃ H r b, RRPairedCycle Q e H i r b) ↔ am_mul Q e o i i n := by
  constructor
  · rintro ⟨_,_,_,h⟩
    obtain ⟨er,ii,_⟩ := rr_paired_square w h
    exact am_move w ii am_refl am_refl (an_unique w er en)
  intro ii
  have ri := ad_axis w ii
  obtain ⟨j,_,star,_⟩ := am_star_total w ri
  have ij := an_skew w en ii star
  exact ⟨am_mul Q e o i,n,j,repeat_paired.mpr (an_simultaneous w en ii star),
    am_one_right w ri,ii,(an_right w en ri).mpr ij,an_square_inverse w en ii ij,
    an_distinct w en⟩

/-- If both i and x square to the negative unit, then (ix)²=1.
    The two possibilities for ix give exactly the two rows ±i. -/
theorem rr_root_rows (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n)
    (ij : IntrinsicSum Q i j o) :
    am_mul Q e o x x n ↔ SameRow Q x i ∨ SameRow Q x j := by
  have one := an_square_inverse w en ii ij
  have ri := ad_axis w ii
  have live : ¬ SameRow Q i o := fun z => am_one_live w ((am_zero w one).mpr (.inl z))
  constructor
  · intro xx
    obtain ⟨t,ix,_⟩ := am_total w ri x
    have xt := az_exchange w ix (aq_comm w ix (ad_axis w xx)) xx ix
      ((an_right w en ri).mpr ij)
    have tt := am_compose w ix xt one
    rcases an_order_two w tt with et|et
    · exact .inr ((am_cancel w live ix one).mpr (am_rev et))
    exact .inl ((am_cancel w live ix ii).mpr (an_unique w et en))
  rintro (xi|xj)
  · exact am_move w ii (am_rev xi) (am_rev xi) am_refl
  have ni := (an_left w en).mpr ij
  have jj := am_compose w ni one (am_one_right w (ad_axis w ni))
  exact am_move w jj (am_rev xj) (am_rev xj) am_refl

def RRPairedLaw (Q : X → X → Prop) (e o f : X) : Prop :=
  (∃ i j, IntrinsicSum Q i j o ∧ ¬ SameRow Q i j ∧ am_star Q e o i j ∧
    ∀ x, (∃ H r b, RRPairedCycle Q e H x r b) ↔ SameRow Q x i ∨ SameRow Q x j) ∧
  (∀ x y, Aligned Q e x → Aligned Q e y → wa Q e f o x y o) ∧
  ∀ H i n j, RRPairedCycle Q e H i n j →
    (∀ x y, H x y → am_mul Q e o i x y ∧ (Aligned Q e x → Aligned Q e y)) ∧
    ∀ R, hs_perp_motion Q R → ∀ x y u v t, H x y → R x u → H u v → R y t →
      IntrinsicSum Q v t o

/-- All paired turns preserve the axis and hence produce zero
    two-column area there. Every choice anticommutes with every
    perpendicular turn. -/
theorem rr_paired_law (w : rw_marked Q e o f M D P) : RRPairedLaw Q e o f := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨n,en,_⟩ := (an_group w).inverse e
    obtain ⟨i,j,_,_,ii,_,_,_,ne,star,ij,_⟩ := an_quarter w en
    exact ⟨i,j,ij,ne,star,fun _ => (rr_paired_iff w en).trans (rr_root_rows w en ii ij)⟩
  · intro x y rx ry
    exact area_scale_right w (wa_scale w (wa_self w e) (am_one_right w rx) (am_zero_right w rx))
      (am_one_right w ry) (am_zero_right w ry)
  intro H i n j h
  obtain ⟨en,ii,mul⟩ := rr_paired_square w h
  refine ⟨fun x y xy => ⟨mul x y xy,am_closed w (mul x y xy)⟩,?_⟩
  intro R rot x y u v t xy xu uv yt
  obtain ⟨a,_,star,_⟩ := am_star_total w (ad_axis w ii)
  exact ad_right w (an_group w) (an_skew w en ii star) (mul u v uv)
    (rr_motion_scale w rot xu yt star (mul x y xy)) am_zero_left

/-- The positive determinant is the first returned value. The
    second return reads the reciprocal of the negative determinant,
    with the recovered convention at zero. -/
def RRChartTables (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) : Prop :=
  ∀ x y z, (K x y z ↔ PlaneDet Q e o f (ChartBack Q e o true x y) z) ∧
    (L x y z ↔ ∃ c, PlaneDet Q e o f (ChartBack Q e o false x y) c ∧ ac_recip Q e o c z)

theorem rr_chart_tables (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : RRChartTables Q e o f K L := by
  intro x y z
  refine ⟨((first x y z).trans (hs_compact w)).trans ?_,
    ((second x y z).trans (hs_partner w)).trans ?_⟩
  · constructor
    · rintro ⟨_,p,cube⟩
      exact (back_det w p).mpr cube
    intro det
    obtain ⟨a,p⟩ := hs_total w true am_unit am_unit x y
    exact ⟨a,p,(back_det w p).mp det⟩
  constructor
  · rintro ⟨_,c,p,cube,inv⟩
    exact ⟨c,(back_det w p).mpr cube,inv⟩
  rintro ⟨c,det,inv⟩
  obtain ⟨a,p⟩ := hs_total w false am_unit am_unit x y
  exact ⟨a,c,p,(back_det w p).mp det,inv⟩

/-- Every pair with nonzero area recovers the determinant, including
    the off-cycle pair in RRAreaCycle. The equivalence still holds
    when the chart itself is singular. -/
def RRCalibration (Q : X → X → Prop) (e o f : X) : Prop :=
  (∀ sign x y u, ∃ p, ChartBack Q e o sign x y u p) ∧
  ∀ sign x y u v z p q c, wa Q e f o u v z → ¬ SameRow Q z o →
    ChartBack Q e o sign x y u p → ChartBack Q e o sign x y v q →
    (PlaneDet Q e o f (ChartBack Q e o sign x y) c ↔
      ∃ t, wa Q e f o p q t ∧ am_mul Q e o c z t)

theorem rr_calibration (w : rw_marked Q e o f M D P) : RRCalibration Q e o f := by
  refine ⟨back_total w,?_⟩
  intro sign x y u v z p q c uv live up vq
  obtain ⟨a,base⟩ := hs_total w sign am_unit am_unit x y
  constructor
  · intro det
    have ac := (back_det w base).mp det
    obtain ⟨t,ct,_⟩ := am_total w (cube_input w ac).2 z
    exact ⟨t,back_area w base uv up vq ac ct,ct⟩
  rintro ⟨t,area,ct⟩
  obtain ⟨b,ab,rb⟩ := denominator_cube w (hs_axis w base)
  obtain ⟨r,br,_⟩ := am_total w rb z
  have rt := wa_unique w (back_area w base uv up vq ab br) area
  have rz := wa_aligned w uv
  have bc := (am_cancel w live (aq_comm w br rz) (aq_comm w ct rz)).mpr rt
  obtain ⟨m,aa,am'⟩ := ab
  exact (back_det w base).mpr ⟨m,aa,am_move w am' am_refl am_refl bc⟩

/-- The reversal is detectable on i and the mark. -/
theorem rr_reversal_test (w : rw_marked Q e o f M D P) (h : hs_perp_motion Q R) :
    ∃ x u v a, R x u ∧ R e v ∧ ap_value Q e o x e a ∧ ¬ ap_value Q e o u v a := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,_,ii,_,_,_,ne,star,_⟩ := an_quarter w en
  obtain ⟨u,iu⟩ := h.1.left i
  obtain ⟨v,ev⟩ := h.1.left e
  have ie := ap_scalar w (ad_axis w ii)
  have uv := (rr_motion_pair w h ev iu).mp (ap_swap w ie star)
  exact ⟨i,u,v,i,iu,ev,ie,fun read => ne (ap_unique w read uv)⟩

/-- The phase ambiguity survives joint testing of both tables. -/
def RRTurnPhase (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) : Prop :=
  ∃ o f M D P, rw_marked Q e o f M D P ∧ RRChartTables Q e o f K L ∧
    RRPairedLaw Q e o f ∧ RRCalibration Q e o f ∧ (∃ R, hs_perp_motion Q R) ∧
    ∀ R, hs_perp_motion Q R →
      (∃ x u v a, R x u ∧ R e v ∧ ap_value Q e o x e a ∧ ¬ ap_value Q e o u v a) ∧
      (∀ x y u v, R x u → R y v → ∀ z,
        (ap_value Q e o x y z ↔ ap_value Q e o v u z) ∧
        (K x y z ↔ K v u z) ∧ (L x y z ↔ L v u z)) ∧
      (∀ x y u v a b, R x u → R y v → am_star Q e o a b →
        am_mul Q e o a x y → am_mul Q e o b u v) ∧
      (∀ a, RRPhase Q e o a → hs_perp_motion Q (RRRotated Q e o a R)) ∧
      ∀ S, hs_perp_motion Q S → ∀ j k, R e j → S e k →
        ∃ a, RRPhase Q e o a ∧ ap_value Q e o k j a ∧
          (∀ x y z, R x y → S x z → am_mul Q e o a y z) ∧
          ∀ b, am_mul Q e o b j k → SameRow Q b a

theorem rr_turn_phase (s : rax_solution Q e K L) (ee : Q e e) : RRTurnPhase Q e K L := by
  obtain ⟨o,f,M,D,P,w,first,second⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨R,h,_⟩ := hs_perp_exists w
  refine ⟨o,f,M,D,P,w,rr_chart_tables w first second,rr_paired_law w,rr_calibration w,⟨R,h⟩,?_⟩
  intro R h
  refine ⟨rr_reversal_test w h,?_,fun _ _ _ _ _ _ => rr_motion_scale w h,fun _ => rr_phase_action w h,
    fun _ g _ _ => rr_phase_compare w ee h g⟩
  intro x y u v xu yv z
  have flip (a : X) : ap_value Q e o x y a ↔ ap_value Q e o v u a := rr_motion_pair w h xu yv
  refine ⟨flip z,(first x y z).trans (Iff.trans ?_ (first v u z).symm),
    (second x y z).trans (Iff.trans ?_ (second v u z).symm)⟩
  · exact ⟨fun ⟨a,p,t⟩ => ⟨a,(flip a).mp p,t⟩,fun ⟨a,p,t⟩ => ⟨a,(flip a).mpr p,t⟩⟩
  exact ⟨fun ⟨a,b,c,p,t⟩ => ⟨a,b,c,(flip a).mp p,t⟩,fun ⟨a,b,c,p,t⟩ => ⟨a,b,c,(flip a).mpr p,t⟩⟩

#print axioms rr_section_balance
#print axioms rr_motion_scale
#print axioms rr_motion_pair
#print axioms rr_first_column
#print axioms RRPhase
#print axioms RRRotated
#print axioms rr_undo
#print axioms rr_phase_action
#print axioms rr_first_scale
#print axioms rr_phase_compare
#print axioms RRPairedCycle
#print axioms rr_paired_square
#print axioms rr_paired_iff
#print axioms rr_root_rows
#print axioms RRPairedLaw
#print axioms rr_paired_law
#print axioms RRChartTables
#print axioms rr_chart_tables
#print axioms RRCalibration
#print axioms rr_calibration
#print axioms rr_reversal_test
#print axioms RRTurnPhase
#print axioms rr_turn_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
