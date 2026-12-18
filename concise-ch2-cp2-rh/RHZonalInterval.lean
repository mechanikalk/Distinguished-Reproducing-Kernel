import RHZonalLabel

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

theorem within_antisymm (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hj : rc_count Q e o j) (jn : Within Q e o j n) (nj : Within Q e o n j) : j = n := by
  obtain ⟨a,ha,ja⟩ := jn
  obtain ⟨b,hb,nb⟩ := nj
  have g := an_group w
  obtain ⟨c,ab⟩ := g.reversible.toProbeSum.total a b
  have co := g.cancel (az_rotate w ja ab nb) (g.reversible.toProbeSum.zero g.origin j).2 am_refl
  have ao := (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
    ((ag_rows w am_refl am_refl co).mp ab)).1
  exact (pin (rw_exact pin (am_star_axis w (rc_self w hj))) (am_rev ((rc_add_zero w ao).mp ja))).symm

/-- Advancing the lower endpoint removes exactly its equality case. -/
theorem within_succ_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hj : rc_count Q e o j) (hn : rc_count Q e o n) (jk : IntrinsicSum Q j e k) :
    Within Q e o k n ↔ Within Q e o j n ∧ j ≠ n := by
  have one : Within Q e o j k := ⟨e,count_one w,jk⟩
  constructor
  · intro kn
    refine ⟨within_trans w one kn,?_⟩
    intro eq
    subst n
    have same := within_antisymm w pin hj one kn
    subst k
    have g := an_group w
    exact am_one_live w (g.cancel jk (g.reversible.toProbeSum.zero g.origin j).2 am_refl)
  rintro ⟨⟨d,hd,jd⟩,ne⟩
  rcases rc_cases hd with z|⟨c,hc,cd⟩
  · exact (ne (pin (rw_exact pin (am_star_axis w (rc_self w hn))) ((rc_add_zero w z).mp jd))).elim
  exact ⟨c,hc,an_swap w (az_rotate w cd (an_swap w jk) (an_swap w jd))⟩

/-- For n=j+d the exact label gap is d(j+n+2). The second factor
    is positive even at j=n=0. -/
theorem zlabel_gap (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hn : rc_count Q e o n) (hd : rc_count Q e o d)
    (jd : IntrinsicSum Q j d n) (first : ZLabel Q e o j l) (second : ZLabel Q e o n m) :
    ∃ b v p r, IntrinsicSum Q n e b ∧ IntrinsicSum Q b e v ∧ IntrinsicSum Q j v p ∧
      ro_positive Q e o p ∧ am_mul Q e o d p r ∧ rc_count Q e o r ∧
      IntrinsicSum Q l r m ∧ (SameRow Q r o ↔ SameRow Q d o) := by
  obtain ⟨a,u,ja,au,ju⟩ := first
  obtain ⟨b,v,nb,bv,nv⟩ := second
  have da := (rc_add_step w ja (an_swap w jd)).mpr nb
  have du := (rc_add_step w au da).mpr bv
  have g := an_group w
  obtain ⟨p,jv⟩ := g.reversible.toProbeSum.total j v
  have pv := ro_rise w (roc_nonnegative w (rc_succ hn nb)) (ro_unit w) bv
  have pp := ro_rise w (roc_nonnegative w hj) pv jv
  have rd := am_star_axis w (rc_self w hd)
  obtain ⟨x,dx,_⟩ := am_total w rd j
  obtain ⟨y,dy,_⟩ := am_total w rd v
  obtain ⟨r,dr,_⟩ := am_total w rd p
  obtain ⟨z,jz,_⟩ := am_total w (ad_axis w ju) v
  have lx := ag_distrib w (an_swap w du) ju (aq_comm w dx (ad_axis w ju)) jz
  have zy := ad_right w g jd jz dy nv
  have xy := ag_distrib w jv dx dy dr
  exact ⟨b,v,p,r,nb,bv,jv,pp,dr,count_mul w hd (count_add w hj (rc_succ (rc_succ hn nb) bv) jv) dr,
    az_rotate w lx xy zy,⟨fun z => ((am_zero w dr).mp z).resolve_right pp.2,
      fun z => (am_zero w dr).mpr (.inl z)⟩⟩

theorem zlabel_mono (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hn : rc_count Q e o n)
    (first : ZLabel Q e o j l) (second : ZLabel Q e o n m) (le : Within Q e o j n) :
    Within Q e o l m := by
  obtain ⟨d,hd,jd⟩ := le
  obtain ⟨_,_,_,r,_,_,_,_,_,hr,lr,_⟩ := zlabel_gap w hj hn hd jd first second
  exact ⟨r,hr,lr⟩

theorem zlabel_within (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hj : rc_count Q e o j) (hn : rc_count Q e o n)
    (first : ZLabel Q e o j l) (second : ZLabel Q e o n m) :
    Within Q e o j n ↔ Within Q e o l m := by
  refine ⟨zlabel_mono w hj hn first second,?_⟩
  intro lm
  obtain ⟨d,hd,jd|nd⟩ := rc_distance w hj hn
  · exact ⟨d,hd,jd⟩
  have ml := zlabel_mono w hn hj second first ⟨d,hd,nd⟩
  have eq := within_antisymm w pin (zlabel_count w hj first) lm ml
  subst m
  have same := zlabel_injective w pin hj hn first second
  subst n
  exact ⟨o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) j).2⟩

#print axioms within_antisymm
#print axioms within_succ_iff
#print axioms zlabel_gap
#print axioms zlabel_mono
#print axioms zlabel_within
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
