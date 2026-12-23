import SightCollision
import SightFacts

/-! What one comparison forgets. Proofs from 9fc26aff1. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

-- RHCasimir.lean
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d x y z t s q u v k m n j : X}
variable {K L : X → X → X → Prop}

/-- Intrinsic form of the critical line. The unit comes from the datum. -/
def Critical (Q : X → X → Prop) (e o s : X) : Prop :=
  ∃ a, am_star Q e o s a ∧ IntrinsicSum Q s a e

end

-- observability/SightLoss.lean
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}

/-- Realize the centered variable d=2s−1. On the line, d* would be
    -d, so squaring could not distinguish the two orders. -/
theorem sight_center (w : rw_marked Q e o f M D P) (dy : am_star Q e o d y)
    (dd : am_mul Q e o d d a) (ab : am_star Q e o a b) (ne : ¬ SameRow Q a b) :
    ∃ s t, Aligned Q e s ∧ IntrinsicSum Q s t e ∧ IntrinsicSum Q t d s ∧
      ¬ Critical Q e o s := by
  have g := an_group w
  obtain ⟨r,rr,ed,_⟩ := ah_sum w am_unit (ad_axis w dd)
  obtain ⟨i,ri,two,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨s,si⟩ := ap_divide w ri rr (ri_two_live w two)
  have rs := ad_axis w si
  have ss := (ri_double w two).mp (aq_comm w si ri)
  obtain ⟨t,st⟩ := g.reversible.onto s e
  have td := an_swap w (az_difference w ed ss st)
  refine ⟨s,t,rs,st,td,?_⟩
  rintro ⟨v,sv,sv'⟩
  have sa := am_star_move w sv am_refl (g.cancel sv' st am_refl)
  obtain ⟨_,sum⟩ := g.reversible.toProbeSum.total s y
  have sy := (ag_rows w am_refl am_refl
    (am_star_congr w (ap_star_add w (am_star_rev w sa) dy td sum) sa am_refl)).mp sum
  have opp := an_swap w (az_difference w sy (g.reversible.toProbeSum.zero (ra_origin w) t).2 td)
  have ry := am_star_axis w (am_star_rev w dy)
  have yy := rr_square_star w dd dy ab
  obtain ⟨_,yd,_⟩ := am_total w ry d
  have da := ad_right w g (an_swap w opp) yd dd am_zero_left
  have db := ag_distrib w opp yd yy (am_zero_right w ry)
  exact ne (an_unique w da db)

/-- The centered difference of the two cubes vanishes at exactly the
    origin and the two exceptional rows. Use the same fixed pair for
    every test, including the test of logical readability below. -/
theorem sight_equal_cubes (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n)
    (ab : IntrinsicSum Q a b o) (prod : am_mul Q e o a b n)
    (ak : ac_shift Q e o a k) (bk : ac_shift Q e o b k)
    (rs : IntrinsicSum Q r s o) (ru : ac_shift Q e o r u) (sv : ac_shift Q e o s v) :
    SameRow Q u v ↔ SameRow Q r o ∨ SameRow Q r a ∨ SameRow Q r b := by
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).2
  constructor
  · intro eq
    have ru' := ru
    have sv' := sv
    obtain ⟨i,_,ei,ii,iu⟩ := ru'
    obtain ⟨_,_,ej,jj,_⟩ := sv'
    have re := ap_scalar w (az_diff_axis w am_unit (ad_axis w ii) ei)
    have se := ap_scalar w (az_diff_axis w am_unit (ad_axis w jj) ej)
    obtain ⟨l,inv⟩ := ac_recip_total w (am_closed w iu (am_closed w ii (ad_axis w ii)))
    have su := hs_shift_move w sv am_refl (am_rev eq)
    have hit : hs_match (ac_compact Q e o) (ac_partner Q e o) r e s e :=
      ⟨⟨u,⟨r,re,ru⟩,s,se,su⟩,l,⟨r,s,u,re,rs,su,inv⟩,s,r,u,se,an_swap w rs,ru,inv⟩
    rcases hs_match_ambiguity w two three re se hit with same|⟨_,mul⟩
    · exact .inl (ri_half_unique w ((ag_rows w am_refl (am_rev same) am_refl).mp rs) zero am_refl)
    rcases sight_exchange w ab prod rs mul with ⟨ar,_⟩|⟨br,_⟩
    · exact .inr (.inl (am_rev ar))
    exact .inr (.inr (am_rev br))
  have opp {x y : X} (xy : IntrinsicSum Q x y o) (rx : SameRow Q r x) : SameRow Q s y :=
    an_unique w ((ag_rows w rx am_refl am_refl).mp rs) xy
  rintro (ro | ra | rb)
  · exact ac_shift_unique w ru sv (am_trans ro (am_rev (opp zero ro)))
  · exact am_trans (ac_shift_unique w ru ak ra) (am_rev (ac_shift_unique w sv bk (opp ab ra)))
  exact am_trans (ac_shift_unique w ru bk rb) (am_rev (ac_shift_unique w sv ak (opp (an_swap w ab) rb)))

/-- The same two realizations witness both failures of prediction. For
    every scalar predicate, the only extra condition imposed by a single
    report is agreement on this very pair of rows. -/
def CellLoss (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  (¬ PredictsCell K L (fun x p => IntrinsicSum Q x x p)) ∧
  (¬ PredictsCell K L (fun x p => IntrinsicSum Q p p x)) ∧
  ∃ s t d y a b k l, Aligned Q e s ∧ IntrinsicSum Q s t e ∧ IntrinsicSum Q t d s ∧
    ¬ Critical Q e o s ∧ am_star Q e o d y ∧ am_mul Q e o d d a ∧ am_star Q e o a b ∧
    ap_value Q e o d y a ∧ ap_value Q e o y d b ∧ ¬ SameRow Q a b ∧
    IntrinsicSum Q a b o ∧ am_mul Q e o k l e ∧
    (∃ i j h, IntrinsicSum Q e e i ∧ IntrinsicSum Q i e j ∧ am_mul Q e o a b j ∧
      hs_cube Q e o i h ∧ IntrinsicSum Q h k o) ∧
    SightBalance Q e o a b k k ∧ K d y k ∧ L d y l ∧ SameCell K L d y y d ∧
    (∀ p q, IntrinsicSum Q d d p → IntrinsicSum Q y y q → ¬ SameCell K L p y q d) ∧
    (∀ p q, IntrinsicSum Q p p d → IntrinsicSum Q q q y → ¬ SameCell K L p y q d) ∧
    (∀ r s u v, IntrinsicSum Q r s o → ac_shift Q e o r u → ac_shift Q e o s v →
      (SameRow Q u v ↔ SameRow Q r o ∨ SameRow Q r a ∨ SameRow Q r b)) ∧
    (∀ A, SingleFact Q e o K L A ↔ DoubleFact Q e o K L A ∧ (A a ↔ A b)) ∧
    DoubleFact Q e o K L (SameRow Q a) ∧ ¬ SingleFact Q e o K L (SameRow Q a)

theorem sight_loss (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    CellLoss Q e o K L := by
  obtain ⟨d,y,a,b,k,l,dy,xy,yx,ne,xk,xl,yk,yl,star,dd,ab,_,kl,i,j,h,two,three,prod,cube,neg⟩ :=
    sight_collision w kc lc
  obtain ⟨s,t,rs,st,td,off⟩ := sight_center w dy dd star ne
  obtain ⟨_,xy',as'⟩ := (kc _ _ _).mp xk
  obtain ⟨_,yx',bs'⟩ := (kc _ _ _).mp yk
  have ak := hs_shift_move w as' (ap_unique w xy' xy) am_refl
  have bk := hs_shift_move w bs' (ap_unique w yx' yx) am_refl
  have meet := sight_balance w ab ak bk
  have now : SameCell K L d y y d :=
    (sight_cell w kc lc).mp ⟨⟨k,xk,yk⟩,l,xl,yl⟩
  have more : ∀ p q, IntrinsicSum Q d d p → IntrinsicSum Q y y q → ¬ SameCell K L p y q d :=
    fun _ _ dp yq eq => ne ((sight_two w kc lc xy yx dp yq).mpr ⟨now,eq⟩)
  have less : ∀ p q, IntrinsicSum Q p p d → IntrinsicSum Q q q y → ¬ SameCell K L p y q d :=
    fun _ _ pd qy eq => ne (sight_half w kc lc xy yx pd qy now eq)
  obtain ⟨dbl,half,_⟩ := sight_scale w
  obtain ⟨p,dp⟩ := dbl d
  obtain ⟨q,yq⟩ := dbl y
  obtain ⟨r,rd⟩ := half d
  obtain ⟨u,uy⟩ := half y
  have law := sight_single_fact w kc lc two three ab prod xy yx xk xl yk yl
  refine ⟨sight_no_rule w kc lc (step := fun x p => IntrinsicSum Q x x p)
    dp yq now (more p q dp yq),
    sight_no_rule w kc lc (step := fun x p => IntrinsicSum Q p p x)
    rd uy now (less r u rd uy),s,t,d,y,a,b,k,l,rs,st,td,off,dy,dd,star,xy,yx,ne,ab,kl,
    ⟨i,j,h,two,three,prod,cube,neg⟩,meet,xk,xl,now,more,less,
    fun _ _ _ _ => sight_equal_cubes w two three ab prod ak bk,law,?_,?_⟩
  · exact (sight_double_fact w kc lc _).mpr fun _ _ _ eq =>
      ⟨fun ar => am_trans ar eq,fun ar => am_trans ar (am_rev eq)⟩
  intro one
  exact ne (((law _).mp one).2.mp am_refl)

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
