import BFrLate
import BFrStopCap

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
variable {E₀ : X → Prop}

/-- Descend in the count on the same predicate. -/
theorem bfr_lower (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (step : ∀ r s, rc_count Q e o r → Within Q e o p r → IntrinsicSum Q r e s →
      C s → C r) (move : ∀ s, SameRow Q s p → C s → C p)
    (high : Within Q e o p h) (top : C h) : C p := by
  obtain ⟨j,hj,pj⟩ := high
  refine rc_induct hj (fun i => ∀ s, IntrinsicSum Q p i s → C s → C p) ?_ ?_ h pj top
  · intro i io s pi'
    exact move s (am_rev ((rc_add_zero w io).mp pi'))
  intro i l hi ih il s pl old
  obtain ⟨r,pr⟩ := (an_group w).reversible.toProbeSum.total p i
  exact ih r pr (step r s (count_add w hp hi pr) ⟨i,hi,pr⟩
    ((rc_add_step w il pr).mp pl) old)

theorem bfr_band_more (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (le : Within Q e o k l) (cap : BFrBand Q e o G b n k) : BFrBand Q e o G b n l := by
  intro m x y hm bm mn read lm
  obtain ⟨z,mk,_⟩ := am_total w (cd_axis w hm) k
  exact within_trans w (cap m x z hm bm mn read (aq_comm w mk (cd_axis w hk)))
    (be_mono w hm le mk (aq_comm w lm (cd_axis w hm)))

/-- The initial segment costs one fixed slope. Only the lower
    endpoint moves in the descent that removes this cost. -/
theorem bfr_tail_upgrade (w : rw_marked Q e o f M D P) (src : BOData Q e o R)
    (ctrl : BFrControl Q e o R G) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (step : ∀ b, rc_count Q e o b → ∃ a, rc_count Q e o a ∧
      ∀ n k l r s x y, rc_count Q e o n → rc_count Q e o k → ¬ SameRow Q k o →
      am_mul Q e o p k l → rc_count Q e o r → Within Q e o p r →
      IntrinsicSum Q r e s → am_mul Q e o s l x → am_mul Q e o r l y →
      BFrBand Q e o R b n k → BFrBand Q e o G b n x → BFrBand Q e o G a n y) :
    BFrTail Q e o R G := by
  obtain ⟨c,hc,_,lift⟩ := ctrl
  obtain ⟨q,hq,pp⟩ := cd_mul w hp hp
  refine ⟨q,hq,aq_live w pp np np,?_⟩
  intro b hb
  obtain ⟨u,hu,nu,early⟩ := bfr_stop_early w src hb
  let Good := fun r => ∃ a, rc_count Q e o a ∧
    ∀ n k l y, rc_count Q e o n → rc_count Q e o k → ¬ SameRow Q k o →
      am_mul Q e o p k l → am_mul Q e o r l y →
      BFrBand Q e o R b n k → BFrBand Q e o G a n y
  have drop : ∀ r s, rc_count Q e o r → Within Q e o p r →
      IntrinsicSum Q r e s → Good s → Good r := by
    rintro r s hr pr rs ⟨t,ht,old⟩
    obtain ⟨d,bt⟩ := (an_group w).reversible.toProbeSum.total b t
    obtain ⟨a,ha,work⟩ := step d (count_add w hb ht bt)
    refine ⟨a,ha,?_⟩
    intro n k l y hn hk nk pk ry cap
    obtain ⟨x,_,sx⟩ := cd_mul w (rc_succ hr rs) (count_mul w hp hk pk)
    have before := old n k l x hn hk nk pk sx cap
    exact work n k l r s x y hn hk nk pk hr pr rs sx ry
      (fun m v z hm dm => cap m v z hm (within_trans w ⟨t,ht,bt⟩ dm))
      (fun m v z hm dm => before m v z hm (within_trans w ⟨b,hb,an_swap w bt⟩ dm))
  have move : ∀ s, SameRow Q s p → Good s → Good p := by
    rintro s sp ⟨a,ha,test⟩
    exact ⟨a,ha,fun n k l y hn hk nk pk py =>
      test n k l y hn hk nk pk (am_move w py (am_rev sp) am_refl am_refl)⟩
  obtain ⟨g,hg,cu⟩ := cd_mul w hc hu
  obtain ⟨s,gp⟩ := (an_group w).reversible.toProbeSum.total g p
  have hs := count_add w hg hp gp
  have top : Good s := by
    refine ⟨b,hb,?_⟩
    intro n k l y hn hk nk pk sy cap
    obtain ⟨t,ht,uk⟩ := cd_mul w hu hk
    obtain ⟨z,hz,ct⟩ := cd_mul w hc ht
    have full : BFrCap Q e o R n t := by
      intro m x v hm mn mx tm
      obtain ⟨j,hj,bj|mj⟩ := rc_distance w hb hm
      · have kt := be_mono w hk (be_pos w hu nu) (am_one_right w (cd_axis w hk))
          (aq_comm w uk (cd_axis w hk))
        exact bfr_band_more w hk kt cap m x v hm ⟨j,hj,bj⟩ mn mx tm
      exact early t ht (be_mono w hu (be_pos w hk nk) (am_one_right w (cd_axis w hu)) uk)
        m x v hm ⟨j,hj,mj⟩ mx tm
    have out := lift n t z hn ht (aq_live w uk nu nk) ct full
    have kl := be_mono w hk (be_pos w hp np) (am_one_right w (cd_axis w hk))
      (aq_comm w pk (cd_axis w hk))
    obtain ⟨v,_,sk⟩ := cd_mul w hs hk
    have zv := be_mono w hk (show Within Q e o g s from ⟨p,hp,gp⟩)
      (aq_comm w (am_compose w cu uk ct) (cd_axis w hk)) (aq_comm w sk (cd_axis w hk))
    exact bfr_band_more w hz (within_trans w zv (be_mono w hs kl sk sy))
      (fun m x a hm _ => out m x a hm)
  obtain ⟨a,ha,all⟩ := bfr_lower (C:=Good) w hp drop move ⟨g,hg,an_swap w gp⟩ top
  refine ⟨a,ha,?_⟩
  intro n k y hn hk nk qy
  obtain ⟨l,_,pk⟩ := cd_mul w hp hk
  exact all n k l y hn hk nk pk (bhc_assoc w pp pk qy)

#print axioms bfr_lower
#print axioms bfr_band_more
#print axioms bfr_tail_upgrade
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
