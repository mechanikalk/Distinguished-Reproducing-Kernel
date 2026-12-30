import BYkWidth
import BYkFirst
import BClZero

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- At n = dp the multiplier m = 2(d²k)+1 is fixed before p.
    Its product with the position t is strictly greater than 2n². -/
theorem byk_gap (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hk : rc_count Q e o k)
    (dd : am_mul Q e o d d a) (ak : am_mul Q e o a k b)
    (bb : IntrinsicSum Q b b c) (cm : IntrinsicSum Q c e m)
    (hp : CountPrime Q e o p) (ht : rc_count Q e o t)
    (dp : am_mul Q e o d p n) (nn : am_mul Q e o n n s)
    (ss : IntrinsicSum Q s s z) (mt : am_mul Q e o m t x)
    (wide : ∀ q u, am_mul Q e o p p q → am_mul Q e o k t u → Within Q e o q u) :
    Smaller Q e o z x := by
  have grp := an_group w
  obtain ⟨q,hq,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨u,hu,kt⟩ := cd_mul w hk ht
  have ha := count_mul w hd hd dd
  have hb := count_mul w ha hk ak
  obtain ⟨l,_,bt⟩ := cd_mul w hb ht
  obtain ⟨v,_,ct⟩ := cd_mul w (count_add w hb hb bb) ht
  have al := aq_comm w (am_compose w (aq_comm w kt (cd_axis w ht))
    (aq_comm w ak (cd_axis w hk)) (aq_comm w bt (cd_axis w ht))) (cd_axis w ha)
  have sl := be_mono w (count_mul w hd hd dd) (wide q u pp kt)
    (aq_quad w dp dp dd pp nn) al
  have ll := ad_right w grp bb bt bt ct
  have vt := ad_right w grp cm ct am_one_left mt
  obtain ⟨j,two⟩ := grp.reversible.toProbeSum.total e e
  obtain ⟨i,hi,zi⟩ := be_mono w (rc_succ (count_one w) two) sl
    ((ri_double w two).mpr ss) ((ri_double w two).mpr ll)
  obtain ⟨r,it⟩ := grp.reversible.toProbeSum.total i t
  have nt : ¬ SameRow Q t o := by
    intro to'
    obtain ⟨g,hg,qg⟩ := wide q u pp kt
    exact aq_live w pp hp.2.1 hp.2.1 (ro_proper w (roc_nonnegative w hq) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl ((am_zero w kt).mpr (.inr to'))).mp qg)).1
  exact ⟨r,count_add w hi ht it,(ro_rise w (roc_nonnegative w hi) ⟨roc_nonnegative w ht,nt⟩ it).2,
    az_rotate w zi it vt⟩

/-- Two small readings of the same complement force agreement at d.
    The two prime terms are t*A and t*B. -/
theorem byk_round (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (ht : rc_count Q e o t)
    (ha : Whole Q e o a) (hb : Whole Q e o b)
    (ta : am_mul Q e o t a i) (tb : am_mul Q e o t b j)
    (ui : IntrinsicSum Q u i x) (uj : IntrinsicSum Q u j y)
    (mx : am_mul Q e o m x l) (my : am_mul Q e o m y r)
    (left : Box Q e o l s) (right : Box Q e o r s)
    (ss : IntrinsicSum Q s s z) (mt : am_mul Q e o m t q)
    (gap : Smaller Q e o z q) : SameRow Q a b := by
  have grp := an_group w
  obtain ⟨g,ag⟩ := grp.reversible.onto a b
  obtain ⟨c,ac,_⟩ := grp.inverse a
  have hg := whole_add w hb (whole_neg w ha ac) (ro_back w (an_swap w ag) ac)
  obtain ⟨v,tg,_⟩ := am_total w (cd_axis w ht) g
  obtain ⟨d,mv,_⟩ := am_total w (cd_axis w hm) v
  have iv := ag_distrib w ag ta tg tb
  have vx := bp_swap w iv (an_swap w uj) (an_swap w ui)
  have small := bq_box_diff w right left (ag_distrib w (an_swap w vx) mv mx my) ss
  have zero := bcl_short w (count_mul w hm ht mt) gap hg (am_compose w mt tg mv) small
  exact (rc_add_zero w zero).mp ag

#print axioms byk_gap
#print axioms byk_round
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
