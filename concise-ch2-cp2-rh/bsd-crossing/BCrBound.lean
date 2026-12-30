import BCrCost
import BCrStart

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

/-- Subtract all the nonunit spacings from the actual divisor sum.
    A finite prefix may be charged at a constant price c. -/
theorem bcr_bound (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hm : rc_count Q e o m)
    (hr : rc_count Q e o r) (rr : IntrinsicSum Q r r l) (lr : IntrinsicSum Q l r k)
    (hc : rc_count Q e o c) (ha : rc_count Q e o a)
    (cn : ∀ z s t, am_mul Q e o c n z → am_mul Q e o n n s → am_mul Q e o a s t →
      Within Q e o z t)
    (le : IntrinsicSum Q l a d) (de : IntrinsicSum Q d e h)
    (raw : BOScan Q e o G o n u) (pass : BOScan Q e o (BODiv Q e o G) o n v)
    (small : BEBox Q e o m e n v)
    (prev : ∀ q b, rc_count Q e o q → Smaller Q e o q n → BOScan Q e o G o q b →
      BEBox Q e o m k q b ∨ ∀ y, am_mul Q e o m b y → Box Q e o y c) :
    BEBox Q e o m h n u := by
  have hl := count_add w hr hr rr
  have hk := count_add w hl hr lr
  have hd := count_add w hl ha le
  obtain ⟨s,hs,sq⟩ := cd_mul w hn hn
  obtain ⟨x,_,ls⟩ := cd_mul w hl hs
  obtain ⟨z,_,cz⟩ := cd_mul w hc hn
  obtain ⟨y,xz⟩ := (an_group w).reversible.toProbeSum.total x z
  have early : ∀ q b i t j g, rc_count Q e o q → Smaller Q e o q n → BOScan Q e o G o q b →
      am_mul Q e o q q i → am_mul Q e o k i t → IntrinsicSum Q t c j →
      am_mul Q e o m b g → Box Q e o g j := by
    intro q b i t j g hq qn read qq ki tc mb
    rcases prev q b hq qn read with good|init
    · exact be_extent w ⟨c,hc,tc⟩ (be_read w good mb qq ki)
    exact be_extent w ⟨t,count_mul w hk (count_mul w hq hq qq) ki,an_swap w tc⟩ (init g mb)
  obtain ⟨b,t,ub,mb,box⟩ := bcr_cost w data hn nn hm hr rr lr hc sq ls cz xz raw pass early
  obtain ⟨j,_,as'⟩ := cd_mul w ha hs
  obtain ⟨D',_,ds⟩ := cd_mul w hd hs
  have limit := bds_harmonic_add w (bo_inside w) (cn z s j cz sq as') xz
    (ad_right w (an_group w) le ls as' ds)
  exact be_diff w hm (count_one w) hd small ⟨t,s,D',mb,sq,ds,be_extent w limit box⟩ ub
    (an_swap w de)

/-- An eventual bound on the first sum in units of 3r squares. -/
def BCrAfter (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (m r : X) : Prop :=
  ∃ b, rc_count Q e o b ∧ ∀ n u, rc_count Q e o n → ¬ SameRow Q n o →
    Within Q e o b n → BOScan Q e o G o n u → ∀ l k,
      IntrinsicSum Q r r l → IntrinsicSum Q l r k → BEBox Q e o m k n u

/-- Seed the contraction by descent on the endpoint. Only the next
    row has an assumed bound. -/
theorem bcr_begin (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (small : BCrSmall Q e o (BODiv Q e o G)) :
    ∃ c, rc_count Q e o c ∧ ∀ r, rc_count Q e o r → ¬ SameRow Q r o →
      Within Q e o c r → BCrAfter Q e o G m r := by
  obtain ⟨d,hd,late⟩ := small m hm nm
  obtain ⟨c,hc,early⟩ := bcr_finite w data hm hd
  refine ⟨c,hc,?_⟩
  intro r hr nr cr
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine ⟨o,rc_null am_refl,?_⟩
  intro n x hn nn _ read l k rr lr
  have hl := count_add w hr hr rr
  have hk := count_add w hl hr lr
  refine row_count_descent w (fun i => ∀ u, ¬ SameRow Q i o → BOScan Q e o G o i u →
    BEBox Q e o m k i u) ?_ hn x nn read
  intro i hi ih u ni raw
  obtain ⟨s,hs,sq⟩ := cd_mul w hi hi
  obtain ⟨t,mu,_⟩ := am_total w (cd_axis w hm) u
  obtain ⟨a,ha,id'|di⟩ := rc_distance w hi hd
  · obtain ⟨b,_,ks⟩ := cd_mul w hk hs
    have ck := within_trans w cr ⟨l,hl,an_swap w lr⟩
    have kb := be_mono w hk (be_pos w hs (aq_live w sq ni ni)) (am_one_right w (cd_axis w hk)) ks
    exact ⟨t,s,b,mu,sq,ks,be_extent w (within_trans w ck kb) (early i u t hi ⟨a,ha,id'⟩ raw mu)⟩
  obtain ⟨v,obs⟩ := bo_exists w (bo_repeat_data w data) (rc_null am_refl) hi
  obtain ⟨z,mv,_⟩ := am_total w (cd_axis w hm) v
  obtain ⟨h,le⟩ := (an_group w).reversible.toProbeSum.total l e
  have sub := bds_harmonic_add w (bo_inside w) (be_pos w hr nr) le lr
  refine be_more w hi sub (bcr_bound w data hi ni hm hr rr lr
    (show rc_count Q e o o from rc_null am_refl) (show rc_count Q e o o from rc_null am_refl) ?_ (zero l).2 le raw obs
    ⟨z,s,s,mv,sq,am_one_left,late i v z s hi ni ⟨a,ha,di⟩ obs mv sq⟩ ?_)
  · intro y p b oy _ ob
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans ((am_zero w oy).mpr (.inl am_refl)) (am_rev ((am_zero w ob).mpr (.inl am_refl))))⟩
  intro q b hq qi prev
  rcases hs_row_cases w q o with qo|nq
  · exact .inr (fun _ mb => bo_box w (am_rev ((am_zero w mb).mpr (.inr (bk_empty w qo prev))))
      (be_self w (rc_null am_refl)))
  exact .inl (ih q hq qi b nq prev)

#print axioms bcr_bound
#print axioms BCrAfter
#print axioms bcr_begin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
