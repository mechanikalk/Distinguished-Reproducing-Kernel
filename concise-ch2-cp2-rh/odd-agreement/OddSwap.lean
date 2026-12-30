import OddTail
import RHInterior

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {g h U H V G A B C D I J K L R T W Y Z : X}

variable {f' f'' : X}

/-- Retain the flux from RHFirstColumn.first_column. This also identifies
    the shape needed to test the next step. -/
theorem odd_flux (w : rw_marked Q e o f M D₀ P)
    (one : NormStep Q e o z a e e u h) (two : NormStep Q e o z b u h x j)
    (three : NormStep Q e o z c x j y k) (four : NormStep Q e o z d y k p f')
    (rev : NormStep Q e o z c u h v g) (next : NormStep Q e o z b v g t l)
    (last : NormStep Q e o z d t l q f'')
    (delta : IntrinsicSum Q b m c) (dm : am_mul Q e o d m s)
    (zm : am_mul Q e o z m r) (gap : IntrinsicSum Q a n d) (rn : am_mul Q e o r n i) :
    ∃ w' J, IntrinsicSum Q q w' p ∧ IntrinsicSum Q f'' J f' ∧ SwapShape Q e o z w' J s i := by
  obtain ⟨_,_,ze,eh,ae,au⟩ := one
  have ez := (ag_rows w am_refl (am_congr w ze (am_one_right w (ad_axis w ze))
    am_refl am_refl) am_refl).mp eh
  have ah := (ag_rows w (am_congr w ae (am_one_right w (ad_axis w ae))
    am_refl am_refl) am_refl am_refl).mp au
  obtain ⟨_,_,_,_,bu,_⟩ := id two
  obtain ⟨_,_,_,_,cx,_⟩ := id three
  have rm := az_diff_axis w (ad_axis w bu) (ad_axis w cx) delta
  have rz := ad_axis w zm
  obtain ⟨H,mh,_⟩ := am_total w rm h
  obtain ⟨U,mu,_⟩ := am_total w rm u
  obtain ⟨Z,zmh,_⟩ := am_total w rz H
  obtain ⟨_,zmu,_⟩ := am_total w rz U
  obtain ⟨_,dmh,_⟩ := am_total w (ad_axis w dm) H
  obtain ⟨tr,ka⟩ := order_defect w two three rev next delta mh mu zmu
  obtain ⟨J,uj,flux,w',hj,qw⟩ := defect_next w four last tr ka zmh dmh
  -- Since u = a+h, the second-coordinate change cancels r*a.
  obtain ⟨_,ra,_⟩ := am_total w (ad_axis w rn) a
  have sum := ag_distrib w ah ra (am_compose w zm mh zmh) (am_compose w zm mu zmu)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ja := az_difference w uj (zero Z).2 (an_swap w sum)
  -- Expand d*m*h as s + r*d and use r*a + i = r*d.
  obtain ⟨_,zs,_⟩ := am_total w rz s
  have rs := am_closed w dm rm
  have rd := am_compose w zm (aq_comm w dm rm) zs
  have jd := az_rotate w ja (ag_distrib w gap ra rn rd) (zero i).1
  have sd := ag_distrib w ez (am_one_right w rs) (aq_comm w zs rs) (am_compose w dm mh dmh)
  exact ⟨w',J,qw,flux,az_rotate w sd (an_swap w jd) hj,_,zs,jd⟩

/-- Two orders b,c,d and c,b,d, starting at the same column. -/
def SwapLeg (Q : X → X → Prop) (e o z b c d u h p j q k : X) : Prop :=
  ∃ x l y m v g t i,
    NormStep Q e o z b u h x l ∧ NormStep Q e o z c x l y m ∧ NormStep Q e o z d y m p j ∧
    NormStep Q e o z c u h v g ∧ NormStep Q e o z b v g t i ∧ NormStep Q e o z d t i q k

theorem odd_leg (w : rw_marked Q e o f M D₀ P)
    (rz : Aligned Q e z) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (u h : X) : ∃ p j q k, SwapLeg Q e o z b c d u h p j q k := by
  obtain ⟨x,l,one⟩ := norm_step_total w rz rb u h
  obtain ⟨y,m,two⟩ := norm_step_total w rz rc x l
  obtain ⟨p,j,three⟩ := norm_step_total w rz rd y m
  obtain ⟨v,g,four⟩ := norm_step_total w rz rc u h
  obtain ⟨t,i,five⟩ := norm_step_total w rz rb v g
  obtain ⟨q,k,six⟩ := norm_step_total w rz rd t i
  exact ⟨p,j,q,k,x,l,y,m,v,g,t,i,one,two,three,four,five,six⟩

/-- On the second column the flux gap vanishes and the amplitude gap
    is d times the difference between c and b. -/
theorem odd_second (w : rw_marked Q e o f M D₀ P)
    (pair : SwapLeg Q e o z b c d e e p j q k)
    (delta : IntrinsicSum Q b m c) (dm : am_mul Q e o d m v)
    (zm : am_mul Q e o z m r) :
    IntrinsicSum Q q v p ∧ IntrinsicSum Q k o j := by
  obtain ⟨_,_,_,_,_,_,_,_,one,two,three,rev,five,six⟩ := pair
  obtain ⟨_,_,_,_,be,_⟩ := id one
  obtain ⟨_,_,_,_,ce,_⟩ := id rev
  have me := am_one_right w (az_diff_axis w (ad_axis w be) (ad_axis w ce) delta)
  obtain ⟨tr,ka⟩ := order_defect w one two rev five delta me me zm
  obtain ⟨_,same,flux,_,amp,qp⟩ := defect_next w three six tr ka zm dm
  have group := an_group w
  have zero := group.cancel same (group.reversible.toProbeSum.zero group.origin r).2 am_refl
  exact ⟨(ag_rows w am_refl (am_rev ((rc_add_zero w zero).mp amp)) am_refl).mp qp,
    (ag_rows w am_refl zero am_refl).mp flux⟩

/-- Realized swap differences in precisely the RHColumns basis. -/
def SwapStart (Q : X → X → Prop) (e o z a b c d u h v : X) : Prop :=
  ∃ x j U H A B V G C D,
    NormStep Q e o z a e e x j ∧ NormStep Q e o z a o e e e ∧
    SwapLeg Q e o z b c d x j U H A B ∧ SwapLeg Q e o z b c d e e V G C D ∧
    IntrinsicSum Q A u U ∧ IntrinsicSum Q B h H ∧ IntrinsicSum Q C v V ∧ IntrinsicSum Q D o G

/-- A nondegenerate swap has nonzero initial gap at any nonzero shift.
    Both columns are supplied, even before any condition on the tail. -/
theorem odd_start (w : rw_marked Q e o f M D₀ P)
    (rz : Aligned Q e z) (nz : ¬ SameRow Q z o)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (ad : ¬ SameRow Q a d) (bc : ¬ SameRow Q b c) :
    ∃ u h v t, SwapStart Q e o z a b c d u h v ∧
      SwapShape Q e o z u h v t ∧ ¬ SameRow Q t o := by
  have group := an_group w
  obtain ⟨m,bm⟩ := group.reversible.onto b c
  obtain ⟨n,an⟩ := group.reversible.onto a d
  have mm : ¬ SameRow Q m o := fun mo => bc ((rc_add_zero w mo).mp bm)
  have nn : ¬ SameRow Q n o := fun no => ad ((rc_add_zero w no).mp an)
  obtain ⟨v,dm,_⟩ := am_total w rd m
  obtain ⟨r,zm,_⟩ := am_total w rz m
  obtain ⟨t,rn,_⟩ := am_total w (am_closed w zm (az_diff_axis w rb rc bm)) n
  have nr : ¬ SameRow Q r o := fun ro => ((am_zero w zm).mp ro).elim nz mm
  have nt : ¬ SameRow Q t o := fun to' => ((am_zero w rn).mp to').elim nr nn
  obtain ⟨x,j,one⟩ := norm_step_total w rz ra e e
  obtain ⟨U,H,A,B,legs⟩ := odd_leg w rz rb rc rd x j
  obtain ⟨V,G,C,D,other⟩ := odd_leg w rz rb rc rd e e
  obtain ⟨_,_,_,_,_,_,_,_,two,three,four,rev,five,six⟩ := id legs
  obtain ⟨u,h,du,dh,shape⟩ := odd_flux w one two three four rev five six bm dm zm an rn
  obtain ⟨dv,dg⟩ := odd_second w other bm dm zm
  exact ⟨u,h,v,t,⟨x,j,U,H,A,B,V,G,C,D,one,second_start w rz ra,legs,other,du,dh,dv,dg⟩,shape,nt⟩

/-- The shape is necessary for every realization, not only a chosen
    set of representatives for the columns. -/
theorem odd_shape (w : rw_marked Q e o f M D₀ P)
    (rz : Aligned Q e z) (nz : ¬ SameRow Q z o)
    (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (ad : ¬ SameRow Q a d) (bc : ¬ SameRow Q b c)
    (start : SwapStart Q e o z a b c d u h v) :
    ∃ t, SwapShape Q e o z u h v t ∧ ¬ SameRow Q t o := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,one,_,legs,other,du,dh,dv,_⟩ := start
  have group := an_group w
  obtain ⟨m,bm⟩ := group.reversible.onto b c
  obtain ⟨n,an⟩ := group.reversible.onto a d
  have mm : ¬ SameRow Q m o := fun mo => bc ((rc_add_zero w mo).mp bm)
  have nn : ¬ SameRow Q n o := fun no => ad ((rc_add_zero w no).mp an)
  obtain ⟨_,dm,_⟩ := am_total w rd m
  obtain ⟨r,zm,_⟩ := am_total w rz m
  obtain ⟨t,rn,_⟩ := am_total w (am_closed w zm (az_diff_axis w rb rc bm)) n
  have nr : ¬ SameRow Q r o := fun ro => ((am_zero w zm).mp ro).elim nz mm
  have nt : ¬ SameRow Q t o := fun to' => ((am_zero w rn).mp to').elim nr nn
  obtain ⟨_,_,_,_,_,_,_,_,two,three,four,rev,five,six⟩ := legs
  obtain ⟨_,_,du',dh',vu,_,zv,ht⟩ := odd_flux w one two three four rev five six bm dm zm an rn
  have vv := group.cancel (odd_second w other bm dm zm).1 dv am_refl
  exact ⟨t,⟨(ag_rows w vv am_refl (group.cancel du' du am_refl)).mp vu,
    _,am_move w zv am_refl vv am_refl,(ag_rows w (group.cancel dh' dh am_refl) am_refl am_refl).mp ht⟩,nt⟩

/-- Require every odd continuation for every reading of the same swap. -/
def OddComparison (Q : X → X → Prop) (e o z a b c d n : X) : Prop :=
  ∀ u h v, SwapStart Q e o z a b c d u h v → OddTies Q e o z n u h v

theorem odd_comparison (w : rw_marked Q e o f M D₀ P)
    (rz : Aligned Q e z) (nz : ¬ SameRow Q z o)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (ad : ¬ SameRow Q a d) (bc : ¬ SameRow Q b c)
    (rn : Aligned Q e n) (ez : IntrinsicSum Q e z l) :
    OddComparison Q e o z a b c d n ↔ IntrinsicSum Q n l o := by
  constructor
  · intro every
    obtain ⟨_,_,_,_,start,shape,live⟩ := odd_start w rz nz ra rb rc rd ad bc
    exact (odd_criterion w rn ez shape live).mp (every _ _ _ start)
  · intro root u h v start
    obtain ⟨_,shape,live⟩ := odd_shape w rz nz rb rc rd ad bc start
    exact (odd_criterion w rn ez shape live).mpr root

#print axioms odd_flux
#print axioms SwapLeg
#print axioms odd_leg
#print axioms odd_second
#print axioms SwapStart
#print axioms odd_start
#print axioms odd_shape
#print axioms OddComparison
#print axioms odd_comparison
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
