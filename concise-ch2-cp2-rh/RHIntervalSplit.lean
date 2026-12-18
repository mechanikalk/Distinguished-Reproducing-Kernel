import RHIntervalBound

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

variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Compute both distances, including when one is zero. Multiplication
    by r=|u| clears both denominators at once. -/
theorem interval_measure (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (pr : ro_positive Q e o r)
    (dd : am_mul Q e o d d n) (rr : am_mul Q e o r r i)
    (nu : NormAt Q e o u i) (uv : am_mul Q e o u v n) (rv : Aligned Q e v)
    (sum : IntrinsicSum Q u v s) (db : IntrinsicSum Q d d b)
    (sm : IntrinsicSum Q i n a) (br : am_mul Q e o b r c) (lc : am_mul Q e o l c a) :
    IntervalReading Q e o n s l := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  have rd := ad_axis w dd
  have rb := ad_axis w br
  have ru := ad_axis w uv
  have rs := an_sum_axis w ru rv sum
  obtain ⟨q,dq,_⟩ := group.inverse d
  have rq := az_diff_axis w rd (am_null w) dq
  obtain ⟨_,qd,_⟩ := am_total w rq d
  obtain ⟨_,qq',_⟩ := am_total w rq q
  have qq := am_move w qq' am_refl am_refl (an_unique w
    (ag_distrib w dq qd qq' (am_zero_right w rq))
    (an_swap w (ag_distrib w dq dd (aq_comm w qd rd) (am_zero_right w rd))))
  obtain ⟨p,rp,qp,_⟩ := ah_sum w rq rq
  have pb := raq_neg_add w (an_swap w dq) (an_swap w dq) qp db
  obtain ⟨A,ra,sa,_⟩ := ah_sum w rs rb
  obtain ⟨B,rB,sB,_⟩ := ah_sum w rs rp
  obtain ⟨x,rx,ux,_⟩ := ah_sum w ru rd
  obtain ⟨y,ry,uy,_⟩ := ah_sum w ru rq
  obtain ⟨j,nx⟩ := scalar_norm w rx
  obtain ⟨k,ny⟩ := scalar_norm w ry
  obtain ⟨_,ua,xx⟩ := interval_translate w uv dd sum db sa ux
  obtain ⟨_,ub,yy⟩ := interval_translate w uv qq sum qp sB uy
  obtain ⟨h,ha,hr⟩ := interval_distance w ra pr nu rr nx ua xx
  obtain ⟨g,gb,gr⟩ := interval_distance w rB pr nu rr ny ub yy
  obtain ⟨m,rm,bm,_⟩ := ah_sum w rb rb
  obtain ⟨w₁,mr,_⟩ := am_total w rm r
  obtain ⟨_,lm,_⟩ := am_total w (ad_axis w lc) m
  obtain ⟨_,prod,_⟩ := am_total w (ad_axis w lc) w₁
  have dbl := ag_distrib w (ad_right w group bm br br mr) lc lc prod
  have jk := interval_parallelogram w nu ⟨d,ro_self w pd.1,dd⟩ ux
    (an_swap w (defect_assoc w uy (an_swap w dq) (zero u).2)) nx ny sm dbl
  obtain ⟨t,hg⟩ := total h g
  obtain ⟨_,rt,_⟩ := am_total w (ad_axis w rr) t
  have tr := aq_comm w rt (an_sum_axis w (ad_axis w hr) (ad_axis w gr) hg)
  have eq := group.single jk (ad_right w group hg hr gr tr)
  have lr := am_compose w lm mr prod
  have lt := (am_cancel w pr.2 (aq_comm w lr (ad_axis w rr)) rt).mpr eq
  exact ⟨d,b,m,A,B,h,g,t,pd,dd,db,bm,sa,
    an_swap w (defect_assoc w sB pb (zero s).2),ha,gb,hg,am_move w lm am_refl am_refl lt⟩

/-- The formula l (2 d r) = |u|²+n, where r=|u| and d²=n,
    with its nonnegative excess and equality condition. -/
def IntervalResult (Q : X → X → Prop) (e o n u v s l : X) :=
  IntrinsicSum Q u v s ∧ IntervalReading Q e o n s l ∧
  (∀ t, IntervalReading Q e o n s t → t = l) ∧
  (∃ d r i b c a, ro_positive Q e o d ∧ am_mul Q e o d d n ∧
    ro_positive Q e o r ∧ NormAt Q e o u i ∧ am_mul Q e o r r i ∧
    IntrinsicSum Q d d b ∧ am_mul Q e o b r c ∧
    IntrinsicSum Q i n a ∧ am_mul Q e o l c a) ∧
  (∃ g, IntrinsicSum Q e g l ∧ ro_real_square Q e o g) ∧
  (l = e ↔ am_star Q e o u v)

theorem interval_from_split (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pn : ro_positive Q e o n) (rv : Aligned Q e v) (uv : am_mul Q e o u v n) :
    ∃ s l, IntervalResult Q e o n u v s l := by
  have ru := ad_axis w uv
  have un := fun z => pn.2 ((am_zero w uv).mpr (.inl z))
  obtain ⟨s,_,sum,_⟩ := ah_sum w ru rv
  obtain ⟨i,nu⟩ := scalar_norm w ru
  obtain ⟨r,_,pr,rr,_⟩ := normalize w pin ru un nu
  obtain ⟨t,tt,sq⟩ := pn.1
  obtain ⟨d,_,pd,dd,_⟩ := normalize w pin (ad_axis w sq)
    (fun z => pn.2 ((am_zero w sq).mpr (.inl z))) ⟨t,tt,sq⟩
  obtain ⟨b,db⟩ := (an_group w).reversible.toProbeSum.total d d
  obtain ⟨a,sm⟩ := (an_group w).reversible.toProbeSum.total i n
  obtain ⟨c,l,br,lc,gap,unit⟩ := interval_ratio w pin pd pr dd rr db sm
  have read := interval_measure w pd pr dd rr nu uv rv sum db sm br lc
  exact ⟨s,l,sum,read,fun _ h => interval_unique w pin h read,
    ⟨d,r,i,b,c,a,pd,dd,pr,nu,rr,db,br,sm,lc⟩,gap,
    unit.trans (interval_radius w pd pr dd rr nu uv)⟩

#print axioms interval_measure
#print axioms IntervalResult
#print axioms interval_from_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
