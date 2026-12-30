import RHBasisAdjacentStep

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- Conjugate the two coefficient steps by the adjacent relation
    at index i. The old common value t is multiplied by s and d. -/
theorem basis_adjacent_next (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hm : rc_count Q e o m) (mn : IntrinsicSum Q m e n)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (jd : IntrinsicSum Q j d n) (nj : IntrinsicSum Q n j p) (ps : IntrinsicSum Q p e s)
    (ri : IntrinsicSum Q r i n)
    (prevHigh : BasisScaled Q e o n i a) (prevLow : BasisScaled Q e o m i b)
    (high : BasisScaled Q e o n j x) (low : BasisScaled Q e o m j y)
    (ra : am_mul Q e o r a t) (pb : am_mul Q e o p b t)
    (dx : am_mul Q e o d x z) : am_mul Q e o s y z := by
  have hn := rc_succ hm mn
  have hj := rc_succ hi ij
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,jk⟩ := add j e
  obtain ⟨l,nl⟩ := add n e
  have jr := an_swap w ((rc_add_step w ij ri).mpr nl)
  have jl := (rc_add_step w nl (an_swap w nj)).mpr ps
  have rd := ad_axis w dx
  have rs := an_sum_axis w (ad_axis w pb) am_unit ps
  obtain ⟨u,prod,_⟩ := am_total w (am_star_axis w (rc_self w hj)) k
  have ru := am_closed w prod (am_star_axis w (rc_self w (rc_succ hj jk)))
  have nu := aq_live w prod (roc_live w hi ij) (roc_live w hj jk)
  obtain ⟨_,sr,_⟩ := am_total w rs r
  obtain ⟨_,dp,_⟩ := am_total w rd p
  obtain ⟨_,st,_⟩ := am_total w rs t
  obtain ⟨_,dt,_⟩ := am_total w rd t
  obtain ⟨_,ux,_⟩ := am_total w ru x
  obtain ⟨_,uy,_⟩ := am_total w ru y
  have right := basis_scaled_step w pin hn hi ij jk nl jr jl (aq_comm w sr (ad_axis w ra))
    prod prevHigh high (am_compose w sr ra st) ux
  have left := basis_scaled_step w pin hm hi ij jk mn jd (an_swap w nj) dp
    prod prevLow low (am_compose w dp pb dt) uy
  exact basis_adjacent_cancel w nu rd rs st dt ux uy right left dx

/-- If m+1=n, then (n−j)R(n,j)=(n+j+1)R(m,j). The equality includes
    j=n, the zero tail and the constant row. -/
theorem basis_adjacent (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hm : rc_count Q e o m) (mn : IntrinsicSum Q m e n) (hj : rc_count Q e o j)
    (jd : IntrinsicSum Q j d n) (nj : IntrinsicSum Q n j p) (ps : IntrinsicSum Q p e s)
    (high : BasisScaled Q e o n j x) (low : BasisScaled Q e o m j y)
    (dx : am_mul Q e o d x z) : am_mul Q e o s y z := by
  have hn := rc_succ hm mn
  have rn := am_star_axis w (rc_self w hn)
  refine rc_induct hj (fun k => ∀ d p s x y z, IntrinsicSum Q k d n →
    IntrinsicSum Q n k p → IntrinsicSum Q p e s →
    BasisScaled Q e o n k x → BasisScaled Q e o m k y →
    am_mul Q e o d x z → am_mul Q e o s y z) ?_ ?_ d p s x y z jd nj ps high low dx
  · intro i io d p s x y z id' ni ps high low dx
    have eq := pin (rw_exact pin (am_null w)) io
    subst i
    have dn := (rc_add_zero w am_refl).mp (an_swap w id')
    have np := (rc_add_zero w am_refl).mp ni
    have ns := (ag_rows w (am_rev np) am_refl am_refl).mp ps
    have xs := basis_scaled_zero w pin hn ns high
    have yn := basis_scaled_zero w pin hm mn low
    subst x
    subst y
    exact aq_comm w (am_move w dx dn am_refl am_refl) (an_sum_axis w rn am_unit ns)
  intro i j hi ih ij d p s x y z jd nj ps high low dx
  obtain ⟨k,nk⟩ := (an_group w).reversible.toProbeSum.total n i
  obtain ⟨r,rr,ri,_⟩ := ah_subtract w rn (am_star_axis w (rc_self w hi))
  obtain ⟨a,first⟩ := basis_scaled_total w pin hn hi
  obtain ⟨b,second⟩ := basis_scaled_total w pin hm hi
  obtain ⟨t,ra,_⟩ := am_total w rr a
  have pb := ih r k p a b t (an_swap w ri) nk ((rc_add_step w ij nk).mp nj) first second ra
  exact basis_adjacent_next w pin hm mn hi ij jd nj ps ri first second high low ra pb dx

#print axioms basis_adjacent_next
#print axioms basis_adjacent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
