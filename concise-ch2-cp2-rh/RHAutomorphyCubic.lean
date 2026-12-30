import RHAutomorphyWeight
import RHChartReturn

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
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- Raw factors are cubed. On positive diagonal normalization only the
    cubes of the unit phases remain. -/
def CubicCovariance (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (x y u v i j : X) :=
  ∃ p q I J A B, EndpointPhase Q e o i p ∧ EndpointPhase Q e o j q ∧
    hs_cube Q e o i I ∧ hs_cube Q e o j J ∧ hs_cube Q e o p A ∧ hs_cube Q e o q B ∧
    CarriesEntry Q e o K K x y u v I J ∧
    CarriesEntry Q e o (Amplitude Q e o K) (Amplitude Q e o K) x y u v A B

/-- Agreement on the chart suffices for the normalized entries, since the
    two diagonal roots and the mixed entry stay on the same chart. -/
theorem cubic_amplitudes {U : X → Prop}
    (eq : ∀ i j, U i → U j → ∀ z, K i j z ↔ L i j z) (bx : U x) (by' : U y) :
    Amplitude Q e o K x y z ↔ Amplitude Q e o L x y z := by
  constructor
  · rintro ⟨p,q,t,d,⟨m,xm,pp,sq⟩,⟨n,yn,pq,ss⟩,prod,hd,zt⟩
    exact ⟨p,q,t,d,⟨m,(eq x x bx bx m).mp xm,pp,sq⟩,⟨n,(eq y y by' by' n).mp yn,pq,ss⟩,
      prod,(eq x y bx by' d).mp hd,zt⟩
  rintro ⟨p,q,t,d,⟨m,xm,pp,sq⟩,⟨n,yn,pq,ss⟩,prod,hd,zt⟩
  exact ⟨p,q,t,d,⟨m,(eq x x bx bx m).mpr xm,pp,sq⟩,⟨n,(eq y y by' by' n).mpr yn,pq,ss⟩,
    prod,(eq x y bx by' d).mpr hd,zt⟩

theorem compact_base_weight (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e b) (three : IntrinsicSum Q b e c) :
    K x y z ↔ WeightAt Q e o (fun i j => hs_pair Q e o true e i e j) c x y z :=
  (weight_faces (L:=ac_partner Q e o) w k' (fun _ _ _ => Iff.rfl) two three x y z).1

/-- On the open ball the reciprocal of the cube is the cube of a genuine
    inverse, including for mixed pairs of distinct points. -/
theorem partner_inverse_weight (w : rw_marked Q e o f M D P)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e b) (three : IntrinsicSum Q b e c)
    (bx : rball Q e o x) (by' : rball Q e o y) :
    L x y z ↔ WeightAt Q e o (InverseEntry Q e o) c x y z := by
  have count := rc_succ (rc_succ (count_one w) two) three
  have raw := (weight_faces (K:=ac_compact Q e o) w (fun _ _ _ => Iff.rfl) l' two three x y z).2
  refine raw.trans ⟨?_,?_⟩
  · rintro ⟨n,⟨d,h,dn⟩,inv⟩
    have nd : ¬ SameRow Q d o := fun zero => rball_avoid w bx by'
      ((hs_boundary w).mp ((hs_zero w h).mp zero))
    obtain ⟨r,rr,_,_,dr,_⟩ := am_inverse w (hs_axis w h) nd
    obtain ⟨s,_,rs,_⟩ := rpow_total w rr count
    have ns := (rpow_product w dr dn rs).mp (rpow_unit w count)
    have sz := ac_recip_unique w (.inr ns) inv am_refl
    exact ⟨r,⟨d,h,dr⟩,rpow_move w rs am_refl am_refl sz⟩
  rintro ⟨r,⟨d,h,dr⟩,rz⟩
  obtain ⟨n,_,dn,_⟩ := rpow_total w (hs_axis w h) count
  exact ⟨n,⟨d,h,dn⟩,.inr ((rpow_product w dr dn rz).mp (rpow_unit w count))⟩

theorem endpoint_cubic {U : X → Prop} (w : rw_marked Q e o f M D P)
    (bx : U x) (by' : U y) (bu : U u) (bv : U v)
    (two : IntrinsicSum Q e e b) (three : IntrinsicSum Q b e c)
    (eq : ∀ i j, U i → U j → ∀ z, K i j z ↔ WeightAt Q e o L c i j z)
    (h : EndpointWeights Q e o L L x y u v i j) : CubicCovariance Q e o K x y u v i j := by
  obtain ⟨p,q,pi,pj,_,all⟩ := h
  obtain ⟨I,J,A,B,ik,jk,pk,qk,raw,normalized⟩ :=
    all c (rc_succ (rc_succ (count_one w) two) three)
  obtain ⟨_,ps,_⟩ := pi.1
  obtain ⟨_,qs,_⟩ := pj.1
  obtain ⟨_,_,rp⟩ := pi.2
  obtain ⟨_,_,sq⟩ := pj.2
  have hp := am_star_axis w ps
  have hq := am_star_axis w qs
  refine ⟨p,q,I,J,A,B,pi,pj,(weight_three w two three (am_closed w rp hp)).mp ik,
    (weight_three w two three (am_closed w sq hq)).mp jk,
    (weight_three w two three hp).mp pk,(weight_three w two three hq).mp qk,?_,?_⟩
  · intro r hr
    obtain ⟨a,ha,scale⟩ := raw r ((eq u v bu bv r).mp hr)
    exact ⟨a,(eq x y bx by' a).mpr ha,scale⟩
  intro r hr
  obtain ⟨a,ha,scale⟩ := normalized r ((cubic_amplitudes eq bu bv).mp hr)
  exact ⟨a,(cubic_amplitudes eq bx by').mpr ha,scale⟩

theorem compact_cubic (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (h : EndpointWeights Q e o (fun i j => hs_pair Q e o true e i e j)
      (fun i j => hs_pair Q e o true e i e j) x y u v i j) :
    CubicCovariance Q e o K x y u v i j := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,two⟩ := add e e
  obtain ⟨c,three⟩ := add b e
  exact endpoint_cubic (U:=fun _ => True) w True.intro True.intro True.intro True.intro
    two three (fun _ _ _ _ _ => compact_base_weight w k' two three) h

/-- Reciprocal entries reverse the transport direction. The original
    endpoint factors can therefore be used without a second inversion. -/
theorem partner_cubic (w : rw_marked Q e o f M D P)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (bx : rball Q e o x) (by' : rball Q e o y) (bu : rball Q e o u) (bv : rball Q e o v)
    (h : EndpointWeights Q e o (InverseEntry Q e o) (InverseEntry Q e o) u v x y i j) :
    CubicCovariance Q e o L u v x y i j := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,two⟩ := add e e
  obtain ⟨c,three⟩ := add b e
  exact endpoint_cubic (U:=rball Q e o) w bu bv bx by' two three
    (fun _ _ r s _ => partner_inverse_weight w l' two three r s) h

#print axioms CubicCovariance
#print axioms cubic_amplitudes
#print axioms compact_base_weight
#print axioms partner_inverse_weight
#print axioms endpoint_cubic
#print axioms compact_cubic
#print axioms partner_cubic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
