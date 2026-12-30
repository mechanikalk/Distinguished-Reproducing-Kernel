import RHDefectMinimum
import RHSharedFrame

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


/-- A ball point of squared radius r = 1/H = h - t. The point is
    allowed to move. Neither its orbit nor its comparisons are specified. -/
def EnergyMarker (Q : X → X → Prop) (e o h x t H : X) :=
  rball Q e o x ∧ DefectScale Q e o t H ∧
  ∃ r, ap_value Q e o x x r ∧ IntrinsicSum Q r t h ∧ am_mul Q e o H r e

theorem energy_marker (w : rw_marked Q e o f M D P)
    (ph : ro_positive Q e o h) (hh : IntrinsicSum Q h h e)
    (read : hs_read Q e o true a b c d q t) (scale : DefectScale Q e o t H) :
    ∃ x, EnergyMarker Q e o h x t H := by
  obtain ⟨_,_,_,_,_,_,aa,cc,ac,ca,ij,prod,nz,div,_⟩ := read
  have nt := ro_quot w (ro_product w (compact_square w aa) (compact_square w cc) ij)
    (rr_norm w (hs_adjoint w ac ca) prod) nz
    ((hs_div_exact w (am_closed w ij (hs_axis w cc)) nz).mp div)
  have pos : ro_positive Q e o H := ⟨scale.2.1,scale_live w scale⟩
  obtain ⟨r,_,_,_,hr,_⟩ := am_inverse w (am_star_axis w (ro_self w pos.1)) pos.2
  obtain ⟨x,fixed,sq⟩ := (inverse_positive w pos hr).1
  have xx := norm_pair_axis w (p:=x) (n:=r) ⟨x,fixed,sq⟩
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨b',rt⟩ := total r t
  have bh := ri_half_unique w (defect_half w scale hr (am_one_right w scale.1) rt) hh am_refl
  have rh := (ag_rows w am_refl am_refl bh).mp rt
  obtain ⟨m,th⟩ := total t h
  have mr := an_swap w (az_rotate w rh th hh)
  have neg := (shell_equations (p:=o) (m:=m) w xx).2.mpr mr
  exact ⟨x,(hs_ball w neg).mpr (ro_rise w nt ph th),scale,r,xx,rh,hr⟩

/-- The prime split determines a projection and a ball marker in the
    same construction. At adjoint splits the marker has squared radius h. -/
def SplitMarkers (Q : X → X → Prop) (e o m n h : X) :=
  ∀ u v, Aligned Q e v → am_mul Q e o u v n →
    ∃ p j q t H x, am_star Q e o u p ∧ hs_pair Q e o true v p v p j ∧
      hs_read Q e o true v p e m q t ∧ PolarMinimum Q e o v p e m q t ∧
      hs_div Q e o j n H ∧ EnergyMarker Q e o h x t H ∧
      (ap_value Q e o x x h ↔ am_star Q e o u v)

theorem split_markers (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ph : ro_positive Q e o h) (hh : IntrinsicSum Q h h e)
    (law : DefectMinimum Q e o m n) : SplitMarkers Q e o m n h := by
  intro u v rv uv
  obtain ⟨p,j,q,t,_,_,_,_,_,H,up,pair,read,minimum,_,_,_,_,_,_,div,_,_,scale,adj⟩ :=
    law u v rv uv
  obtain ⟨x,marker⟩ := energy_marker w ph hh read scale
  refine ⟨p,j,q,t,H,x,up,pair,read,minimum,div,marker,Iff.trans ?_ adj⟩
  obtain ⟨_,_,r,xx,rt,_⟩ := marker
  constructor
  · intro hit
    have z := (an_group w).cancel rt
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) r).2 (ap_unique w hit xx)
    exact pin (rw_exact pin (am_null w)) z
  intro z
  cases z
  exact ap_compat w xx am_refl am_refl ((rc_add_zero w am_refl).mp rt)

theorem marker_orbit (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (first : EnergyMarker Q e o h x t H) (second : EnergyMarker Q e o h y s J) :
    (H = J ↔ t = s) ∧
    ((∃ R, TableAction K R ∧ TableAction L R ∧ R x y) ↔ t = s) ∧
    ∀ c, (∃ a b p q, K x x a ∧ L x x b ∧ K y y p ∧ L y y q ∧
      am_mul Q e o c a p ∧ am_mul Q e o c b q) ↔ c = e ∧ t = s := by
  obtain ⟨bx,ft,r,xx,rt,hr⟩ := first
  obtain ⟨_,gs,u,yy,us,ju⟩ := second
  have group := an_group w
  have eq : SameRow Q r u ↔ t = s :=
    ⟨fun ru => pin (rw_exact pin gs.1) (group.cancel ((ag_rows w ru am_refl am_refl).mp rt) us am_refl),
     fun ts => by
       cases ts
       exact group.cancel (an_swap w rt) (an_swap w us) am_refl⟩
  have test : ap_value Q e o y y r ↔ t = s :=
    ⟨fun yr => eq.mp (ap_unique w yr yy),fun ts => ap_compat w yy am_refl am_refl (am_rev (eq.mpr ts))⟩
  obtain ⟨diag,action,all⟩ := shell_orbit (y:=y) w k' l' xx
  refine ⟨?_,action.symm.trans test,?_⟩
  · constructor
    · intro hj
      cases hj
      exact eq.mp ((am_cancel w (scale_live w ft) hr ju).mpr am_refl)
    intro ts
    have nu : ¬ SameRow Q u o := fun z => am_one_live w ((am_zero w ju).mpr (.inr z))
    have hu := am_move w hr am_refl (eq.mpr ts) am_refl
    exact pin (rw_exact pin (ad_axis w ju))
      ((am_cancel w nu (am_reverse w hu) (am_reverse w ju)).mpr am_refl)
  intro c
  constructor
  · rintro ⟨a,b,p,q,ka,lb,kp,lq,ca,cb⟩
    obtain ⟨ce,ap,_⟩ := raw_scale w pin k' l' ka lb kp lq ca cb
    cases ap
    exact ⟨ce,test.mp (diag.mp (.inl ⟨a,ka,kp⟩))⟩
  rintro ⟨ce,ts⟩
  cases ce
  obtain ⟨a,ka,_⟩ := (compact_entries w k').2.2 x
  obtain ⟨b,lb,_⟩ := (partner_entries w l').2.2 x bx
  obtain ⟨sameK,sameL⟩ := all (action.mp (test.mpr ts))
  exact ⟨a,b,a,b,ka,lb,(sameK a).mp ka,(sameL b).mp lb,am_one_left,am_one_left⟩

def MarkerLaws (Q : X → X → Prop) (e o i : X) (K L : X → X → X → Prop) :=
  ∃ p q n j d m h, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ IntrinsicSum Q n i q ∧
    IntrinsicSum Q n n d ∧ IntrinsicSum Q d e j ∧
    PrimeEquation Q e o i p ∧ PrimeEquation Q e o i q ∧
    NormAt Q e o p n ∧ NormAt Q e o q j ∧ IntrinsicSum Q e m o ∧
    ro_positive Q e o h ∧ IntrinsicSum Q h h e ∧
    SplitMarkers Q e o m n h ∧ SplitMarkers Q e o m j h ∧
    ∀ x y t H s J, EnergyMarker Q e o h x t H → EnergyMarker Q e o h y s J →
      (H = J ↔ t = s) ∧
      ((∃ R, TableAction K R ∧ TableAction L R ∧ R x y) ↔ t = s) ∧
      ∀ c, (∃ a b p q, K x x a ∧ L x x b ∧ K y y p ∧ L y y q ∧
        am_mul Q e o c a p ∧ am_mul Q e o c b q) ↔ c = e ∧ t = s

theorem marker_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : MarkerLaws Q e o i K L := by
  obtain ⟨p,q,n,j,d,m,ei,two,ni,four,five,hp,hq,pn,qj,em,first,second,_⟩ := prime_minima w pin hi
  obtain ⟨h,ph,hh,_⟩ := shell_tolerance w (ro_unit w)
  exact ⟨p,q,n,j,d,m,h,ei,two,ni,four,five,hp,hq,pn,qj,em,ph,hh,
    split_markers w pin ph hh first,split_markers w pin ph hh second,
    fun _ _ _ _ _ _ => marker_orbit w pin k' l'⟩

theorem markers_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ MarkerLaws Q e o i K L ∧
      hs_member K L (MarkerLaws Q e o i K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have laws := marker_laws w pin k' l' hi
  exact ⟨e,o,i,K,L,ra_origin w,hi,hs_at_pair sol pin,laws,(hs_member_rule sol _).mp laws⟩

theorem marker_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ MarkerLaws Q e o i K L ∧
      hs_member K L (MarkerLaws Q e o i K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,markers_from_datum h⟩

#print axioms EnergyMarker
#print axioms energy_marker
#print axioms SplitMarkers
#print axioms split_markers
#print axioms marker_orbit
#print axioms MarkerLaws
#print axioms marker_laws
#print axioms markers_from_datum
#print axioms marker_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
