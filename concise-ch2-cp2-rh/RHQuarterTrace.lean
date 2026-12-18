import RHQuarterLaws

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

variable {g h A G : X}

/-- The two mixed entries contribute n+m even after shifting both
    diagonal entries by z. In particular the determinant is the exact
    trace of the two-step transfer, for every shared scalar z. -/
theorem quarter_shift (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rn : Aligned Q e n) (rm : Aligned Q e m) (rz : Aligned Q e z)
    (na : IntrinsicSum Q n e a) (mg : IntrinsicSum Q m e g)
    (ns : IntrinsicSum Q n m s) (bc : am_mul Q e o b c s)
    (az : IntrinsicSum Q a z A) (gz : IntrinsicSum Q g z G) :
    PairTrace Q e o n m z t ↔ Area Q e o A c b G t := by
  have add := (an_group w).reversible.toProbeSum.total
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have forward : ∀ u, PairTrace Q e o n m z u → Area Q e o A c b G u := by
    rintro u ⟨x,y,k,d,l,nx,my,xy,ez,kz,ld⟩
    have xa := raq_medial w na (zero z).2 nx (zero e).2 az
    have yg := raq_medial w mg (zero z).2 my (zero e).2 gz
    obtain ⟨p,kp⟩ := add k e
    obtain ⟨q,xq⟩ := add x y
    obtain ⟨v,zz⟩ := add z z
    have sq := raq_medial w nx my ns zz xq
    have pv := raq_medial w kz ez kp zz ld
    obtain ⟨r,ag,_⟩ := am_total w (an_sum_axis w (ad_axis w xy) am_unit xa) G
    have qp := quarter_minor w xa yg xy xq kp ag
    exact ⟨r,s,ag,bc,az_rotate w sq (an_swap w pv) qp⟩
  refine ⟨forward t,?_⟩
  intro det
  obtain ⟨u,ru,single⟩ := trace_total w pin rn rm rz
  exact (single t).mpr (pin (rw_exact pin ru)
    (area_unique w det (forward u ((single u).mpr rfl))))

/-- A single Gram matrix realizes the two-step trace polynomial
    simultaneously at every shift. -/
def QuarterTraceLaws (Q : X → X → Prop) (e o i : X) :=
  ∀ n m, ro_positive Q e o n → ro_positive Q e o m →
    ∃ d h j a c b g, ro_positive Q e o d ∧ am_mul Q e o d d n ∧
      ro_positive Q e o h ∧ am_mul Q e o h h m ∧
      QuarterGram Q e o i d h j a c b g ∧
      IntrinsicSum Q n e a ∧ IntrinsicSum Q m e g ∧ am_star Q e o c b ∧
      ∀ z, Aligned Q e z →
        ∃ A G, IntrinsicSum Q a z A ∧ IntrinsicSum Q g z G ∧
          ∀ t, PairTrace Q e o n m z t ↔ Area Q e o A c b G t

theorem quarter_trace_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) : QuarterTraceLaws Q e o i := by
  intro n m pn pm
  obtain ⟨d,pd,dd,dn⟩ := quarter_root w pin pn
  obtain ⟨h,ph,hh,hm⟩ := quarter_root w pin pm
  obtain ⟨j,a,c,b,g,s,_,_,gram,na,mg,_,cb,cs,ns,_⟩ := quarter_gram w hi dd hh dn hm
  have bc := aq_comm w cs (am_star_axis w (am_star_rev w cb))
  refine ⟨d,h,j,a,c,b,g,pd,dn,ph,hm,gram,na,mg,cb,?_⟩
  intro z rz
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨A,az⟩ := add a z
  obtain ⟨G,gz⟩ := add g z
  exact ⟨A,G,az,gz,fun _ => quarter_shift w pin (am_closed w dn (am_star_axis w dd))
    (am_closed w hm (am_star_axis w hh)) rz na mg ns bc az gz⟩

#print axioms quarter_shift
#print axioms QuarterTraceLaws
#print axioms quarter_trace_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
