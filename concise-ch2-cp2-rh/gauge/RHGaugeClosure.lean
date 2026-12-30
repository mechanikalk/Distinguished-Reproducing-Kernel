import RHPolarClosure
import RHGaugeHomReturn
import RHGaugeMomentLaws
import RHGaugeMomentLinear
import RHGaugeHamilton
import RHGaugeLaws
import RHShearClosure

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
variable {A B C E F G H I J N T U V W Y Z : X × X}
variable {R S : (X × X) → (X × X) → Prop}

/-- A conclusion on a single frame, with the original observation
    predicate on arbitrary rivals. No geometry is added to the input. -/
def GaugeGeometry (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) :=
  (∀ U V, Concise.ContactInput.observe Q e U V ↔
    (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z)) ∧
  PolarGeometry Q e o f K L ∧ GaugeHomLaws Q e o K L ∧
  (∀ x y, (∃ R, hs_defined Q e R ∧ hs_preserves Q e o true R ∧ ChartPart Q e o R x y) ∧
    (rball Q e o x → (rball Q e o y ↔
      ∃ R, hs_defined Q e R ∧ hs_preserves Q e o false R ∧ ChartPart Q e o R x y))) ∧
  (∀ R x y u v i j, hs_preserves Q e o true R →
    ChartLift Q e o R x u i → ChartLift Q e o R y v j → CubicCovariance Q e o K x y u v i j) ∧
  (∀ R x y u v i j, hs_preserves Q e o false R →
    ChartLift Q e o R x u i → ChartLift Q e o R y v j → rball Q e o x → rball Q e o y →
    CubicCovariance Q e o L u v x y i j) ∧
  GaugeLaws Q e o ∧
  (∀ sign A, hs_defined Q e A → (∀ U V, A U V → Aligned Q e V.1) →
    GaugeSkew Q e o sign A → GaugeMomentLinear Q e o A) ∧
  GaugeMomentLaws Q e o f K L ∧ GaugeHamiltonLaws Q e o

theorem gauge_geometry (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    ∃ o f, Origin Q o ∧ GaugeGeometry Q e o f K L := by
  obtain ⟨_,_,_,_,_,_,_,only,_⟩ := hs_exact_equations s
  obtain ⟨o,f,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  refine ⟨o,f,ra_origin w,only,?_,gauge_hom_laws w k l,signed_orbit w,
    fun _ _ _ _ _ _ _ law one two => (chart_compact w pin k law one two).2,
    fun _ _ _ _ _ _ _ law one two x y => (chart_partner w pin l law one two x y).2,
    gauge_laws w pin,fun _ _ all out sk => gauge_moment_linear w all out sk,
    gauge_moment_laws w pin k l,gauge_hamilton_laws w⟩
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ef := (ap_coordinates w (zero e).2 (am_zero_left (x:=f)) am_unit).2
  have ff := (ap_coordinates w (zero f).1 am_one_left (am_null w)).2
  have contrast := polar_contrast_laws w pin k l
  refine ⟨ef,ff,packet_geometry w pin k l,polar_angular_laws w pin,
    ?_,contrast,fun _ _ _ _ _ _ base h => polar_radial w base h,polar_limit w,
    polar_ball w contrast l,polar_closing w,polar_connection_laws w pin,polar_phase_laws w pin⟩
  intro i r p hi sr
  have cube := polar_factor_iff (p:=p) w (am_star_axis w sr)
  exact ⟨(polar_dilation w pin hi sr).trans cube.symm,cube⟩

theorem gauge_response (h : Concise.ContactInput.datum Q) :
    ∃ e o f K L, rax_solution Q e K L ∧ DistinctAxis Q e ∧ Origin Q o ∧
      hs_member K L (GaugeGeometry Q e o f K L) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,blank,laws⟩ := gauge_geometry s pin
  exact ⟨e,o,f,K,L,s,pin,blank,(hs_member_rule s _).mp laws⟩

/-- Retain the solution in the reverse implication. -/
theorem gauge_closure :
    Concise.ContactInput.datum Q ↔
    ∃ e o f K L, rax_solution Q e K L ∧ DistinctAxis Q e ∧ Origin Q o ∧
      hs_member K L (GaugeGeometry Q e o f K L) := by
  refine ⟨gauge_response,?_⟩
  rintro ⟨e,_,_,K,L,s,pin,_⟩
  exact hs_exact_criterion.mpr ⟨e,K,L,s,pin⟩

theorem gauge_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop),
      Concise.ContactInput.datum Q ∧ rax_solution Q e K L ∧ DistinctAxis Q e ∧ Origin Q o ∧
      hs_member K L (GaugeGeometry Q e o f K L) ∧ GaugeGeometry Q e o f K L := by
  obtain ⟨X,Q,h⟩ := hs_direct_datum
  obtain ⟨e,o,f,K,L,s,pin,zero,member⟩ := gauge_closure.mp h
  exact ⟨X,Q,e,o,f,K,L,h,s,pin,zero,member,hs_member_read member⟩

#print axioms GaugeGeometry
#print axioms gauge_geometry
#print axioms gauge_response
#print axioms gauge_closure
#print axioms gauge_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
