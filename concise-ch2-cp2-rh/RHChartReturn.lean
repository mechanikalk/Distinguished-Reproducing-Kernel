import RHRadialDensity
import RHAxisHeightReturn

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

theorem height_frame_iff :
    AxisHeight K e ↔ rw_at (Links K) e ∧ ∃ g a, Six K e g a := by
  refine ⟨fun h => ⟨(axis_height_unit.mp h).1,h.2⟩,?_⟩
  rintro ⟨row,_,_,six⟩
  have run := joint_height_iff.mp six
  exact axis_height_single.mpr (height_source_select row run.source (run.source.height_iff.mpr run))

theorem response_domain (w : rw_marked Q e o f M D P) (sign : Bool) (x y u : X) :
    (∃ v, FirstResponse Q e o sign x y u v ∧
      ∀ z, FirstResponse Q e o sign x y u z → SameRow Q v z) ↔
      ¬ hs_pair Q e o sign e x e y o := by
  refine Iff.trans ?_ (metric_domain w sign x y u)
  constructor
  · rintro ⟨v,h,only⟩
    exact ⟨v,(response_iff w).mp h,fun _ g => only _ ((response_iff w).mpr g)⟩
  rintro ⟨v,h,only⟩
  exact ⟨v,(response_iff w).mpr h,fun _ g => only _ ((response_iff w).mp g)⟩

def ChartLaws (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) :=
  AreaSelection Q e o f ∧ Agree K (AreaCompact Q e o f) ∧ Agree L (AreaPartner Q e o f) ∧
  Tower Q e o (fun i j => hs_pair Q e o true e i e j) ∧ Tower Q e o (InverseEntry Q e o) ∧
  (∀ x y, (∃ q t u, hs_read Q e o true e x e y q t ∧
      Amplitude Q e o (fun i j => hs_pair Q e o true e i e j) x y u ∧ NormAt Q e o u t) ∧
    (rball Q e o x → rball Q e o y →
      ∃ q t u v n, hs_read Q e o false e x e y q t ∧
        Amplitude Q e o (fun i j => hs_pair Q e o false e i e j) x y u ∧ NormAt Q e o u t ∧
        Amplitude Q e o (InverseEntry Q e o) x y v ∧ am_mul Q e o u v e ∧
        NormAt Q e o v n ∧ am_mul Q e o t n e)) ∧
  (∀ x, (∃ u m a, K x x a ∧ Amplitude Q e o K x o u ∧ NormAt Q e o u m ∧
      PlaneDet Q e o f (FirstResponse Q e o true x x) m ∧ am_mul Q e o a m e) ∧
    (rball Q e o x → ∃ v n b, L x x b ∧ Amplitude Q e o L x o v ∧ NormAt Q e o v n ∧
      PlaneDet Q e o f (FirstResponse Q e o false x x) b ∧ am_mul Q e o b n e)) ∧
  ∀ sign x y,
    (∀ u, (∃ v, FirstResponse Q e o sign x y u v ∧
      ∀ z, FirstResponse Q e o sign x y u z → SameRow Q v z) ↔ ¬ hs_pair Q e o sign e x e y o) ∧
    (∀ c, PlaneDet Q e o f (ChartBack Q e o sign x y) c → ∀ m,
      PlaneDet Q e o f (FirstResponse Q e o sign x y) m ↔ am_mul Q e o c m e) ∧
    ∀ d, hs_pair Q e o sign e x e y d → ro_positive Q e o d →
      ∃ m, PlaneDet Q e o f (FirstResponse Q e o sign x y) m ∧ ro_positive Q e o m ∧
        ∀ c, PlaneDet Q e o f (ChartBack Q e o sign x y) c → am_mul Q e o c m e

theorem chart_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : ChartLaws Q e o f K L := by
  obtain ⟨ak,al⟩ := area_agreement w
  refine ⟨area_selection w pin,fun i j a => (k' i j a).trans (ak i j a).symm,
    fun i j a => (l' i j a).trans (al i j a).symm,
    tower_laws w pin (fun _ _ _ _ => hs_unique w),
    tower_laws w pin (fun _ _ _ _ => inverse_entry_single w),
    tower_bases w pin,radial_density w pin k' l',?_⟩
  intro sign x y
  refine ⟨response_domain w sign x y,fun _ back _ => (response_det w).trans (metric_inverse_area w back),?_⟩
  intro d base pd
  obtain ⟨m,det,pm,all⟩ := metric_density w base pd
  exact ⟨m,(response_det w).mpr det,pm,all⟩

theorem chart_from_height (h : AxisHeight K e) :
    ∃ o f, Origin (Links K) o ∧ ChartLaws (Links K) e o f K (hs_mate K) ∧
      hs_member K (hs_mate K) (ChartLaws (Links K) e o f K (hs_mate K)) := by
  obtain ⟨sol,pin⟩ := hs_shared_recover (hs_ongoing_iff.mp (axis_height_single.mp h)).1
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have laws := chart_laws w pin k' l'
  exact ⟨o,f,ra_origin w,laws,(hs_member_rule sol _).mp laws⟩

theorem chart_return_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f, Origin Q o ∧ hs_shared Q e (AreaCompact Q e o f) (AreaPartner Q e o f) ∧
      ChartLaws Q e o f (AreaCompact Q e o f) (AreaPartner Q e o f) ∧
      hs_member (AreaCompact Q e o f) (AreaPartner Q e o f)
        (ChartLaws Q e o f (AreaCompact Q e o f) (AreaPartner Q e o f) ∧
         (Concise.ContactInput.datum Q ↔ HeightPresentation Q)) := by
  obtain ⟨e,⟨o,f,M,D,P,w⟩,pin⟩ := rw_comparison.mp (op_prior.mpr h)
  obtain ⟨k',l'⟩ := area_agreement w
  have sol : rax_solution Q e (AreaCompact Q e o f) (AreaPartner Q e o f) :=
    rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
  have laws := chart_laws w pin k' l'
  exact ⟨e,o,f,ra_origin w,hs_at_pair sol pin,laws,(hs_member_rule sol _).mp
    ⟨laws,height_presentation_iff⟩⟩

theorem chart_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f, Origin Q o ∧ hs_shared Q e (AreaCompact Q e o f) (AreaPartner Q e o f) ∧
      ChartLaws Q e o f (AreaCompact Q e o f) (AreaPartner Q e o f) ∧
      hs_member (AreaCompact Q e o f) (AreaPartner Q e o f)
        (ChartLaws Q e o f (AreaCompact Q e o f) (AreaPartner Q e o f) ∧
         (Concise.ContactInput.datum Q ↔ HeightPresentation Q)) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,chart_return_from_datum h⟩

#print axioms height_frame_iff
#print axioms response_domain
#print axioms ChartLaws
#print axioms chart_laws
#print axioms chart_from_height
#print axioms chart_return_from_datum
#print axioms chart_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
