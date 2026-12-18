import RHCurvatureLaws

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

/-- The inverse columns are now obtained by comparing Ricci readings.
    A determinant taken on these columns returns the compact table. -/
def RicciCompact (Q : X → X → Prop) (e o f x y : X) :=
  PlaneDet Q e o f (RicciBack Q e o f true x y)

def RicciPartner (Q : X → X → Prop) (e o f x y a : X) :=
  ∃ b, PlaneDet Q e o f (RicciBack Q e o f false x y) b ∧ ac_recip Q e o b a

theorem ricci_area (w : rw_marked Q e o f M D P) :
    PlaneDet Q e o f (RicciBack Q e o f sign x y) a ↔
      PlaneDet Q e o f (ChartBack Q e o sign x y) a := by
  constructor
  · rintro ⟨p,q,h,g,pq⟩
    exact ⟨p,q,(ricci_back w).mp h,(ricci_back w).mp g,pq⟩
  rintro ⟨p,q,h,g,pq⟩
  exact ⟨p,q,(ricci_back w).mpr h,(ricci_back w).mpr g,pq⟩

theorem ricci_tables (w : rw_marked Q e o f M D P) :
    Agree (RicciCompact Q e o f) (ac_compact Q e o) ∧
    Agree (RicciPartner Q e o f) (ac_partner Q e o) := by
  obtain ⟨k',l'⟩ := area_agreement w
  refine ⟨fun _ _ _ => (ricci_area w).trans (k' _ _ _),?_⟩
  intro x y a
  refine Iff.trans ?_ (l' x y a)
  constructor
  · rintro ⟨b,h,t⟩
    exact ⟨b,(ricci_area w).mp h,t⟩
  rintro ⟨b,h,t⟩
  exact ⟨b,(ricci_area w).mpr h,t⟩

/-- At the frame of any given shared solution, both tables can
    be recovered from the curvature comparisons alone. -/
theorem ricci_reconstruct (h : hs_shared Q e K L) :
    ∃ o f, Origin Q o ∧ Agree K (RicciCompact Q e o f) ∧ Agree L (RicciPartner Q e o f) ∧
    CurvatureLaws Q e o f ∧ hs_member K L (CurvatureLaws Q e o f ∧ ChartLaws Q e o f K L) := by
  obtain ⟨s,pin⟩ := hs_shared_recover h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨rk,rl⟩ := ricci_tables w
  have laws := curvature_laws w pin
  exact ⟨o,f,ra_origin w,fun x y a => (k' x y a).trans (rk x y a).symm,
    fun x y a => (l' x y a).trans (rl x y a).symm,laws,
    (hs_member_rule s _).mp ⟨laws,chart_laws w pin k' l'⟩⟩

def CurvatureReturn (Q : X → X → Prop) :=
  ∃ e o f, Origin Q o ∧ hs_member (RicciCompact Q e o f) (RicciPartner Q e o f)
    (hs_shared Q e (RicciCompact Q e o f) (RicciPartner Q e o f) ∧
     CurvatureLaws Q e o f ∧ ChartLaws Q e o f (RicciCompact Q e o f) (RicciPartner Q e o f))

theorem curvature_from_datum (h : Concise.ContactInput.datum Q) : CurvatureReturn Q := by
  obtain ⟨e,⟨o,f,M,D,P,w⟩,pin⟩ := rw_comparison.mp (op_prior.mpr h)
  obtain ⟨k',l'⟩ := ricci_tables w
  have sol : rax_solution Q e (RicciCompact Q e o f) (RicciPartner Q e o f) :=
    rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
  exact ⟨e,o,f,ra_origin w,(hs_member_rule sol _).mp
    ⟨hs_at_pair sol pin,curvature_laws w pin,chart_laws w pin k' l'⟩⟩

theorem curvature_return_iff : Concise.ContactInput.datum Q ↔ CurvatureReturn Q := by
  refine ⟨curvature_from_datum,?_⟩
  rintro ⟨e,_,_,_,stored⟩
  exact hs_exact_criterion.mpr ⟨e,_,_,hs_shared_recover (hs_member_read stored).1⟩

/-- Store the two directions and the recovery of every shared pair.
    This starts with the datum and uses no independently chosen tables. -/
theorem curvature_closure (h : Concise.ContactInput.datum Q) :
    ∃ e o f, Origin Q o ∧ hs_shared Q e (RicciCompact Q e o f) (RicciPartner Q e o f) ∧
      CurvatureLaws Q e o f ∧ hs_member (RicciCompact Q e o f) (RicciPartner Q e o f)
        (Concise.ContactInput.datum Q ∧ CurvatureReturn Q ∧
          (Concise.ContactInput.datum Q ↔ CurvatureReturn Q) ∧
          ∀ i K L, hs_shared Q i K L → ∃ z j, Origin Q z ∧ Agree K (RicciCompact Q i z j) ∧
            Agree L (RicciPartner Q i z j) ∧ CurvatureLaws Q i z j ∧
            hs_member K L (CurvatureLaws Q i z j ∧ ChartLaws Q i z j K L)) := by
  have ret := curvature_from_datum h
  obtain ⟨e,o,f,ho,stored⟩ := ret
  obtain ⟨shared,laws,_⟩ := hs_member_read stored
  have sol := (hs_shared_recover shared).1
  exact ⟨e,o,f,ho,shared,laws,(hs_member_rule sol _).mp
    ⟨h,⟨e,o,f,ho,stored⟩,curvature_return_iff,fun _ _ _ => ricci_reconstruct⟩⟩

theorem curvature_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧ CurvatureReturn Q ∧
    ∃ e o f, Origin Q o ∧ hs_shared Q e (RicciCompact Q e o f) (RicciPartner Q e o f) ∧
      CurvatureLaws Q e o f ∧ hs_member (RicciCompact Q e o f) (RicciPartner Q e o f)
        (Concise.ContactInput.datum Q ∧ CurvatureReturn Q ∧
          (Concise.ContactInput.datum Q ↔ CurvatureReturn Q) ∧
          ∀ i K L, hs_shared Q i K L → ∃ z j, Origin Q z ∧ Agree K (RicciCompact Q i z j) ∧
            Agree L (RicciPartner Q i z j) ∧ CurvatureLaws Q i z j ∧
            hs_member K L (CurvatureLaws Q i z j ∧ ChartLaws Q i z j K L)) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,curvature_from_datum h,curvature_closure h⟩

#print axioms RicciCompact
#print axioms RicciPartner
#print axioms ricci_area
#print axioms ricci_tables
#print axioms ricci_reconstruct
#print axioms CurvatureReturn
#print axioms curvature_from_datum
#print axioms curvature_return_iff
#print axioms curvature_closure
#print axioms curvature_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
