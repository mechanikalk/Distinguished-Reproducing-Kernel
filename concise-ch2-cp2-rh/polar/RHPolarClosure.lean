import RHPolarAngularLaws
import RHPolarTransfer
import RHPolarBall
import RHPolarConnection
import RHPolarPhaseReturn
import RHPacketClosure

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
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Statements on the two observed tables, with their original common
    unit, one perpendicular unit and a single blank. -/
def PolarGeometry (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) :=
  ap_value Q e o e f o ∧ ap_value Q e o f f e ∧
  PacketGeometry Q e o K L ∧ PolarAngularLaws Q e o f ∧
  (∀ i r p, Turn Q e o i → am_star Q e o r r →
    (PolarDilation Q e o f i r p ↔ PolarFactor Q e o r p) ∧
    (PolarFactor Q e o r p ↔ hs_cube Q e o r p)) ∧
  PolarContrastLaws Q e o f K L ∧
  (∀ sign x d q m c, hs_pair Q e o sign e x e x d →
    PolarContrastAt Q e o f K L sign x d q m c → PolarRadial Q e o f sign x d q m c) ∧
  PolarLimit Q e o ∧ PolarBallRates Q e o f L ∧
  (hs_pair Q e o true o e o e e ∧ ∀ s y z a, hs_cube Q e o s y →
    am_mul Q e o y o z → IntrinsicSum Q a a z → SameRow Q a o) ∧
  PolarConnectionLaws Q e o ∧ PolarPhaseLaws Q e o

/-- The geometric laws hold at every solution with distinguished scalar
    names. No radius, tangent basis, phase, density or turn is supplied. -/
theorem polar_geometry (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    ∃ o f, Origin Q o ∧ PolarGeometry Q e o f K L := by
  obtain ⟨o,f,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ef := (ap_coordinates w (zero e).2 (am_zero_left (x:=f)) am_unit).2
  have ff := (ap_coordinates w (zero f).1 am_one_left (am_null w)).2
  have contrast := polar_contrast_laws w pin k l
  refine ⟨o,f,ra_origin w,ef,ff,packet_geometry w pin k l,polar_angular_laws w pin,
    ?_,contrast,fun _ _ _ _ _ _ base h => polar_radial w base h,polar_limit w,
    polar_ball w contrast l,polar_closing w,polar_connection_laws w pin,polar_phase_laws w pin⟩
  intro i r p hi sr
  have cube := polar_factor_iff (p:=p) w (am_star_axis w sr)
  exact ⟨(polar_dilation w pin hi sr).trans cube.symm,cube⟩

theorem polar_response (h : Concise.ContactInput.datum Q) :
    ∃ e o f K L, rax_solution Q e K L ∧ DistinctAxis Q e ∧ Origin Q o ∧
      hs_member K L (PolarGeometry Q e o f K L) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,blank,laws⟩ := polar_geometry s pin
  exact ⟨e,o,f,K,L,s,pin,blank,(hs_member_rule s _).mp laws⟩

/-- Retain the solution in the reverse implication. -/
theorem polar_closure :
    Concise.ContactInput.datum Q ↔
    ∃ e o f K L, rax_solution Q e K L ∧ DistinctAxis Q e ∧ Origin Q o ∧
      hs_member K L (PolarGeometry Q e o f K L) := by
  refine ⟨polar_response,?_⟩
  rintro ⟨e,_,_,K,L,s,pin,_⟩
  exact hs_exact_criterion.mpr ⟨e,K,L,s,pin⟩

theorem polar_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop),
      Concise.ContactInput.datum Q ∧ rax_solution Q e K L ∧ DistinctAxis Q e ∧ Origin Q o ∧
      hs_member K L (PolarGeometry Q e o f K L) ∧ PolarGeometry Q e o f K L := by
  obtain ⟨X,Q,h⟩ := hs_direct_datum
  obtain ⟨e,o,f,K,L,s,pin,zero,member⟩ := polar_closure.mp h
  exact ⟨X,Q,e,o,f,K,L,h,s,pin,zero,member,hs_member_read member⟩

#print axioms PolarGeometry
#print axioms polar_geometry
#print axioms polar_response
#print axioms polar_closure
#print axioms polar_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
