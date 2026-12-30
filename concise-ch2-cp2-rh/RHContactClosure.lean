import RHContactArithmetic
import RHRepeatClosure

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
variable {H G A B U V R S N T : X → X → Prop}


/-- Return to the older literal condition on either presentation.
    The name condition is needed only on the scalar direction. -/
theorem contact_literal :
    Concise.ContactInput.datum Q ↔ ∃ e L, ContactTests L e ∧ DistinctAxis (Links L) e ∧
      (Equivalent Q (Links (RecoverFirst L)) ∨ Equivalent Q (Links L)) := by
  constructor
  · intro h
    obtain ⟨i,U,V,s,pin⟩ := hs_exact_criterion.mp h
    have tests := contact_tests s
    have names : DistinctAxis (Links V) i := (hs_exact_decode s pin (Links V) (.inr (fun _ _ => Iff.rfl))).2.1
    have first := (calibration_one s (.inr rfl)).1
    have again := hs_replace_tables s first (fun _ _ _ => Iff.rfl)
    exact ⟨i,V,tests,names,(hs_input_faces again).mp again⟩
  rintro ⟨_,_,test,pin,side⟩
  exact (hs_exact_decode (contact_from_tests test) pin Q side).2.2

/-- Starting only with the relational tests, reconstruct the
    observations and record the tests and their recovery rules.
    The observation family allows the two degrees to vary independently. -/
theorem contact_record (h : DirectionTests Q e) :
    ∃ K L, rax_solution Q e K L ∧ hs_member K L (
      DirectionTests Q e ∧ ContactTests L e ∧ RepeatResults e K L ∧
      (DirectionTests Q e ↔ Q e e ∧ ∃ U V, rax_solution Q e U V) ∧
      ((∃ R U, rax_solution R e U L) ↔ ContactTests L e) ∧
      (∃ R f M y, hs_perp_motion Q R ∧ R f e ∧ ContactForward Q f M ∧ M f y ∧ Q y e ∧
        ∀ a x z, ByStep Q e M a x z ↔ IntrinsicSum Q a x z) ∧
      (∀ o, Origin Q o → ∀ a x z, am_mul Q e o a x z ↔
        (Origin Q a ∧ Origin Q z) ∨ ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x z) ∧
      (∀ U V, Concise.ContactInput.observe Q e U V ↔
        (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z)) ∧
      ∃ o b c, Origin Q o ∧ IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
        (∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
          SameRow Q i c ∧ SameRow Q j c) ∧
        ∃ f R n, hs_perp_motion Q R ∧ R n f ∧ R f e ∧
          ∀ W : X → X → X → Prop, ProbeSum Q W → ∀ z, W e n z → Origin Q z) := by
  obtain ⟨loop,K,L,s⟩ := contact_direction_iff.mp h
  obtain ⟨o,b,c,zero,ee,be,_,unique,deg,_⟩ := hs_exact_equations s
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨R,rot,_⟩ := hs_perp_exists w
  obtain ⟨f,fe⟩ := rot.1.right e
  obtain ⟨n,nf⟩ := rot.1.right f
  have joint := contact_joint w loop rot fe
  have cover := hs_frame_cover w rot fe
  have inputs := h
  obtain ⟨sym,_,run,_,A,B,d,j,tr,de,ej,jj,quiet,_,⟨M,y,m,dy,ye⟩,_⟩ := inputs
  have off : ¬ ∀ u, Contact.A Q e u := fun all => quiet d e de e (all d) loop
  have perp := contact_perp sym loop off run tr ej jj quiet
  exact ⟨K,L,s,(hs_member_rule s _).mp
    ⟨contact_directions s loop,contact_tests s,hs_member_read (repeat_record s),
      contact_direction_iff,contact_criterion,
      ⟨A,d,M,y,perp,de,m,dy,ye,contact_add h perp de m dy ye⟩,
      fun _ z => contact_multiply h z,
      unique,o,b,c,zero,ee,be,deg,f,R,n,rot,nf,fe,
      fun _ probe _ => contact_opposite w.1 loop zero rot fe nf joint h.2.2.1 cover probe⟩⟩

/-- A closed instance of both criteria. The construction supplies
    the relational tests and the separate condition on names. -/
theorem contact_model :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      DirectionTests Q e ∧ DistinctAxis Q e ∧ rax_solution Q e K L ∧
      hs_member K L (Concise.ContactInput.datum Q ∧ DirectionTests Q e ∧
        ContactTests L e ∧ RepeatResults e K L ∧
        (Concise.ContactInput.datum Q ↔ ∃ i V, ContactTests V i ∧ DistinctAxis (Links V) i ∧
          (Equivalent Q (Links (RecoverFirst V)) ∨ Equivalent Q (Links V)))) := by
  obtain ⟨X,_,_,_,_,h,_⟩ := hs_response_exists
  obtain ⟨e,U,V,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨pos,names,datum⟩ := hs_exact_decode s pin (Links V) (.inr (fun _ _ => Iff.rfl))
  have raw := contact_directions pos (hs_face_order s).2
  obtain ⟨K,L,sol,saved⟩ := contact_record raw
  obtain ⟨rules,tests,growth,_⟩ := hs_member_read saved
  exact ⟨X,Links V,e,K,L,raw,names,sol,(hs_member_rule sol _).mp
    ⟨datum,rules,tests,growth,contact_literal⟩⟩

#print axioms contact_literal
#print axioms contact_record
#print axioms contact_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
