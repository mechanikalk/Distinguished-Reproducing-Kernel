import RHReadingDecide
import RHReadingFailure
import RHContactClosure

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


/-- Add the recovered comparisons, the unit fibre, reversal and
    the two necessary local tests to the recorded solution. -/
theorem raw_record (h : DirectionTests Q e) :
    ∃ K L, rax_solution Q e K L ∧ hs_member K L (
      DirectionTests Q e ∧ ContactTests L e ∧ RepeatResults e K L ∧
      WholeReading Q e ∧ Contact.Return (RawRead Q e) (RawRead Q e) ∧
      (∀ x y, Q x y ↔ RawRead Q e x y e) ∧
      (∀ x y a b, RawRead Q e x y a → RawRead Q e x y b → Contact.Row Q a b) ∧
      (∀ a, Contact.A Q e a → ∃ b, RawRead Q e a e b ∧ RawRead Q e b e a ∧
        ∀ x y, RawRead Q e x y a ↔ RawRead Q e y x b) ∧
      (∃ i, Contact.A Q e i ∧ RawRead Q e e i i ∧ ¬ Contact.Match Q i e e i) ∧
      (∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x)) ∧
      ∃ o, Origin Q o ∧ ∀ x y a, RawRead Q e x y a ↔ ap_value Q e o y x a) := by
  obtain ⟨K,L,s,saved⟩ := contact_record h
  obtain ⟨tests,tab,growth,_⟩ := hs_member_read saved
  obtain ⟨o,_,_,_,_,w⟩ := contact_chart h
  have all := raw_complete h
  have run := h.2.2.1
  exact ⟨K,L,s,(hs_member_rule s _).mp
    ⟨tests,tab,growth,all,((raw_return h.1 h.2.1).mp run).2,
      raw_contact h.1 h.2.1 all,fun _ _ _ _ => raw_unique h.1 h.2.1 run,
      fun _ => raw_involution h.1 h.2.1 run,raw_asymmetry h,fun _ _ => raw_diagonal h,
      o,ra_origin w,raw_pair h.2.1 run w⟩⟩

/-- No proposition input is needed for existence on a constructed
    carrier. The general implication still has the premises above. -/
theorem raw_model :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      DirectionTests Q e ∧ DistinctAxis Q e ∧ rax_solution Q e K L ∧
      hs_member K L (Concise.ContactInput.datum Q ∧ WholeReading Q e ∧
        (∀ x y, Q x y ↔ RawRead Q e x y e) ∧
        (∃ i, Contact.A Q e i ∧ RawRead Q e e i i ∧ ¬ Contact.Match Q i e e i) ∧
        (∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x))) := by
  obtain ⟨X,Q,e,_,_,h,pin,_,old⟩ := contact_model
  obtain ⟨K,L,s,saved⟩ := raw_record h
  obtain ⟨_,_,_,all,_,unit,_,_,flip,diag,_⟩ := hs_member_read saved
  exact ⟨X,Q,e,K,L,h,pin,s,(hs_member_rule s _).mp
    ⟨(hs_member_read old).1,all,unit,flip,diag⟩⟩

#print axioms raw_record
#print axioms raw_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
