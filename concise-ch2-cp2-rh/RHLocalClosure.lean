import RHLocalInputs
import RHLocalBoundary
import RHLocalFourWitness
import RHEarlyClosure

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

/-- The original model supplies a positive instance, with a single
    generated state and both readings of its volume. The comparison
    example is audited separately and is not used in this direction. -/
theorem local_model :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      DistinctAxis Q e ∧ rax_solution Q e K L ∧
      hs_member K L (
        (WholeReading Q e ∧ (∀ x y, Q x y ↔ RawRead Q e y x e) ∧
    (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧
    ∃ R S f, ContactTransport Q R S ∧ R f e ∧ Q f f ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ t, Contact.A Q f t → ¬ Origin Q t → ∃ d, Q d e ∧ Q d t) ∧
      ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
        (∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
          (∃ U V, Concise.ContactInput.observe R e U V) ∧
          ∀ U V, Concise.ContactInput.observe R e U V →
            (∀ x y a, K x y a ↔ U x y a) ∧ (∀ x y b, L x y b ↔ V x y b)) ∧
        (∃ o f R T, Origin Q o ∧ hs_perp_motion Q R ∧ R f e ∧ Slide Q f T ∧ T o e ∧
          (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
          (∀ k, ¬ Origin Q k → ∃ u, ¬ Origin Q u ∧ Contact.Agree Q k u o ∧ ¬ Contact.Row Q u o) ∧
          (∀ C : X → Prop, C e →
      (∀ x y, R x y → C x → C y) →
      (∀ H G, Contact.Paired Q H G → ∀ x y, H x y → C x → C y) →
      (∀ x y z, IntrinsicSum Q x y z → C x → C y → C z) → ∀ x, C x)) ∧
        (∃ o f, Origin Q o ∧
        (∀ x y a, K x y a ↔ AreaCompact Q e o f x y a) ∧
        (∀ x y b, L x y b ↔ AreaPartner Q e o f x y b) ∧
        (let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
      (∀ x y a, K x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
      (∀ x y b, L x y b ↔ ∃ z t, RawRead Q e y x z ∧ IntrinsicSum Q z t o ∧
        (S t b e ∨ (S t e o ∧ SameRow Q b o)))))) := by
  obtain ⟨X,Q,e,K,L,pin,s,saved⟩ := early_model
  obtain ⟨_,tests,_⟩ := hs_member_read saved
  have solution : Q e e ∧ ∃ A B, rax_solution Q e A B := ⟨tests.2.1,K,L,s⟩
  obtain ⟨⟨sym,loop,whole,R,_,f,_,tr,fe,ej,jj,quiet,both,_,_,m,fy,ye⟩,turn⟩ :=
    early_solution.mp solution
  obtain ⟨rot,o,T,zero,slide,oe,cover⟩ :=
    early_prepare sym loop whole tr fe ej jj quiet both m fy ye
  exact ⟨X,Q,e,K,L,pin,s,(hs_member_rule s _).mp
    ⟨local_solution.mp solution,local_table_return s,⟨o,f,R,T,zero,rot,fe,slide,oe,both,
      fun _ nk => local_one_misses sym zero rot nk,
      local_generated sym loop zero rot fe whole cover both slide oe turn⟩,
      local_kernels s loop⟩⟩

/-- A closed witness. The geometric hypothesis and the rule for
    recording all its consequences are both read on the same pair. -/
theorem local_inputs_exist :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop), rax_solution Q e K L ∧
      hs_member K L (Concise.ContactInput.datum Q ∧
        ∀ Z : Prop, (Concise.ContactInput.datum Q → Z) → hs_member K L Z) := by
  obtain ⟨X,Q,e,K,L,pin,s,_⟩ := local_model
  exact ⟨X,Q,e,K,L,s,local_named_record (Q := Q) (e := e)
    ((hs_member_rule s _).mp (hs_at_pair s pin))⟩

#print axioms local_model
#print axioms local_inputs_exist
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
