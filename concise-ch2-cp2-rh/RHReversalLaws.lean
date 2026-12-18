import RHMirrorReading
import RHMirrorLaws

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
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

/-- Both outcomes in the same frame with the same first two entries. -/
theorem mirror_examples (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    MirrorReading Q e o f e e e o ∧
      ∃ i q, Turn Q e o i ∧ MirrorReading Q e o f e e i q ∧ q ≠ o := by
  obtain ⟨i,hi⟩ := turn_exists w
  have ne := am_one_live w
  obtain ⟨_,p,_,_,ep,_,_,ee,np,_⟩ := (mirror_laws w pin k' l').2 i e hi am_unit ne
  have eq : p = i := pin (rw_exact pin (turn_axis w hi)) (am_congr w ep am_one_left am_refl am_refl)
  subst p
  obtain ⟨r,one⟩ := mirror_exists w am_unit ne am_unit am_unit
  obtain ⟨q,two⟩ := mirror_exists w am_unit ne am_unit (turn_axis w hi)
  have zr := (mirror_exact w pin k' l' ne one).1.mpr ⟨ee,ee⟩
  cases zr
  exact ⟨one,_,q,hi,two,fun z => np (((mirror_exact w pin k' l' ne two).1.mp z).2)⟩

def ReversalLaws (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) :=
  (∀ sign, hs_reversal Q e o sign (hs_mirror Q e o f)) ∧
  hs_rigid Q e o (hs_mirror Q e o f) (am_star Q e o) ∧
  (∀ A : X × X, Aligned Q e A.1 → ∃ B, hs_mirror Q e o f A B ∧ hs_mirror Q e o f B A ∧
    ∀ C, hs_mirror Q e o f B C → SameRow Q A.1 C.1 ∧ SameRow Q A.2 C.2) ∧
  (∀ sign r s, Aligned Q e r → (GramCross Q e o sign (r,e) (e,e) (e,o) (o,e) s ↔ s = r)) ∧
  (∀ sign R, hs_reversal Q e o sign R →
    ∀ A B C D U V W Z r s, R A U → R B V → R C W → R D Z → am_star Q e o r s →
      (GramCross Q e o sign A B C D r ↔ GramCross Q e o sign U V W Z s)) ∧
  (∀ a b c, Aligned Q e a → ¬ SameRow Q a o → Aligned Q e b → Aligned Q e c →
    (∃ q, MirrorReading Q e o f a b c q) ∧
    ∀ q, MirrorReading Q e o f a b c q → (q = o ↔ SymmetricRead Q K L b a ∧ SymmetricRead Q K L c a)) ∧
  (∀ l a b c i j k q r, ¬ SameRow Q l o → hp_smul Q e o l (a,b,c) (i,j,k) →
    MirrorReading Q e o f a b c q → MirrorReading Q e o f i j k r → q = r) ∧
  MirrorReading Q e o f e e e o ∧ ∃ i q, Turn Q e o i ∧ MirrorReading Q e o f e e i q ∧ q ≠ o

theorem reversal_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : ReversalLaws Q e o f K L := by
  have all : hs_defined Q e (hs_mirror Q e o f) := fun A => hs_mirror_total w (A:=A)
  exact ⟨fun sign => hs_mirror_law w sign,hs_reversing_rigid w (hs_mirror_law w true) all,
    fun _ => gram_mirror w true,fun sign _ _ => gram_chart w pin sign,
    fun _ _ law _ _ _ _ _ _ _ _ _ _ => gram_reverse w law,
    fun _ _ _ ra na rb rc => ⟨mirror_exists w ra na rb rc,
      fun _ h => (mirror_exact w pin k' l' na h).1⟩,
    fun _ _ _ _ _ _ _ _ _ => mirror_value w pin,mirror_examples w pin k' l'⟩

theorem reversal_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f K L, Origin Q o ∧ hs_shared Q e K L ∧ ReversalLaws Q e o f K L ∧
      hs_member K L (ReversalLaws Q e o f K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have law := reversal_laws w pin k' l'
  exact ⟨e,o,f,K,L,ra_origin w,hs_at_pair sol pin,law,(hs_member_rule sol _).mp law⟩

theorem reversal_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f K L, Origin Q o ∧ hs_shared Q e K L ∧ ReversalLaws Q e o f K L ∧
      hs_member K L (ReversalLaws Q e o f K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,reversal_from_datum h⟩

#print axioms mirror_examples
#print axioms ReversalLaws
#print axioms reversal_laws
#print axioms reversal_from_datum
#print axioms reversal_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
