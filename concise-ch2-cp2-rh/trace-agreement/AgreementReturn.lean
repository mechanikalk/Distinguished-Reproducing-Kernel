import RHPolarSelection
import AgreementNext
import RHPrimeFive

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Two actual Gaussian prime norms for the four trace tests. -/
theorem gap_norms (w : rw_marked Q e o f M D P) :
    ∃ i p q n m d, Turn Q e o i ∧ PrimeEquation Q e o i p ∧ PrimeEquation Q e o i q ∧
      NormAt Q e o p n ∧ NormAt Q e o q m ∧ IntrinsicSum Q e e n ∧
      IntrinsicSum Q n n d ∧ IntrinsicSum Q d e m ∧ ¬ SameRow Q n m := by
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨p,n,_,two,pn,atom⟩ := first_atom w hi
  obtain ⟨q,a,m,d,two',_,four,five,qm,prime⟩ := prime_five w hi
  have group := an_group w
  have an := group.single two' two
  have nn := (ag_rows w an an am_refl).mp four
  refine ⟨i,p,q,n,m,d,hi,(prime_iff_atom w hi).mpr atom,prime,pn,qm,two,nn,five,?_⟩
  intro eq
  obtain ⟨b,three⟩ := group.reversible.toProbeSum.total n e
  exact roc_live w (rc_succ (count_one w) two) three
    (group.cancel (az_rotate w nn three five) (group.reversible.toProbeSum.zero group.origin n).2 (am_rev eq))

/-- The same comparison works for every pair of columns in this solution. -/
def AgreementResult (Q : X → X → Prop) (e o : X) : Prop :=
  (∃ i p q n m d, Turn Q e o i ∧ PrimeEquation Q e o i p ∧ PrimeEquation Q e o i q ∧
      NormAt Q e o p n ∧ NormAt Q e o q m ∧ IntrinsicSum Q e e n ∧
      IntrinsicSum Q n n d ∧ IntrinsicSum Q d e m ∧ ¬ SameRow Q n m) ∧
  (∀ {j n u x z h U H V G A B C D : X},
     NormStep Q e o z n U H A B → NormStep Q e o z n V G C D → IntrinsicSum Q V u U →
     IntrinsicSum Q G h H → NormStep Q e o z n u h x j →
     IntrinsicSum Q C x A ∧ IntrinsicSum Q D j B) ∧
  (∀ {u v g U V G A C D R T : X},
     Diagonal Q U V G T → Diagonal Q A C D R → IntrinsicSum Q A u U →
     IntrinsicSum Q C v V → IntrinsicSum Q D g G → (SameRow Q T R ↔ IntrinsicSum Q u g v)) ∧
  (∀ {j k n u v x y z g h : X},
     IntrinsicSum Q u g v → NormStep Q e o z n u h x j → NormStep Q e o z n v g y k →
     (IntrinsicSum Q x k y ↔ am_mul Q e o n g j)) ∧
  (∀ {j k n p q r s u v x y z g h : X},
     IntrinsicSum Q u g v → NormStep Q e o z n u h x j → NormStep Q e o z n v g y k →
     IntrinsicSum Q x k y → NormStep Q e o z n x j p q → NormStep Q e o z n y k r s →
     IntrinsicSum Q p s r) ∧
  (∀ {j k m n p q r s u v x y z g h : X},
     ¬ SameRow Q n m → IntrinsicSum Q u g v → NormStep Q e o z n u h x j →
     NormStep Q e o z n v g y k → IntrinsicSum Q x k y → NormStep Q e o z m x j p q →
     NormStep Q e o z m y k r s → (IntrinsicSum Q p s r ↔ SameRow Q k o)) ∧
  (∀ {a b c d j k m n p q r s u v x y z g h : X},
     ¬ SameRow Q z o → ¬ SameRow Q n m → IntrinsicSum Q u g v →
     NormStep Q e o z n u h x j → NormStep Q e o z n v g y k → IntrinsicSum Q x k y →
     NormStep Q e o z m u h a b → NormStep Q e o z m v g c d → IntrinsicSum Q a d c →
     NormStep Q e o z m x j p q → NormStep Q e o z m y k r s → IntrinsicSum Q p s r →
     SameRow Q u o ∧ SameRow Q h o ∧ SameRow Q v o ∧ SameRow Q g o) ∧
  (∀ {j n u x z h : X},
     SameRow Q u o → SameRow Q h o → NormStep Q e o z n u h x j →
     SameRow Q x o ∧ SameRow Q j o) ∧
  (∀ {a b c d n s t u z g h U H V G A B C D I J K L R T : X},
     Diagonal Q U V G T → Diagonal Q A C D R → SameRow Q T R →
     NormStep Q e o z n U H I J → NormStep Q e o z n V G K L →
     NormStep Q e o z n A B a b → NormStep Q e o z n C D c d → Diagonal Q I K L t →
     Diagonal Q a c d s → IntrinsicSum Q A u U → IntrinsicSum Q B h H →
     IntrinsicSum Q D g G →
     (SameRow Q t s ↔ ∃ r j, am_mul Q e o z u r ∧ IntrinsicSum Q h r j ∧ am_mul Q e o n g j))

/-- At every allowed unit the same selected solution records all the
    constructions and comparisons. Establish the results before recording. -/
theorem agreement_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      AgreementResult Q e o ∧ hs_member K L (AgreementResult Q e o) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have result : AgreementResult Q e o :=
    ⟨gap_norms w,
     gap_transport w,
     gap_trace w,
     gap_next w,
     gap_repeat w,
     gap_change w,
     gap_detect w,
     gap_stays_zero w,
     gap_execute w⟩
  exact ⟨o,_,_,ra_origin w,sol,result,(hs_member_rule sol _).mp result⟩

#print axioms gap_norms
#print axioms AgreementResult
#print axioms agreement_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
