import BMvMeet
import BMvPair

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- All conclusions use one equation and one depth at a time. The
    exclusion and the saving work at every depth simultaneously. -/
def BMvResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BPgResult Q e o K L ∧ BMvPair Q e o ∧
  (∀ A B p F I G c r b v i u, BOData Q e o G → G e e → CountPrime Q e o p →
    BARead Q e o A B p F c r → BARead Q e o A B p I b v →
    BMvRead Q e o A B p i F G p u →
    (BMvRead Q e o A B p i I G p u ↔ SameRow Q c b)) ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∃ d s t, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ IntrinsicSum Q d e s ∧
      rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BMvGap Q e o A B h d s t ∧
      (∀ i G k r j l n p g H x y z, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        rc_count Q e o k → rc_count Q e o r → am_mul Q e o s k j → am_mul Q e o d r l →
        rc_count Q e o n → ¬ SameRow Q n o →
        (∀ m u, rc_count Q e o m → Smaller Q e o m n →
          BOTotal Q e o G m u → BEBox Q e o k r m u) →
        CountPrime Q e o p → ¬ CountDvd Q e o p t →
        am_mul Q e o p h g → BORepeat Q e o (BUCoeff Q e o A B g) i H →
        BOTotal Q e o G n x → BOTotal Q e o H n y → IntrinsicSum Q y z x →
        BEBox Q e o j l n z) ∧
      (∀ p i C F G g H n u, CountPrime Q e o p → ¬ CountDvd Q e o p h →
        BPySteps Q e o A B h p i C F G → am_mul Q e o p h g →
        BORepeat Q e o (BUCoeff Q e o A B g) i H →
        rc_count Q e o n → ¬ SameRow Q n o →
        (BMvRead Q e o A B p i F G n u ↔ BOTotal Q e o H n u)) ∧
      (BMvMeet Q e o A B h o t ↔ BOFades Q e o (BUCoeff Q e o A B h) o) ∧
      ∀ i, rc_count Q e o i →
        ((BOFades Q e o (BUCoeff Q e o A B h) i ↔ BMvSome Q e o A B h i t) ∧
         (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BMvAll Q e o A B h i)) ∧
        (BMvMeet Q e o A B h i t ↔
          BUIndependent Q e o A B i ∧ BOFades Q e o (BUCoeff Q e o A B h) i)

theorem bmv_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BMvResult Q e o K L := by

  have old := bpg_result w sol ee kc lc
  refine ⟨old,bmv_pair_read w old.1.1.1.1.1.2.1,?_,?_⟩
  · intro A B p F I G c r b v i u data unit hp left right first
    exact ⟨bmv_identify w data unit hp left right first,
      fun cb => (bmv_exchange w left right cb).mp first⟩
  intro A B hA hB h mask nh
  obtain ⟨d,s,t,hd,nd,de,ht,nt,gap⟩ := bmv_gap w hA hB mask nh
  refine ⟨d,s,t,hd,nd,de,ht,nt,gap,?_,?_,?_,?_⟩
  · intro i G k r j l n p g H x y z path hk hr sk dr hn nn earlier hp pt ph right orig obs yz
    exact bmv_change w hA hB mask path hd de gap hk hr sk dr hn nn earlier hp pt ph right orig obs yz
  · intro p i C F G g H n u hp keep steps ph right hn nn
    exact bmv_read w hA hB mask nh hp keep steps ph right hn nn
  · have base := bmv_meet w hA hB mask nh (show rc_count Q e o o from rc_null am_refl) hd de gap ht nt
    exact ⟨fun hit => (base.mp hit).2,fun fades => base.mpr ⟨⟨_,bu_begin am_refl⟩,fades⟩⟩
  intro i hi
  exact ⟨bmv_equiv w hA hB mask nh hi hd de gap ht nt,
    bmv_meet w hA hB mask nh hi hd de gap ht nt⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bmv_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BMvResult Q e o K L ∧ hs_member K L (BMvResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bmv_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BMvResult
#print axioms bmv_result
#print axioms bmv_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
