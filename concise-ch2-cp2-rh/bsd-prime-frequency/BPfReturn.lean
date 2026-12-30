import BPfRate
import BPfDepth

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
variable {E₀ : X → Prop}

/-- This is a square-scale characterization of independence. Its
    argument is a count of exceptions read from the signed table.
    The original BSD question tests the signed layer itself. -/
theorem bpf_independent (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e q) (prime : CountPrime Q e o q)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (hr : rc_count Q e o r) :
    BUIndependent Q e o A B i ↔ ∃ C j F R, BCuCorners Q e o A B j C F R ∧
      BOThin Q e o (BPfFew Q e o (BEnMatch Q e o A B q R (BOTotal Q e o G)) r) := by
  constructor
  · rintro ⟨C,chain⟩
    exact ⟨C,(bpf_chain w hA hB mask nh two prime path hr).mp chain⟩
  rintro ⟨C,witness⟩
  exact ⟨C,(bpf_chain w hA hB mask nh two prime path hr).mpr witness⟩

/-- Both readings use the same signed layer at every depth.
    Only the prime coverage equivalence involves independent choices. -/
def BPfResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BEnResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ BPfRate Q e o h G k ∧
        BPfRate Q e o h (BSmSize Q e o G) k ∧ ¬ BOThin Q e o (BSmSize Q e o G)) ∧
      ∀ q r, IntrinsicSum Q e e q → CountPrime Q e o q → rc_count Q e o r →
        (∀ j C F R, BCuCorners Q e o A B j C F R →
          (BOThin Q e o (BPfFew Q e o (BEnMatch Q e o A B q R (BOTotal Q e o G)) r)
            ↔ SameRow Q i j)) ∧
        (BUIndependent Q e o A B i ↔ ∃ C j F R, BCuCorners Q e o A B j C F R ∧
          BOThin Q e o (BPfFew Q e o (BEnMatch Q e o A B q R (BOTotal Q e o G)) r))

theorem bpf_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BPfResult Q e o K L := by
  refine ⟨ben_result w sol ee kc lc,?_⟩
  intro A B hA hB h mask nh i G path
  refine ⟨bpf_rate w hA hB mask nh path,?_⟩
  intro q r two prime hr
  exact ⟨fun _ _ _ _ corners => bpf_depth w hA hB mask nh two prime path corners hr,
    bpf_independent w hA hB mask nh two prime path hr⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bpf_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BPfResult Q e o K L ∧ hs_member K L (BPfResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bpf_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms bpf_independent
#print axioms BPfResult
#print axioms bpf_result
#print axioms bpf_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
