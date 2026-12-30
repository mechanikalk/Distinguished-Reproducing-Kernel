import BXyBlock
import BXyLevel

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- For any prescribed level, either every sufficiently late
    cleared scan reaches it, or the original signed row actually
    exceeds the specified bound past the requested cutoff. -/
theorem bxy_level (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hk : rc_count Q e o k) (hN : rc_count Q e o N) (hJ : rc_count Q e o J) :
    BXyLevel Q e o (BNpOnly Q e o (BSpRough Q e o t (BUCoeff Q e o A B h))) k ∨
      BXqSpike Q e o (BUCoeff Q e o A B h) N J := by
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have data := bnp_only w (bsp_rough_data w (bu_reading w hA hB mask).1 ht nt)
  exact bxy_late w data (rc_succ (count_one w) two) (ri_two_live w two)
    (fun _ => bxy_block w hA hB mask nh two hN hJ ht nt) hk

/-- A single eventual square bound suffices at every level,
    even after any finite exclusion. -/
theorem bxy_mass (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (hN : rc_count Q e o N)
    (bound : BEAfter Q e o (BUCoeff Q e o A B h) e N)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t (BUCoeff Q e o A B h))) := by
  intro k hk
  obtain ⟨J,hJ,high⟩ := bound
  refine (bxy_level w hA hB mask nh ht nt hk hN hJ).resolve_right ?_
  rintro ⟨n,x,r,v,hn,nn,jn,read,sq,kr,bad⟩
  exact bad (be_read w (high n x hn nn jn read) am_one_left sq kr)

def BXyCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
      (∀ k N J, rc_count Q e o k → rc_count Q e o N → rc_count Q e o J →
        BXyLevel Q e o (BNpOnly Q e o (BSpRough Q e o t (BUCoeff Q e o A B h))) k ∨
          BXqSpike Q e o (BUCoeff Q e o A B h) N J) ∧
      ∀ N, rc_count Q e o N → BEAfter Q e o (BUCoeff Q e o A B h) e N →
        BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t (BUCoeff Q e o A B h)))

theorem bxy_core (w : rw_marked Q e o f M D P) : BXyCore Q e o := by
  intro A B h hA hB mask nh t ht nt
  exact ⟨fun _ _ _ => bxy_level w hA hB mask nh ht nt,
    fun _ hN bound => bxy_mass w hA hB mask nh hN bound ht nt⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bxy_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      (BXyCore Q e o) ∧
      hs_member K L (BXyCore Q e o) ∧
      ∃ f M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bxy_core w
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,_,w,kc,lc⟩

#print axioms bxy_level
#print axioms bxy_mass
#print axioms BXyCore
#print axioms bxy_core
#print axioms bxy_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
