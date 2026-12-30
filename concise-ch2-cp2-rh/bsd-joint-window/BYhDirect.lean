import BYhSample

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

/-- A window always supplies a bounded observation at the same
    depth. Use magnification one at its initial endpoint. -/
theorem byh_first (w : rw_marked Q e o f M D P) (data : BOData Q e o H)
    (good : BYhWindow Q e o H) : BYhSample Q e o H e := by
  intro d hd
  obtain ⟨n,r,hn,nz,dn,nr,all⟩ :=
    good e d o (count_one w) (am_one_live w) hd (rc_null am_refl)
  obtain ⟨u,read⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
  obtain ⟨v,cost⟩ := bo_exists w (bo_sum_data w (bmag_size_data w data)) (rc_null am_refl) hn
  obtain ⟨s,_,nn⟩ := cd_mul w hn hn
  exact ⟨n,u,s,s,hn,nz,dn,read,nn,am_one_left,
    (all n u v s u hn (bo_inside w) ⟨o,rc_null am_refl,nr⟩ read cost nn am_one_left).2⟩

/-- The comparison uses only the signed row and its own magnitudes.
    There is no rank or fading condition in this statement. -/
def BYhCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∀ m b, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o b →
        ∃ p, (SameRow Q p e ∨ IntrinsicSum Q p e o) ∧
          ∀ j H, Smaller Q e o i j → BORepeat Q e o (BUCoeff Q e o A B h) j H →
            BYfRise Q e o H p (BYhHit Q e o G m b)) ∧
      ((∀ p, (SameRow Q p e ∨ IntrinsicSum Q p e o) →
          ∃ j H k, Smaller Q e o i j ∧ BORepeat Q e o (BUCoeff Q e o A B h) j H ∧
            rc_count Q e o k ∧ ∀ d, rc_count Q e o d →
              ∃ n u y s t, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o d n ∧
                BOTotal Q e o H n u ∧ am_mul Q e o p u y ∧ am_mul Q e o n n s ∧
                am_mul Q e o k s t ∧ Within Q e o y t) → BYhWindow Q e o G) ∧
      ∀ j H, Smaller Q e o i j → BORepeat Q e o (BUCoeff Q e o A B h) j H →
        (∀ k, rc_count Q e o k → BYhSample Q e o H k → BYhWindow Q e o G) ∧
        (BYhWindow Q e o H → BYhWindow Q e o G)

theorem byh_core (w : rw_marked Q e o f M D P) : BYhCore Q e o := by
  intro A B h hA hB mask nh i G path
  refine ⟨fun _ _ => byh_orient w hA hB mask nh path,byh_sides w hA hB mask nh path,?_⟩
  intro j H ij other
  have out := (bo_layer w (bu_reading w hA hB mask).1 other).2
  exact ⟨fun _ => byh_sample w hA hB mask nh path ij other,
    fun good => byh_sample w hA hB mask nh path ij other (count_one w) (byh_first w out good)⟩

/-- The locked input. Record the result only after constructing it. -/
theorem byh_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L f, Origin Q o ∧ rax_solution Q e K L ∧
      (BYhCore Q e o) ∧
      hs_member K L (BYhCore Q e o) ∧
      ∃ M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := byh_core w
  exact ⟨o,_,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,w,kc,lc⟩

#print axioms byh_first
#print axioms BYhCore
#print axioms byh_core
#print axioms byh_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
