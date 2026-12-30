import BPzLayer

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

/-- On each original row and every nonzero fixed slice, use the same
    two depths. At positive depth every independent pick supplies the
    comparison on both disjoint extensions of every compatible slice. -/
def BPzResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BSrResult Q e o K L ∧
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → ∀ j, IntrinsicSum Q i e j →
    BPzAt Q e o (BUCoeff Q e o A B h) G i j ∧
    (∀ d t a, rc_count Q e o d → ¬ SameRow Q d o → G d a → ¬ SameRow Q a o →
      rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o d t →
      BPzAt Q e o (BUCoeff Q e o A B h) (BSlSlice Q e o d t G) i j) ∧
    (¬ SameRow Q i o → ∀ C H, BVPick Q e o A B i C H →
      BVOutside Q e o (BPzMark Q e o A B h i j H G))

theorem bpz_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BPzResult Q e o K L := by
  refine ⟨bsr_result w sol ee kc lc,?_⟩
  intro A B h hA hB mask nh i G path j ij
  have src := (bu_reading w hA hB mask).1
  obtain ⟨hi,data⟩ := bo_layer w src path
  refine ⟨bpz_at w data (bfs_thin w src path) (bfs_thin w src (bo_more path ij)),?_,?_⟩
  · intro d t a hd nd da na ht nt dt
    exact bpz_slice w ij (bsl_active w hA hB mask path hd nd da na) ht nt dt
  intro ni C H pick
  obtain ⟨l,hl,li⟩ := (rc_cases hi).resolve_left ni
  obtain ⟨chain,list,_⟩ := bv_forget w pick
  have more := (bu_advance w hl li).mp ⟨C,chain⟩
  exact bv_map (bcn_marks w hA hB mask nh path ni more list)
    (fun _ _ mark => bpz_mark w ij mark)

/-- The locked input. Record the result only after constructing it. -/
theorem bpz_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BPzResult Q e o K L ∧ hs_member K L (BPzResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bpz_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BPzResult
#print axioms bpz_result
#print axioms bpz_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
