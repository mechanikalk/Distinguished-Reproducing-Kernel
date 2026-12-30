import BOpRun
import BOpSample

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

/-- One residue class per scale suffices. At any positive independent
    depth there are classes meeting all the interval constraints, for
    any finite range of positive depths. This does not yet bound the
    starting totals in those classes. -/
def BOpResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BIvResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
  ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
  (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    (BUIndependent Q e o A B i ∨ ∃ j, BUAdvance Q e o A B j) →
    (BOFades Q e o (BUCoeff Q e o A B h) i ↔
      ∀ l, rc_count Q e o l → ¬ SameRow Q l o →
        ∃ a u, rc_count Q e o a ∧ rc_count Q e o u ∧ ¬ SameRow Q u o ∧
        ∃ b, rc_count Q e o b ∧
          ∀ x v y s, rc_count Q e o x → ¬ SameRow Q x o → Within Q e o b x →
            CongruentCount Q e o u x a → BOTotal Q e o G x v →
            am_mul Q e o l v y → am_mul Q e o x x s → Box Q e o y s)) ∧
  ∀ j, rc_count Q e o j → ¬ SameRow Q j o → BUIndependent Q e o A B j →
    (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → ¬ SameRow Q i o →
      BOpSlice Q e o (BUCoeff Q e o A B h) G i) ∧
    ∀ s m n g k, rc_count Q e o s → rc_count Q e o m → ¬ SameRow Q m o →
      rc_count Q e o n → ¬ SameRow Q n o → rc_count Q e o g →
      rc_count Q e o k → ¬ SameRow Q k o →
      ∃ a u, rc_count Q e o a ∧ rc_count Q e o u ∧ ¬ SameRow Q u o ∧
        (∀ z, CongruentCount Q e o u z a → CongruentCount Q e o k z g) ∧
        BOpRun Q e o (BUCoeff Q e o A B h) s m n a u

theorem bop_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BOpResult Q e o K L := by
  refine ⟨biv_result w kc lc,?_⟩
  intro A B hA hB h mask nh
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := bu_data w (bu_law w hA hB hh)
  constructor
  · intro i G path choice
    have same := bo_replace w src src (fun n _ _ hn nn => src.2.2 n n _ _ hn nn am_refl)
      path am_refl
    constructor
    · intro fade l hl nl
      obtain ⟨b,hb,all⟩ := same.mp fade l hl nl
      exact ⟨o,e,rc_null am_refl,count_one w,am_one_live w,b,hb,
        fun x v y s hx nx bx _ => all x v y s hx nx bx⟩
    intro sampled
    refine same.mpr ?_
    intro m hm nm
    have cost : ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ BGrLinear Q e o k G := by
      rcases choice with free|⟨_,more⟩
      · exact bgr_linear w hA hB mask nh path free
      exact (bgr_marked w hA hB mask nh more path).1
    obtain ⟨k,hk,_,linear⟩ := cost
    obtain ⟨l,hl,nl,recover⟩ := bop_sample w (bo_layer w src path).2 hk linear hm nm
    obtain ⟨a,u,ha,hu,nu,check⟩ := sampled l hl nl
    exact recover a u ha hu nu check
  intro j hj nj free
  obtain ⟨l,hl,lj⟩ := (rc_cases hj).resolve_left nj
  have more := (bu_advance w hl lj).mp free
  have slices : ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → ¬ SameRow Q i o →
      BOpSlice Q e o (BUCoeff Q e o A B h) G i :=
    fun _ _ path ni => bop_slice w hA hB mask nh path ni more
  refine ⟨slices,?_⟩
  intro s m n g k hs hm nm hn nn hg hk nk
  exact bop_run w src slices hg hk nk hm nm hn nn hs

/-- The locked input. Record the result only after constructing it. -/
theorem bop_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BOpResult Q e o K L ∧ hs_member K L (BOpResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bop_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BOpResult
#print axioms bop_result
#print axioms bop_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
