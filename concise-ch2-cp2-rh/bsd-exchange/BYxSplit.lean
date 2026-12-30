import BYxExchange
import BYxAdd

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

/-- Split any chain at a sum of counts. The two pieces are disjoint
    and their least common closed family is the original family. -/
theorem byx_split (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hi : rc_count Q e o i) (hj : rc_count Q e o j)
    (sum : IntrinsicSum Q i j k) (chain : BUChain Q e o A B k C) :
    ∃ T U, BUChain Q e o A B i T ∧ BUChain Q e o A B j U ∧
      (∀ x, U x → ¬ T x) ∧ (∀ t, T t → C t) ∧ (∀ t, U t → C t) ∧
      ∀ V, BUClosed Q e o A B V → (∀ t, T t → V t) → (∀ t, U t → V t) →
        ∀ t, C t → V t := by
  refine (chain (fun b S => BUChain Q e o A B b S ∧
    ∀ j, rc_count Q e o j → IntrinsicSum Q i j b →
      ∃ T U, BUChain Q e o A B i T ∧ BUChain Q e o A B j U ∧
        (∀ x, U x → ¬ T x) ∧ (∀ t, T t → S t) ∧ (∀ t, U t → S t) ∧
        ∀ V, BUClosed Q e o A B V → (∀ t, T t → V t) → (∀ t, U t → V t) →
          ∀ t, S t → V t) ?_ ?_).2 j hj sum
  · intro b bo
    refine ⟨bu_begin bo,?_⟩
    intro j hj ij
    have zero := ro_proper w (roc_nonnegative w hi) (roc_nonnegative w hj)
      ((ag_rows w am_refl am_refl bo).mp ij)
    exact ⟨_,_,bu_begin zero.1,bu_begin zero.2,fun _ bad => bad.elim,
      fun _ bad => bad,fun _ bad => bad,fun _ _ _ _ _ bad => bad.elim⟩
  rintro a b S r ⟨path,prev⟩ step live free
  have more := bu_more path step live free
  refine ⟨more,?_⟩
  intro j hj ij
  rcases rc_cases hj with jo|⟨l,hl,lj⟩
  · have ib := (rc_add_zero w jo).mp ij
    exact ⟨_,_,bu_index w more (am_rev ib),bu_begin jo,fun _ bad => bad.elim,
      fun _ hit => hit,fun _ bad => bad.elim,fun _ _ incl _ => incl⟩
  obtain ⟨t,it⟩ := (an_group w).reversible.toProbeSum.total i l
  have ta := rc_injective w (defect_assoc w it lj ij) step am_refl
  obtain ⟨T,U,left,right,apart,inT,inU,least⟩ :=
    prev l hl ((ag_rows w am_refl am_refl ta).mp it)
  obtain ⟨small,meet⟩ := (byx_restrict w hA hB mask nh (bu_closed w right).2
    (bu_closed w path).2 inU live).mp free
  refine ⟨T,_,left,bu_more right lj live small,
    fun x ux tx => apart x (meet x ux (inT x tx)) tx,
    fun x tx => bu_old (inT x tx),fun _ => byx_incl inU,?_⟩
  intro V closed tv uv x hit
  exact hit V closed (least V closed tv (fun t ut => uv t (bu_old ut))) (uv r bu_seed)

#print axioms byx_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
