import BOrReturn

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

/-- The same fixed correction at every grid has negligible effect
    on the signed scan. Neither sign of the scan is prescribed. -/
theorem bam_adjust (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (small : BCrSmall Q e o H) (hr : rc_count Q e o r) :
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ c p a n v g x y s,
        Within Q e o b c → BOrLoss Q e o A B h F G c p a n → BKAt Q e o H n p v →
        IntrinsicSum Q g r p → am_mul Q e o g v x → am_mul Q e o p v y →
        am_mul Q e o n n s →
        ∃ u t, IntrinsicSum Q x u y ∧ am_mul Q e o k u t ∧ Box Q e o t s := by
  intro k hk nk
  obtain ⟨j,hj,kr⟩ := cd_mul w hk hr
  have late : ∃ b, rc_count Q e o b ∧ ∀ c p a n v t s, Within Q e o b c →
      BOrLoss Q e o A B h F G c p a n → BKAt Q e o H n p v →
      am_mul Q e o j v t → am_mul Q e o n n s → Box Q e o t s := by
    rcases hs_row_cases w j o with jo|nj
    · refine ⟨o,rc_null am_refl,?_⟩
      intro c p a n v t s _ loss _ jv nn
      have hn := loss.2.2.1
      have hs := count_mul w hn hn nn
      exact ⟨o,rc_null am_refl,⟨s,hs,((an_group w).reversible.toProbeSum.zero (ra_origin w) s).1⟩,.inl ((am_zero w jv).mpr (.inl jo))⟩
    exact bor_bare w data small j hj nj
  obtain ⟨b,hb,all⟩ := late
  refine ⟨b,hb,?_⟩
  intro c p a n v g x y s bc loss obs gr gv pv nn
  obtain ⟨u,rv,_⟩ := am_total w (cd_axis w hr) v
  obtain ⟨t,jv,_⟩ := am_total w (cd_axis w hj) v
  exact ⟨u,t,ad_right w (an_group w) gr gv rv pv,bhc_assoc w kr rv jv,
    all c p a n v t s bc loss obs jv nn⟩

#print axioms bam_adjust
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
