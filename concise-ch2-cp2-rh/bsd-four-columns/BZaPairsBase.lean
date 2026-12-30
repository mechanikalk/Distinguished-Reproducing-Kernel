import BZaRows
import BZaPermScan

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

/-- At four positions every label occurs at least twice exactly
    when one of these three pairings is present. -/
def BZaPair (Q : X → X → Prop) (x y z r : X) : Prop :=
  (SameRow Q x y ∧ SameRow Q z r) ∨ (SameRow Q x z ∧ SameRow Q y r) ∨
    (SameRow Q x r ∧ SameRow Q y z)

theorem bza_pairs_blank (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (law : ∀ i a, rc_count Q e o i → Smaller Q e o i p → F i a → SameRow Q a o)
    (read : BYzSum Q e o p F b) : SameRow Q b o := by
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  have blank := byz_const w ho
  obtain ⟨u,scan⟩ := byz_exist w blank hp
  have uo := am_congr w (byz_constant w ho hp scan) am_zero_left am_refl am_refl
  exact am_trans (bza_match w blank (fun i a _ hi ip ia vo =>
    am_trans (law i a hi ip ia) (am_rev vo)) read scan) uo

/-- Bound a scan by its length times the cost of one visited
    position. Only the given reading is used. -/
theorem bza_pairs_bound (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (pc : am_mul Q e o p c r)
    (law : ∀ i a, rc_count Q e o i → Smaller Q e o i p → F i a → Box Q e o a c)
    (read : BYzSum Q e o p F b) : Box Q e o b r := by
  have grp := an_group w
  have he := count_one w
  refine read (fun n s => Within Q e o n p → ∀ t, am_mul Q e o n c t → Box Q e o s t)
    ?_ ?_ (bo_inside w) r pc
  · intro n s no so _ t nc
    exact ⟨o,rc_null am_refl,⟨t,count_mul w (rc_null no) hc nc,
      (grp.reversible.toProbeSum.zero (ra_origin w) t).1⟩,.inl so⟩
  intro n m a b hn prev nm step mp t mc
  obtain ⟨_,s,⟨i,im,entry⟩,as'⟩ :=
    step.resolve_right (fun no => no.1 (cd_zero w (rc_succ hn nm) am_refl))
  have hi := count_move w hn (rc_injective w nm im am_refl)
  have ip := bh_up w ⟨e,he,am_one_live w,im⟩ mp
  obtain ⟨r,_,nc⟩ := cd_mul w hn hc
  exact be_plus w (prev (within_trans w ⟨e,he,nm⟩ mp) r nc)
    (law i s hi ip entry) as' (ad_right w grp nm nc am_one_left mc)

#print axioms BZaPair

#print axioms bza_pairs_blank
#print axioms bza_pairs_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
