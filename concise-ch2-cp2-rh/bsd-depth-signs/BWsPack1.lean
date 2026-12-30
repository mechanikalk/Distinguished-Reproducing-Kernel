import BMdReturn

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

/-- Split off the payment at one target index. The remaining scan
    still reads the original entries at every other index. -/
theorem bws_pack_drop (w : rw_marked Q e o f M D P)
    (out : BOData Q e o H)
    (pos : ∀ j y, rc_count Q e o j → ¬ SameRow Q j o → H j y → rc_count Q e o y)
    (scan : BOScan Q e o H o m z)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (pm : Within Q e o p m) :
    ∃ T t a, BOData Q e o T ∧
      (∀ j y, rc_count Q e o j → ¬ SameRow Q j o → T j y → rc_count Q e o y) ∧
      BOScan Q e o T o m t ∧ H p a ∧ IntrinsicSum Q t a z ∧
      ∀ j y, ¬ SameRow Q j p → T j y → H j y := by
  have hm := scan (fun i _ => rc_count Q e o i) (fun _ _ io _ => rc_null io)
    (fun _ _ _ _ hi _ step _ => rc_succ hi step)
  have test : BFsTest Q e o (fun i => SameRow Q i p) :=
    ⟨fun i _ _ => hs_row_cases w i p,
      fun _ _ _ _ ij => ⟨am_trans (am_rev ij),am_trans ij⟩⟩
  have keep := bfs_keep w out test
  have drop := bfs_keep w out (bfs_neg test)
  obtain ⟨s,one⟩ := bo_exists w keep (rc_null am_refl) hm
  obtain ⟨t,rest⟩ := bo_exists w drop (rc_null am_refl) hm
  have sum := bk_sum w drop out (bfs_add w out test) one rest scan
  obtain ⟨a,pa⟩ := out.1 p hp np
  have sa := bqr_single w keep hp np pm (.inl ⟨am_refl,pa⟩)
    (fun _ _ _ _ _ ne hit => (hit.resolve_left (fun bad => ne bad.1)).2) one
  have ta := an_swap w ((ag_rows w (am_rev sa) am_refl am_refl).mp sum)
  refine ⟨_,t,a,drop,?_,rest,pa,ta,?_⟩
  · rintro j r hj nj (⟨_,jr⟩|⟨_,ro⟩)
    · exact pos j r hj nj jr
    exact rc_null ro
  exact fun _ _ ne hit => (hit.resolve_right (fun bad => bad.1 ne)).2

#print axioms bws_pack_drop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
