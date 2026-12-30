import BYpModel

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

/-- Each positive index contributes the original magnitude or zero.
    A nonzero contribution certifies membership in the indicated set. -/
def BYqPart (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (C : X → Prop)
    (H : X → X → Prop) : Prop :=
  BOData Q e o H ∧ ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → H i y →
    SameRow Q y o ∨ (C i ∧ BSmSize Q e o F i y)

theorem byq_count (w : rw_marked Q e o f M D P)
    (part : BYqPart Q e o F C H) (scan : BOScan Q e o H o n u) : rc_count Q e o u :=
  (biv_seen w scan (fun i y hi ni _ iy =>
    (part.2 i y hi ni iy).elim (fun zero => rc_null zero) (fun hit => hit.2.1))).1

theorem byq_move (w : rw_marked Q e o f M D P)
    (hit : BSmSize Q e o F i x) (xy : SameRow Q x y) : BSmSize Q e o F i y := by
  obtain ⟨hx,z,iz,pos|neg⟩ := hit
  · exact ⟨count_move w hx xy,z,iz,.inl (am_trans pos xy)⟩
  exact ⟨count_move w hx xy,z,iz,.inr ((ag_rows w xy am_refl am_refl).mp neg)⟩

/-- Combining scans requires disjointness on the original indices. -/
theorem byq_add (w : rw_marked Q e o f M D P)
    (left : BYqPart Q e o F C G) (right : BYqPart Q e o F H' H)
    (apart : ∀ i, C i → H' i → False)
    (merge : ∀ i, C i ∨ H' i → I' i) :
    BYqPart Q e o F I' (BWySum Q G H) := by
  refine ⟨bwy_sum w left.1 right.1,?_⟩
  rintro i y hi ni ⟨a,b,ia,ib,ab⟩
  rcases left.2 i a hi ni ia with ao|⟨ca,xa⟩
  · have by' := (rc_add_zero w ao).mp (an_swap w ab)
    rcases right.2 i b hi ni ib with bo|⟨cb,xb⟩
    · exact .inl (am_trans (am_rev by') bo)
    exact .inr ⟨merge i (.inr cb),byq_move w xb by'⟩
  have bo := (right.2 i b hi ni ib).resolve_right (fun both => apart i ca both.1)
  exact .inr ⟨merge i (.inl ca),byq_move w xa ((rc_add_zero w bo).mp ab)⟩

/-- Each term is compared at the very same index. -/
theorem byq_le (w : rw_marked Q e o f M D P)
    (part : BYqPart Q e o F C H) (data : BOData Q e o G)
    (fits : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o → C i →
      BSmSize Q e o F i a → BSmSize Q e o G i a)
    (src : BOScan Q e o H o n u) (dst : BOScan Q e o (BSmSize Q e o G) o n v) :
    Within Q e o u v := by
  have values := bmag_size_data w data
  refine bmag_pack w (R := SameRow Q) part.1 values (fun _ _ _ _ i => i.1)
    src dst ?_ (fun _ _ _ _ ia jb ab => am_trans ia (am_trans ab (am_rev jb)))
  intro i a hi ni inn ia
  refine ⟨i,hi,ni,inn,am_refl,?_⟩
  intro b ib
  rcases part.2 i a hi ni ia with ao|⟨ci,hit⟩
  · exact ⟨b,ib.1,an_swap w ((rc_add_zero w ao).mpr am_refl)⟩
  exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
    (values.2.2 i i a b hi ni am_refl (fits i a hi ni ci hit) ib)⟩

#print axioms BYqPart
#print axioms byq_count
#print axioms byq_move
#print axioms byq_add
#print axioms byq_le
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
