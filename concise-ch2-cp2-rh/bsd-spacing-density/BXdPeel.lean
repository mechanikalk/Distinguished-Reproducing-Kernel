import BMcReturn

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

/-- The unit term is paid exactly once. Keep every later reading in its
    original position, with zero at the unit, and recover the full sum. -/
theorem bxd_peel (w : rw_marked Q e o f M D P)
    (nn : ¬ SameRow Q n o)
    (pay : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n → F i u →
      rc_count Q e o u ∧ (SameRow Q i e → Within Q e o b u))
    (scan : BOScan Q e o F o n s) :
    ∃ y z, rc_count Q e o y ∧ Within Q e o b y ∧ IntrinsicSum Q y z s ∧
      BOScan Q e o (BFsKeep Q o (fun i => ¬ SameRow Q i e) F) o n z := by
  let G := BFsKeep Q o (fun i => ¬ SameRow Q i e) F
  have split : (SameRow Q n o ∧ SameRow Q s o) ∨
      (¬ SameRow Q n o ∧ ∃ y z, rc_count Q e o y ∧ Within Q e o b y ∧
        IntrinsicSum Q y z s ∧ BOScan Q e o G o n z) := by
    refine scan (fun i u => Within Q e o i n →
      (SameRow Q i o ∧ SameRow Q u o) ∨
      (¬ SameRow Q i o ∧ ∃ y z, rc_count Q e o y ∧ Within Q e o b y ∧
        IntrinsicSum Q y z u ∧ BOScan Q e o G o i z))
      (fun _ _ io uo _ => .inl ⟨io,uo⟩) ?_ (bo_inside w)
    intro a i v u ha ih ai step bound
    have hi := rc_succ ha ai
    have ni := roc_live w ha ai
    obtain ⟨div0,t,it,vt⟩ := step.resolve_right (fun no => no.1 (cd_zero w hi am_refl))
    refine .inr ⟨ni,?_⟩
    rcases ih (within_trans w ⟨e,count_one w,ai⟩ bound) with ⟨ao,vo⟩|⟨na,y,z,hy,by',yz,old⟩
    · have ie := am_rev ((rc_add_zero w ao).mp (an_swap w ai))
      obtain ⟨ht,lower⟩ := pay i t hi ni bound it
      have zero : IntrinsicSum Q o o o := (rc_add_zero w am_refl).mpr am_refl
      exact ⟨t,o,ht,lower ie,(rc_add_zero w am_refl).mpr ((rc_add_zero w vo).mp (an_swap w vt)),
        bo_next ha (bo_start ao am_refl) ai (.inl ⟨div0,o,.inr ⟨fun ne => ne ie,am_refl⟩,zero⟩)⟩
    have ne : ¬ SameRow Q i e := fun ie =>
      na ((an_group w).cancel (an_swap w ai) ((rc_add_zero w am_refl).mpr am_refl) ie)
    obtain ⟨q,zt⟩ := (an_group w).reversible.toProbeSum.total z t
    exact ⟨y,q,hy,by',az_rotate w yz zt vt,
      bo_next ha old ai (.inl ⟨div0,t,.inl ⟨ne,it⟩,zt⟩)⟩
  exact (split.resolve_left (fun blank => nn blank.1)).2

#print axioms bxd_peel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
