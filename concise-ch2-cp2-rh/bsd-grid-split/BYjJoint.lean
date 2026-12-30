import BYjDirect
import BYjMark
import BYjCell
import BYjSmall
import BPySteps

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

/-- A single exclusion for this point on this prefix. The prime positions
    are read from the very cells used in the two grid comparisons. -/
def BYjObserved (Q : X → X → Prop) (e o A B h t : X) (F G : X → X → Prop) (x y : X) : Prop :=
    (∀ p m z, CountPrime Q e o p → ¬ CountDvd Q e o p t → am_mul Q e o p p m →
      IntrinsicSum Q m e z → ¬ CountDvd Q e o p h ∧ BYjCell Q e o A B p F G x y m z) ∧
    BOData Q e o (BYjMark Q e o t x y) ∧ BYjWeight Q e o (BYjMark Q e o t x y) ∧
    (BOThin Q e o (BODiv Q e o G) ↔ BYjSmall Q e o G (BYjMark Q e o t x y))

theorem byj_observed (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ht : rc_count Q e o t)
    (all : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t →
      ¬ CountDvd Q e o p h ∧ BPyStep Q e o A B p F G x y) :
    BYjObserved Q e o A B h t F G x y := by
  have cells : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t → ∃ a, BVCell Q e o p x y a := by
    intro p hp notp
    obtain ⟨_,_,_,_,a,_,_,_,_,cell,_⟩ := (all p hp notp).2
    exact ⟨a,cell⟩
  obtain ⟨coeff,weight⟩ := byj_mark w ht cells
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have jt := ((byj_core w).2 A B h hA hB mask nh i G path).2
  exact ⟨fun p _ _ hp ex pp mz =>
    ⟨(all p hp ex).1,byj_cell w hp pp mz (all p hp ex).2⟩,coeff,weight,byj_small w data jt coeff weight⟩

/-- Freshness alone gives the two losses and this comparison.
    In particular these conclusions cannot be credited to freeness alone. -/
theorem byj_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (list : BVList Q e o A B i F)
    (pt : BUPoint Q e o A B x y) (fresh : BVFresh Q F x) :
    ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BYjObserved Q e o A B h t F G x y := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨t,ht,nt,all⟩ := bv_join w (bv_keep hh nh) (bpy_step w hA hB mask nh list path pt fresh)
  exact ⟨t,ht,nt,byj_observed w hA hB mask nh path ht all⟩

/-- On a prescribed independent extension, use the same mark and the same prefix. -/
theorem byj_picked (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (pick : BVPick Q e o A B i C F) (pt : BUPoint Q e o A B x y) (free : BUFree Q e o A B C x) :
    BVPick Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) ∧
    ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BYjObserved Q e o A B h t F G x y := by
  obtain ⟨chain,list,sub⟩ := bv_forget w pick
  have closed := (bu_closed w chain).2
  have fresh : BVFresh Q F x :=
    fun a b hit xa => free.1 (closed.2.1 a x (sub a b hit) (am_rev xa))
  exact ⟨fun R base next => next i j C F x y (pick R base next) ij pt free,
    byj_joint w hA hB mask nh path list pt fresh⟩

#print axioms BYjObserved
#print axioms byj_observed
#print axioms byj_joint
#print axioms byj_picked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
