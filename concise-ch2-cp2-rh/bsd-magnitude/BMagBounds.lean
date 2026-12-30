import BMagRule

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

/-- Each input lies below the square of its positive multiple. -/
theorem bmag_bounds (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (sx : am_mul Q e o s x i) (ii : am_mul Q e o i i m) :
    rc_count Q e o m ∧ ¬ SameRow Q m o ∧ Within Q e o x m := by
  have hi := count_mul w hs hx sx
  have ni := aq_live w sx ns nx
  have nm := aq_live w ii ni ni
  exact ⟨count_mul w hi hi ii,nm,within_trans w
    (divisor_within w hx ni ⟨s,hs,aq_comm w sx (cd_axis w hx)⟩)
    (divisor_within w hi nm ⟨i,hi,ii⟩)⟩

/-- The same clearing also clears every earlier index and every
    positive multiple of the clearing works at the same endpoint. -/
theorem bmag_clears (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (sl : am_mul Q e o s l r)
    (cover : BACovers Q e o m l) (xm : Within Q e o x m) :
    BACovers Q e o x l ∧ BACovers Q e o m r := by
  refine ⟨fun i hi ni ix => cover i hi ni (within_trans w ix xm),?_⟩
  intro i hi ni im
  obtain ⟨t,ht,it⟩ := cover i hi ni im
  exact cd_trans w ⟨t,ht,it⟩ ⟨s,hs,aq_comm w sl (cd_axis w (count_mul w hi ht it))⟩

/-- Compare the two actual prefix totals after clearing. -/
def BMagCover (Q : X → X → Prop) (e o s : X) (G : X → X → Prop) : Prop :=
  ∀ x i m l r u v, rc_count Q e o x → ¬ SameRow Q x o →
    am_mul Q e o s x i → am_mul Q e o i i m → rc_count Q e o l →
    BACovers Q e o m l → am_mul Q e o s l r →
    BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o x u →
    BOScan Q e o (BNpPart Q e o G r) o m v → Within Q e o u v

#print axioms bmag_bounds
#print axioms bmag_clears
#print axioms BMagCover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
