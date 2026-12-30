import BAShared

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- A named free extension of any nonempty independent selection
    has a competing extension by a fresh point inside the old span.
    Only the first extension is free over that span. -/
def BAComparison (Q : X → X → Prop) (e o A B h : X) : Prop :=
  ∀ j k C F x y, BVPick Q e o A B j C F → ¬ SameRow Q j o →
    IntrinsicSum Q j e k → BUPoint Q e o A B x y → BUFree Q e o A B C x →
    BVPick Q e o A B k (BUSpan Q e o A B C x) (BVInsert Q F x y) ∧
    ∃ z v, BUPoint Q e o A B z v ∧ BVFresh Q F z ∧ C z ∧ ¬ SameRow Q x z ∧
      ¬ BUFree Q e o A B C z ∧ BVList Q e o A B k (BVInsert Q F z v) ∧
      BAShared Q e o A B h k (BVInsert Q F x y) (BVInsert Q F z v)

theorem ba_comparison (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) :
    BAComparison Q e o A B h := by
  intro j k C F x y pick nj jk pt free
  obtain ⟨selected,z,v,other,new,cz,xz,no,marks⟩ := ba_alternative w pick nj jk pt free
  obtain ⟨chain,list,incl⟩ := bv_forget w pick
  obtain ⟨hj,closed⟩ := bu_closed w chain
  have fresh : BVFresh Q F x := fun a b hit xa =>
    free.1 (closed.2.1 a x (incl a b hit) (am_rev xa))
  refine ⟨selected,z,v,other,new,cz,xz,no,marks,ba_shared w hA hB mask
    (rc_succ hj jk) (roc_live w hj jk) (bv_forget w selected).2.1 ?_⟩
  refine bv_map (ba_two w hA hB list pt fresh other new) ?_
  rintro _ _ ⟨a,b,u,r,l,right,ab,eq⟩
  exact ⟨a,b,u,r,l,right,ab,fun ur => xz (eq.mp ur).1⟩

def BACurve (Q : X → X → Prop) (e o A B h : X) : Prop :=
  (∀ j, ¬ SameRow Q j o → BOFades Q e o (BUCoeff Q e o A B h) j →
    BATail Q e o (BUCoeff Q e o A B h) ∧
    ∀ t g, rc_count Q e o t → ¬ SameRow Q t o → am_mul Q e o t h g →
      BATail Q e o (BUCoeff Q e o A B g)) ∧
  (∀ j F x y z v, BVList Q e o A B j F →
    BUPoint Q e o A B x y → BVFresh Q F x → BUPoint Q e o A B z v → BVFresh Q F z →
    (BASums Q e o A B (BVInsert Q F x y) (BVInsert Q F z v) ↔
      SameRow Q x z ∧ SameRow Q y v)) ∧
  BAComparison Q e o A B h

theorem ba_curve (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) :
    BACurve Q e o A B h :=
  ⟨fun _ nj fade => ⟨ba_tail w hA hB mask nj fade (count_one w) (am_one_live w) am_one_left,
    fun _ _ => ba_tail w hA hB mask nj fade⟩,
    fun _ _ _ _ _ _ => ba_identify w hA hB,ba_comparison w hA hB mask⟩

#print axioms BAComparison
#print axioms ba_comparison
#print axioms BACurve
#print axioms ba_curve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
