import BLfInside
import BLfLift
import BLfEscape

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

/-- Choose a single old position and the entire interval of losses
    before choosing any continuation. Every possible free extension
    reproduces the old position at both signs through the same bound.
    Each fixed lift separates from it away from finitely many primes. -/
theorem blf_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (pick : BVPick Q e o A B i C F) (ni : ¬ SameRow Q i o) :
    ∃ a, rc_count Q e o a ∧ ∀ b l t,
      Within Q e o a b → rc_count Q e o l → rc_count Q e o t →
      ∃ s x y z, rc_count Q e o s ∧ C x ∧ ¬ BUFree Q e o A B C x ∧
        BSimRange Q e o A B h F G b l t s x y z ∧
        (rc_count Q e o b → ¬ SameRow Q b o → Within Q e o b l →
          ∀ r H, BVList Q e o A B r H → (∀ a b, H a b → ¬ C a) →
            ∀ d, rc_count Q e o d → ∃ p m i j, CountPrime Q e o p ∧ ¬ Within Q e o p d ∧
              ¬ CountDvd Q e o p h ∧ am_mul Q e o p p m ∧
              BVCell Q e o p x y i ∧ BQSeen Q e o (BVLeft Q e o A B p F) m i ∧
              ¬ BVMarked Q e o p H i ∧ BVCell Q e o p x z j ∧
              BQSeen Q e o (BVLeft Q e o A B p F) m j ∧ ¬ BVMarked Q e o p H j) ∧
        ∀ u, BULive Q e o A B u → BUFree Q e o A B C u →
          ∃ x₁ y₁ z₁, BUPoint Q e o A B x₁ y₁ ∧ BUPoint Q e o A B x₁ z₁ ∧
            IntrinsicSum Q y₁ z₁ o ∧ BUSpan Q e o A B C u x₁ ∧ BUFree Q e o A B C x₁ ∧
            ¬ BUSpan Q e o A B C x₁ u ∧
            (∀ p, CountPrime Q e o p → Within Q e o p s →
              (∀ i, (BVCell Q e o p x y i ↔ BVCell Q e o p x₁ y₁ i) ∧
                    (BVCell Q e o p x z i ↔ BVCell Q e o p x₁ z₁ i)) ∧
              ∀ F m a b,
                (CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x y)) m a b ↔
                 CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x₁ y₁)) m a b) ∧
                (CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x z)) m a b ↔
                 CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x₁ z₁)) m a b)) ∧
            BVOutside Q e o (fun p => ∀ a b i, BVCell Q e o p x a i → BVCell Q e o p x₁ b i → False) := by
  obtain ⟨a,ha,supply⟩ := blf_inside w hA hB mask nh path pick ni
  refine ⟨a,ha,?_⟩
  intro b l t ab hl ht
  obtain ⟨s,x,y,z,hs,cx,range⟩ := supply b l t ab hl ht
  refine ⟨s,x,y,z,hs,cx,fun free => free.1 cx,range,?_,?_⟩
  · exact blf_escape w hA hB mask nh (bu_closed w (bv_forget w pick).1).2
      (bv_forget w pick).2.1 cx range
  obtain ⟨_,_,_,pt,_,neg,_⟩ := range
  intro u live free
  exact blf_lift w hA hB mask nh (bu_closed w (bv_forget w pick).1).2 cx pt neg live free hs

#print axioms blf_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
