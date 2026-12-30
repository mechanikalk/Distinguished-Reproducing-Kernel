import BXyDirect
import BXqRank
import BWyRun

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

/-- The same centers and the same allowed primes apply at every
    weight level. A fixed bound on the original total suffices for
    the simultaneous estimates at all layers through E. -/
def BXyMarks (Q : X → X → Prop) (e o A B h d : X) (C : X → Prop) (x : X) : Prop :=
  ∀ y, BUSpan Q e o A B C x y → ¬ C y →
    ∀ k, rc_count Q e o k → ∃ I, BVList Q e o A B k I ∧ BPoOrder Q e o A B C I ∧
      ∀ s E G t, rc_count Q e o s → BORepeat Q e o (BUCoeff Q e o A B h) E G →
        rc_count Q e o t → ¬ SameRow Q t o →
        ∃ g, rc_count Q e o g ∧ ¬ SameRow Q g o ∧
          (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p g → ¬ CountDvd Q e o p t ∧
            BXwGrid Q e o A B h d k s p y C I ∧ BXqGrid Q e o A B h p ∧
            BXqLink Q e o (BUCoeff Q e o A B h) E p) ∧
          (∀ u N J, rc_count Q e o u → rc_count Q e o N → rc_count Q e o J →
            BXyLevel Q e o (BNpOnly Q e o (BSpRough Q e o g (BUCoeff Q e o A B h))) u ∨
              BXqSpike Q e o (BUCoeff Q e o A B h) N J) ∧
          ∀ N, rc_count Q e o N → BEAfter Q e o (BUCoeff Q e o A B h) e N →
            BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o g G)) ∧
            BWsTogether Q e o (BUCoeff Q e o A B h) E G g

theorem bxy_marks (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (room : BXwRoom Q e o A B h d C x) :
    BXyMarks Q e o A B h d C x := by
  intro y xy cy k hk
  obtain ⟨I,list,order,out⟩ := room.2 y xy cy k hk
  refine ⟨I,list,order,?_⟩
  intro s E G t hs path ht nt
  have data := (bu_reading w hA hB mask).1
  have hE := (bo_layer w data path).1
  obtain ⟨j,Ej⟩ := (an_group w).reversible.toProbeSum.total E e
  have hj := rc_succ hE Ej
  obtain ⟨r,hr,nr,early⟩ := count_common_multiple w hj
  obtain ⟨g,hg,ng,tests⟩ := bv_join w (bv_keep hr nr)
    (bv_join w (bv_keep ht nt) (bv_join w (out s hs) (bxq_link w hA hB mask nh hE)))
  refine ⟨g,hg,ng,?_,fun _ _ _ => bxy_level w hA hB mask nh hg ng,?_⟩
  · intro p hp pg
    obtain ⟨_,pt,grid,_,trace,link⟩ := tests p hp pg
    exact ⟨pt,grid,trace,link⟩
  intro N hN bound
  have mass := bwy_transfer_mass w hA hB mask nh (bo_begin am_refl)
    (fun _ => bxy_mass w hA hB mask nh hN bound) path hg ng
  refine ⟨mass,bws_together w data (bu_start am_refl am_refl) path hg ng Ej ?_ mass⟩
  intro p hp pg
  rcases bsp_compare w hj (.inl hp.1) with jp|⟨u,hu,_,pu⟩
  · exact jp
  exact ((tests p hp pg).1 (early p hp.1 hp.2.1 ⟨u,hu,pu⟩)).elim

def BXyJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    (∃ d, IntrinsicSum Q e e d ∧ CountPrime Q e o d ∧
      ∀ C x, BUClosed Q e o A B C → BULive Q e o A B x → BUFree Q e o A B C x →
        BXyMarks Q e o A B h d C x) ∧
    ∀ N, rc_count Q e o N → BEAfter Q e o (BUCoeff Q e o A B h) e N →
      (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
          BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t G))) ∧
      ∀ i, BWsRun Q e o A B h i ↔ BUIndependent Q e o A B i

theorem bxy_joint (w : rw_marked Q e o f M D P) : BXyJoint Q e o := by
  intro A B h hA hB mask nh
  obtain ⟨_,⟨d,two,prime,_⟩,_⟩ := (bu_mask w hA hB).2 h mask
  refine ⟨⟨d,two,prime,?_⟩,?_⟩
  · intro C x old pt free
    exact bxy_marks w hA hB mask nh (bxw_below w hA hB mask nh old two prime pt free)
  intro N hN bound
  have path : BORepeat Q e o (BUCoeff Q e o A B h) o (BUCoeff Q e o A B h) :=
    bo_begin am_refl
  have all := fun t => bxy_mass (t:=t) w hA hB mask nh hN bound
  refine ⟨fun _ _ target _ => bwy_transfer_mass w hA hB mask nh path all target,?_⟩
  intro i
  exact (bwy_run w hA hB mask nh path).trans ⟨fun pair => pair.1,fun ind => ⟨ind,all⟩⟩

#print axioms BXyMarks
#print axioms bxy_marks
#print axioms BXyJoint
#print axioms bxy_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
