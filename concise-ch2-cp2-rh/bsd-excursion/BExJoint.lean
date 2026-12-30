import BExRoom
import BExCell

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

/-- Keep the same prime, first active power and two deletion counts.
    The unmodified row supplies the near prefix. A single additional
    mask supplies both slices for all later tests. -/
def BExJoint (Q : X → X → Prop) (e o A B h i s : X)
    (V H G : X → X → Prop) (r p : X) : Prop :=
  ∃ d t, BExCell Q e o A B i s V H G p d ∧ BExAt Q e o G d ∧
    Smaller Q e o r d ∧ BACovers Q e o r t ∧ rc_count Q e o t ∧ ¬ SameRow Q t o ∧
    CountDvd Q e o d t ∧
    ∀ j m, rc_count Q e o j → ¬ SameRow Q j o → IntrinsicSum Q i j m →
      BOFades Q e o (BUCoeff Q e o A B h) m →
      ∀ a k b c, Whole Q e o a → BExRoom Q e o k b c r →
        BExGap Q e o (BSlSlice Q e o d t G) (BSlSlice Q e o e t G) r a c k b

theorem bex_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (left : BCuList Q e o A B i V) (right : BCuList Q e o A B s H)
    (hr : rc_count Q e o r) :
    BVOutside Q e o (BExJoint Q e o A B h i s V H G r) := by
  refine bv_map (bv_join w (bex_cell w hA hB mask nh path left right)
    (bsg_moving w hA hB mask nh path hr)) ?_
  rintro p hp ⟨cell,d,y,t,first,rd,cover,ht,nt,dt,_⟩
  obtain ⟨hd,nd,pd,_⟩ := bsl_prime w hp first
  have ne : ¬ SameRow Q d e := by
    intro de
    obtain ⟨x,hx,px⟩ := cd_move w pd am_refl de
    exact hp.2.2.1 (factor_one w hp.1 hx px).1
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  refine ⟨d,t,cell d y first,bex_at w data hd nd first.1 first.2.1,rd,cover,ht,nt,dt,?_⟩
  intro j m hj nj ij fade a k b c ha room
  exact bex_gap w hA hB mask path hd nd first.1 first.2.1 ht nt dt ne hr rd cover
    hj nj ij fade ha room

#print axioms BExJoint
#print axioms bex_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
