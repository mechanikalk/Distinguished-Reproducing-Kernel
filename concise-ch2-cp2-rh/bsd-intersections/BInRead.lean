import BInVisible
import BInFade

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

/-- G is the i-th proper pass. At order j = i+1, compare the p-free
    totals with the total at exactly one occurrence of p. The last
    clause checks any proposed multiplier against the same readings. -/
def BInRead (Q : X → X → Prop) (e o n i j : X) (F G : X → X → Prop) : Prop :=
  ∀ p a, CountPrime Q e o p → F p a →
    BInEdge Q e o p a j (BInPass Q e o G) (BODiv Q e o G) ∧
    (∀ m, rc_count Q e o m →
      (∃ N x y z, BInFace Q e o p (BInPass Q e o G) (BODiv Q e o G) m N x y z) ∧
      ∀ N x y z, BInFace Q e o p (BInPass Q e o G) (BODiv Q e o G) m N x y z →
        ∃ v, BInLinear Q e o a j x y v ∧ am_mul Q e o p v z) ∧
    (¬ SameRow Q n p → ∀ r, rpow_at Q e o n i r →
      ∀ N x y z, BInFace Q e o p (BInPass Q e o G) (BODiv Q e o G) r N x y z →
        SameRow Q x o ∧ SameRow Q y e ∧ am_mul Q e o p j z ∧
        ∀ b k v, BInLinear Q e o b k x y v → am_mul Q e o p v z → SameRow Q k j)

theorem bin_read (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (data : BOData Q e o F) (one : F e e) (fac : BBFactors Q e o F)
    (path : BInStack Q e o F i G) (ij : IntrinsicSum Q i e j) :
    BInRead Q e o n i j F G := by
  obtain ⟨hi,src⟩ := bin_layer w data path
  have out := bin_data w src
  have aux := bo_repeat_data w src
  intro p a hp pa
  have ra := am_star_axis w (whole_real w (data.2.1 p a hp.1 hp.2.1 pa))
  have edge := bin_edge w data fac hp pa path ij
  have read := fun {m N x y z} (hm : rc_count Q e o m)
    (face : BInFace Q e o p (BInPass Q e o G) (BODiv Q e o G) m N x y z) =>
      bin_face w out aux hp ra (rc_succ hi ij) edge hm face
  refine ⟨edge,fun _ hm => ⟨bin_face_exists w out aux hp hm,fun _ _ _ _ => read hm⟩,?_⟩
  intro diff r pow N x y z face
  have first := (bin_threshold w two prime data one path pow).1
  have hr := (tally_input w ((multiplicity_power w prime pow n).1 am_refl)).1
  obtain ⟨xo,ye,pj⟩ := bin_visible w src two prime pow hp diff first face (read hr face)
  refine ⟨xo,ye,pj,?_⟩
  intro b k v rel pv
  have pk := (bin_visible w src two prime pow hp diff first face ⟨v,rel,pv⟩).2.2
  exact (am_cancel w hp.2.1 pk pj).mpr am_refl

#print axioms BInRead
#print axioms bin_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
