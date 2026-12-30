import BWnRoot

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

/-- The successor of the greatest fitting count covers the endpoint. -/
theorem bwn_next (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (root : BWnRoot Q e o n r) (rj : IntrinsicSum Q r e j)
    (jj : am_mul Q e o j j s) : Within Q e o n s := by
  have hj := rc_succ root.1 rj
  rcases bds_bound w (.inl hn) (count_mul w hj hj jj) with sn|ns
  · obtain ⟨a,ha,_,sa⟩ := sn
    exact (read_no_back w ⟨e,count_one w,am_one_live w,rj⟩
      (root.2.2 j s hj jj ⟨a,ha,sa⟩)).elim
  exact ns

theorem bwn_root_le (w : rw_marked Q e o f M D P) (_hn : rc_count Q e o n)
    (root : BWnRoot Q e o n r) : Within Q e o r n := by
  obtain ⟨q,rr,qn⟩ := root.2.1
  exact within_trans w (count_square_bound w root.1 rr) qn

#print axioms bwn_next
#print axioms bwn_root_le
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
