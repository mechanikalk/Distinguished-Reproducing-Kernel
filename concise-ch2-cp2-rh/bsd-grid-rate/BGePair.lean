import BGeScale
import BGeFresh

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

/-- One pair of rates for consecutive passes on the same support.
    The two multipliers are the period and its coprime count. -/
def BGePair (Q : X → X → Prop) (e o t m : X) (G : X → X → Prop) : Prop :=
  ∃ a b v u, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ rc_count Q e o b ∧ ¬ SameRow Q b o ∧
    am_mul Q e o t a v ∧ am_mul Q e o m b u ∧
    BGeRead Q e o (BFsInside Q e o t) G a b ∧
    BGeRead Q e o (BFsInside Q e o t) (BODiv Q e o G) v u

theorem bge_power (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (ij : IntrinsicSum Q i e j)
    (px : rpow_at Q e o p i x) (py : rpow_at Q e o p j y) : am_mul Q e o p x y := by
  obtain ⟨z,_,pz⟩ := cd_mul w hp (bmo_count w hp px)
  exact am_move w pz am_refl am_refl (rpow_unique w (rpow_succ px ij pz) py)

/-- A prime already present repeats the whole period, including
    the coprime positions. It leaves both readings unchanged. -/
theorem bge_dup (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (ht : rc_count Q e o t) (hm : rc_count Q e o m)
    (hp : CountPrime Q e o p) (pt : am_mul Q e o p t q) (pm : am_mul Q e o p m n)
    (hit : CountDvd Q e o p t) (pair : BGePair Q e o t m G) : BGePair Q e o q n G := by
  obtain ⟨a,b,v,u,ha,na,hb,nb,ta,mb,first,next⟩ := pair
  have hv := count_mul w ht ha ta
  have hu := count_mul w hm hb mb
  obtain ⟨x,_,pv⟩ := cd_mul w hp.1 hv
  obtain ⟨y,_,pu⟩ := cd_mul w hp.1 hu
  have qa := aq_comm w (packet_commute w pt (aq_comm w ta (cd_axis w ha)) pv)
    (cd_axis w (count_mul w hp.1 ht pt))
  have ok := bfs_inside w ht
  have out := bo_repeat_data w data
  have left := bge_agree w (bfs_keep w data ok) (bfs_dup w data hp ht pt hit) first
  have right := bge_agree w (bfs_keep w out ok) (bfs_dup w out hp ht pt hit) next
  exact ⟨a,b,x,y,ha,na,hb,nb,qa,
    aq_comm w (packet_commute w pm (aq_comm w mb (cd_axis w hb)) pu)
      (cd_axis w (count_mul w hp.1 hm pm)),left,bge_scale w hu hp.1 pv pu right⟩

#print axioms BGePair
#print axioms bge_power
#print axioms bge_dup
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
