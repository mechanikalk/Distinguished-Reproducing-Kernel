import BDsCost
import BDsSparse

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

/-- Reversing the signed scale on every spacing after the first gives
    the original total back from the filtered one. -/
theorem bds_reverse (w : rw_marked Q e o f M D P)
    (kj : IntrinsicSum Q k j o) (uv : IntrinsicSum Q u v t)
    (ku : am_mul Q e o k u x) (kt : am_mul Q e o k t y)
    (jv : am_mul Q e o j v z) : IntrinsicSum Q y z x := by
  obtain ⟨a,kv,_⟩ := am_total w (ad_axis w ku) v
  exact ro_back w (ag_distrib w uv ku kv kt)
    (ad_right w (an_group w) kj kv jv am_zero_left)

/-- An upper bound for the cost after doubling. Both count scans
    and signed scans are at the original endpoint n. -/
theorem bds_budget (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e p) (hc : rc_count Q e o c)
    (hn : rc_count Q e o n) (hu : rc_count Q e o u)
    (pc : am_mul Q e o p c d) (du : am_mul Q e o d u a) (an' : Within Q e o a n)
    (cn : am_mul Q e o c n l) (lu : am_mul Q e o l u v)
    (pz : am_mul Q e o p z y) (zv : Within Q e o z v)
    (nn : am_mul Q e o n n s) : Within Q e o y s := by
  obtain ⟨b,_,cu⟩ := cd_mul w hc hu
  have pa := bhc_assoc w pc cu du
  have nb := bhc_assoc w (aq_comm w cn (cd_axis w hn)) cu lu
  obtain ⟨r,_,na⟩ := cd_mul w hn (count_mul w (count_mul w (rc_succ (count_one w) two) hc pc) hu du)
  exact within_trans w (be_mono w (rc_succ (count_one w) two) zv pz
    (packet_commute w nb pa na)) (be_mono w hn an' na nn)

/-- Apply the test at twice the magnitude, with either orientation. -/
theorem bds_orient (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m)
    (km : SameRow Q k m ∨ IntrinsicSum Q k m o)
    (pm : am_mul Q e o p m a) (cp : rc_count Q e o p)
    (kt : am_mul Q e o k t y) (py' : am_mul Q e o p y b)
    (atT : am_mul Q e o a t v) (box : Box Q e o v s) : Within Q e o b s := by
  obtain ⟨j,mt,_⟩ := am_total w (cd_axis w hm) t
  have pj := bhc_assoc w pm mt atT
  rcases km with eq|neg
  · exact bk_upper w (bo_box w (am_congr w pj py' am_refl
      (am_congr w mt kt (am_rev eq) am_refl)) box)
  have jy := ad_right w (an_group w) (an_swap w neg) mt kt am_zero_left
  exact bk_upper w (be_neg w (ag_distrib w jy pj py' (am_zero_right w (cd_axis w cp))) box)

#print axioms bds_reverse
#print axioms bds_budget
#print axioms bds_orient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
