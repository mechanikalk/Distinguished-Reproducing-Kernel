import BAmCap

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

/-- Each late ordinate c permits every multiplier z with z c ≤ p.
    The bound on c is independent of the spacing and of z. -/
theorem bam_gain (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (small : BCrSmall Q e o G) :
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ p n c a v z d x y s,
        rc_count Q e o p → ¬ SameRow Q p o → Within Q e o b c → rc_count Q e o n →
        CountDivision Q e o p n c a → BKAt Q e o G n p v →
        rc_count Q e o z → am_mul Q e o z c d → Within Q e o d p →
        am_mul Q e o k v x → am_mul Q e o z x y → am_mul Q e o n n s → Box Q e o y s := by
  intro k hk nk
  obtain ⟨b,hb,all⟩ := bam_cap w data small hk nk
  refine ⟨b,hb,?_⟩
  intro p n c a v z d x y s hp np bc hn div obs hz zc dp kv zx nn
  obtain ⟨u,unit⟩ := (bk_at_data w (ba_ones w) hn).1 p hp np
  obtain ⟨hu,t,pu,ts⟩ := ba_triangle w hp np hn nn unit
  obtain ⟨r,_,cu⟩ := cd_mul w div.1 hu
  obtain ⟨l,_,du⟩ := cd_mul w (count_mul w hz div.1 zc) hu
  have lt := be_mono w hu dp (aq_comm w du (cd_axis w hu)) (aq_comm w pu (cd_axis w hu))
  have base := all p c n v u x r a hp np bc hn div obs unit kv cu
  exact be_extent w (within_trans w lt ts)
    (bq_box_mul w (be_self w hz) base zx (bhc_assoc w zc cu du))

#print axioms bam_gain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
