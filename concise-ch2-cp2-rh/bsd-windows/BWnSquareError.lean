import BWnChord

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

/-- If u² ≤ p i, a chord estimate at p m pays for every partial
    deviation at scale m against the square of the right endpoint i. -/
theorem bwn_square_error (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (chord : BWnChord Q e o G) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ c, rc_count Q e o c ∧ ∀ z u i r, rc_count Q e o z → rc_count Q e o u →
      Within Q e o c u → IntrinsicSum Q z u i → am_mul Q e o i i r →
      (∀ x y, am_mul Q e o u u x → am_mul Q e o p i y → Within Q e o x y) →
      ∀ j t a b d h l v x, rc_count Q e o j → Within Q e o j u → IntrinsicSum Q z j t →
        BOScan Q e o G o z a → BOTotal Q e o G z b → BOTotal Q e o G t d →
        am_mul Q e o j a h → IntrinsicSum Q b h l → IntrinsicSum Q l v d →
        am_mul Q e o m v x → Box Q e o x r := by
  obtain ⟨k,hk,pm⟩ := cd_mul w hp hm
  obtain ⟨c,hc,late⟩ := chord k hk (aq_live w pm np nm)
  refine ⟨c,hc,?_⟩
  intro z u i r hz hu cu zu ii width
  have hi := count_add w hz hu zu
  have hr := count_mul w hi hi ii
  obtain ⟨A,_,uu⟩ := cd_mul w hu hu
  obtain ⟨B,_,pi⟩ := cd_mul w hp hi
  obtain ⟨C,hC,ui⟩ := cd_mul w hu hi
  obtain ⟨D',_,Cu⟩ := cd_mul w hC hu
  obtain ⟨E',_,pr⟩ := cd_mul w hp hr
  have DE := be_mono w hi (width A B uu pi)
    (bhc_assoc w (aq_comm w ui (cd_axis w hi)) uu Cu) (packet_commute w pi ii pr)
  intro j t a b d h l v x hj ju zj slope left right ja bh lv mv
  obtain ⟨Y,_,Cj⟩ := cd_mul w hC hj
  obtain ⟨X',kv,_⟩ := am_total w (cd_axis w hk) v
  have err := late z u i j t a b d h l v X' C Y hz hu cu zu hj ju zj
    slope left right ja bh lv kv ui Cj
  have hL := whole_add w (bo_signed w (bo_sum_data w data) left)
    (whole_mul w (.inl hj) (bo_signed w data slope) ja) bh
  have hv := bpo_diff w (bo_signed w (bo_sum_data w data) right) hL (an_swap w lv)
  exact be_drop w hp np hr (whole_mul w (.inl hm) hv mv) (bhc_assoc w pm mv kv) pr
    (be_extent w (within_trans w (be_mono w hC ju Cj Cu) DE) err)

#print axioms bwn_square_error
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
