import BLongTranspose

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

/-- Test the spacings through the side of the square. -/
def BLongShort (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ b, rc_count Q e o b ∧ ∀ r n v x y, rc_count Q e o r → ¬ SameRow Q r o →
      Within Q e o b r → am_mul Q e o r r n →
      BOScan Q e o (BKAt Q e o G n) o r v →
      am_mul Q e o m v x → am_mul Q e o n n y → Box Q e o x y

/-- Test the remaining spacings by their cofactors through the same side. -/
def BLongTail (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ b, rc_count Q e o b ∧ ∀ r n v x y, rc_count Q e o r → ¬ SameRow Q r o →
      Within Q e o b r → am_mul Q e o r r n →
      BOScan Q e o (BLAt Q e o (BLongAfter Q e o r) G n) o r v →
      am_mul Q e o m v x → am_mul Q e o n n y → Box Q e o x y

/-- When the long spacings pass, the short spacings and the next
    divisor total pass together. Each comparison uses one threshold. -/
theorem blong_square (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (tail : BLongTail Q e o G) :
    BWnSquare Q e o (BODiv Q e o G) ↔ BLongShort Q e o G := by
  have out := bo_sum_data w (bo_repeat_data w data)
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  constructor
  · intro full m hm nm
    obtain ⟨j,hj,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
    have nj := aq_live w pm (ri_two_live w two) nm
    obtain ⟨a,ha,first⟩ := full j hj nj
    obtain ⟨c,hc,last⟩ := tail j hj nj
    obtain ⟨b,hb,after⟩ := bb_middle_after w ha hc
    refine ⟨b,hb,?_⟩
    intro r n v x s hr nr br rr front mv sq
    have hn := count_mul w hr hr rr
    obtain ⟨ar,cr,_⟩ := after r br
    obtain ⟨u,all⟩ := bo_exists w out (rc_null am_refl) hn
    obtain ⟨z,back,vz⟩ := blong_transpose w data hr nr rr all front
    obtain ⟨i,ju,_⟩ := am_total w (cd_axis w hj) u
    obtain ⟨k,jv,_⟩ := am_total w (cd_axis w hj) v
    obtain ⟨l,jz,_⟩ := am_total w (cd_axis w hj) z
    have whole := bo_signed w (bk_at_data w data hn) front
    refine bb_middle_half w two hm pm whole (count_mul w hn hn sq) mv jv ?_
    intro t ss
    exact bq_box_diff w (first r n u i s hr nr ar rr all ju sq)
      (last r n z l s hr nr cr rr back jz sq) (ag_distrib w vz jv jz ju) ss
  intro short m hm nm
  obtain ⟨j,hj,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  have nj := aq_live w pm (ri_two_live w two) nm
  obtain ⟨a,ha,first⟩ := short j hj nj
  obtain ⟨c,hc,last⟩ := tail j hj nj
  obtain ⟨b,hb,after⟩ := bb_middle_after w ha hc
  refine ⟨b,hb,?_⟩
  intro r n u x s hr nr br rr all mu sq
  have hn := count_mul w hr hr rr
  obtain ⟨ar,cr,_⟩ := after r br
  obtain ⟨v,front⟩ := bo_exists w (bk_at_data w data hn) (rc_null am_refl) hr
  obtain ⟨z,back,vz⟩ := blong_transpose w data hr nr rr all front
  obtain ⟨i,ju,_⟩ := am_total w (cd_axis w hj) u
  obtain ⟨k,jv,_⟩ := am_total w (cd_axis w hj) v
  obtain ⟨l,jz,_⟩ := am_total w (cd_axis w hj) z
  refine bb_middle_half w two hm pm (bo_signed w out all) (count_mul w hn hn sq) mu ju ?_
  intro t ss
  exact be_plus w (first r n v k s hr nr ar rr front jv sq)
    (last r n z l s hr nr cr rr back jz sq) (ag_distrib w vz jv jz ju) ss

#print axioms BLongShort
#print axioms BLongTail
#print axioms blong_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
