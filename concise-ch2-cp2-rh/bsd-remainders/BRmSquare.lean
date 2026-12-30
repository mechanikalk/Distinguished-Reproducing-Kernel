import BRmJoin
import BRmAbsolute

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

/-- Compare the returned square test before and after deleting all
    the last blocks. The signed complete blocks are retained. -/
theorem brm_square (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (small : BCrSmall Q e o (BODiv Q e o G)) :
    BWnSquare Q e o (BODiv Q e o G) ↔
    ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      ∃ b, rc_count Q e o b ∧ ∀ r n a u l x s, rc_count Q e o r → ¬ SameRow Q r o →
        Within Q e o b r → am_mul Q e o r r n →
        BOScan Q e o (BFsKeep Q o
        (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) (BKAt Q e o G n)) o n a →
        BOScan Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmPast Q e o (BODiv Q e o G) n)) o n u →
        IntrinsicSum Q a u l → am_mul Q e o m l x → am_mul Q e o n n s → Box Q e o x s := by
  have out := bo_repeat_data w data
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  constructor
  · intro test m hm nm
    obtain ⟨k,hk,pm⟩ := cd_mul w hp hm
    have nk := aq_live w pm np nm
    obtain ⟨b,hb,late⟩ := test k hk nk
    obtain ⟨d,hd,edge⟩ := brm_absolute w out small hk nk
    obtain ⟨t,ht,both⟩ := bb_middle_after w hb hd
    refine ⟨t,ht,?_⟩
    intro r n a u l x s hr nr tr rr first old au ml sq
    have hn := count_mul w hr hr rr
    obtain ⟨br,dr,_⟩ := both r tr
    obtain ⟨g,full⟩ := bo_exists w (bo_sum_data w out) (rc_null am_refl) hn
    obtain ⟨hl,y,c,mag,ly,box⟩ := brm_rest w data hr rr hn (bo_inside w) full first old au
    obtain ⟨L,kl,_⟩ := am_total w (cd_axis w hk) l
    obtain ⟨Y,ky,_⟩ := am_total w (cd_axis w hk) y
    obtain ⟨C',kc,_⟩ := am_total w (cd_axis w hk) c
    obtain ⟨U,kg,_⟩ := am_total w (cd_axis w hk) g
    have dn := within_trans w dr (count_square_bound w hr rr)
    have abs := edge r n n c C' s hr dr rr hn dn (bo_inside w) mag kc sq
    refine bb_middle_half w two hm pm hl (count_mul w hn hn sq) ml kl ?_
    intro v ss
    exact bq_box_diff w (late r n g U s hr nr br rr full kg sq)
      (be_extent w (bk_upper w abs) (bq_box_mul w (be_self w hk) box ky kc))
      (ag_distrib w ly kl ky kg) ss
  intro test m hm nm
  obtain ⟨k,hk,pm⟩ := cd_mul w hp hm
  have nk := aq_live w pm np nm
  obtain ⟨b,hb,late⟩ := test k hk nk
  obtain ⟨d,hd,edge⟩ := brm_absolute w out small hk nk
  obtain ⟨t,ht,both⟩ := bb_middle_after w hb hd
  refine ⟨t,ht,?_⟩
  intro r n g x s hr nr tr rr full mg sq
  have hn := count_mul w hr hr rr
  obtain ⟨br,dr,_⟩ := both r tr
  obtain ⟨a,_,u,y,c,l,first,_,old,_,mag,_,au,ly,box,_⟩ :=
    brm_join w data hr rr hn (bo_inside w) full
  obtain ⟨L,kl,_⟩ := am_total w (cd_axis w hk) l
  obtain ⟨Y,ky,_⟩ := am_total w (cd_axis w hk) y
  obtain ⟨C',kc,_⟩ := am_total w (cd_axis w hk) c
  obtain ⟨U,kg,_⟩ := am_total w (cd_axis w hk) g
  have dn := within_trans w dr (count_square_bound w hr rr)
  have abs := edge r n n c C' s hr dr rr hn dn (bo_inside w) mag kc sq
  refine bb_middle_half w two hm pm (bo_signed w (bo_sum_data w out) full)
    (count_mul w hn hn sq) mg kg ?_
  intro v ss
  exact be_plus w (late r n a u l L s hr nr br rr first old au kl sq)
    (be_extent w (bk_upper w abs) (bq_box_mul w (be_self w hk) box ky kc))
    (ag_distrib w ly kl ky kg) ss

#print axioms brm_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
