import BDsDifference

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

/-- The unweighted row after a new prime exclusion is its own
    difference at that spacing. Repeated prime factors are handled separately. -/
theorem bds_cut (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ht : rc_count Q e o t)
    (pt : am_mul Q e o p t u) (miss : ¬ CountDvd Q e o p t) :
    BSpDiff Q e o p (BSpRough Q e o t (BAOnes Q e)) (BSpRough Q e o u (BAOnes Q e)) := by
  intro n x y z hn _ first mid last
  have test := bsp_avoid_more w hp ht pt n
  rcases mid with ⟨d,hd,pd,read⟩|⟨no,yo⟩
  · have zo := (last.resolve_right (fun h => (test.mp h.1).2 ⟨d,hd,pd⟩)).2
    have ok := bsp_avoid_mul w hp hd pd miss
    refine an_swap w ((rc_add_zero w zo).mpr ?_)
    rcases first with ⟨bad,xo⟩|⟨keep,xe⟩
    · exact am_trans (read.resolve_right (fun h => bad (ok.mpr h.1))).2 (am_rev xo)
    exact am_trans (read.resolve_left (fun h => h.1 (ok.mp keep))).2 (am_rev xe)
  refine (rc_add_zero w yo).mpr ?_
  rcases first with ⟨bad,xo⟩|⟨keep,xe⟩
  · exact am_trans (last.resolve_right (fun h => bad (test.mp h.1).1)).2 (am_rev xo)
  exact am_trans (last.resolve_left (fun h => h.1 (test.mpr ⟨keep,no⟩))).2 (am_rev xe)

/-- Removing any fixed set of prime directions from the spacings in
    the last divisor pass preserves its size test. -/
theorem bds_filter (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (thin : BOThin Q e o (BODiv Q e o F)) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BOThin Q e o (BDsPass Q e o F (BSpRough Q e o t (BAOnes Q e))) := by
  have ones := ba_ones w
  have rough := bsp_rough_data w ones ht nt
  refine bds_agree w (bds_data w rough data) (bds_data w data rough) (bds_flip w rough data) ?_
  refine count_prime_induction w ht nt
    (fun i => BOThin Q e o (BDsPass Q e o (BSpRough Q e o i (BAOnes Q e)) F)) ?_ ?_
  · intro i ie
    have hi := count_move w (count_one w) (am_rev ie)
    have ni := fun io => am_one_live w (am_trans (am_rev ie) io)
    have src := bds_data w (bsp_rough_data w ones hi ni) data
    refine bds_agree w (bo_repeat_data w data) src ?_ thin
    intro n x y hn nn read pass
    have std := bds_data w ones data
    obtain ⟨z,line⟩ := std.1 n hn nn
    have xz := am_rev (ba_fold_column w data hn nn (bo_inside w) line read)
    refine am_trans xz (bds_change w (bsp_rough_data w ones hi ni) data ?_ n z y hn nn line pass)
    rintro d a b _ _ ae (⟨no,_⟩|⟨_,be⟩)
    · exact (no (fun p hp pd pi' => bsp_avoid_unit w d p hp pd (cd_move w pi' am_refl ie))).elim
    exact am_trans ae (am_rev be)
  intro p i j hp hi ni prev pi'
  have old := bsp_rough_data w ones hi ni
  have new := bsp_rough_data w ones (count_mul w hp.1 hi pi') (aq_live w pi' hp.2.1 ni)
  rcases cd_decide w hp.1 hi with hit|miss
  · exact bds_agree w (bds_data w old data) (bds_data w new data)
      (bds_change w new data (fun n a b hn nn l r =>
        am_rev (bsp_rough_dup w ones hp hi pi' hit n b a hn nn r l))) prev
  exact bsp_diff_forward w (bds_data w old data) (bds_data w new data) hp
    (bds_diff w old new data hp (bds_cut w hp hi pi' miss)) prev

#print axioms bds_cut
#print axioms bds_filter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
