import BCrReturn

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

/-- Once every positive index through n divides t, only the unit spacing
    survives. Its double total is the original double total at n. -/
theorem biv_end (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (cover : BACovers Q e o n t) (hit : BOTotal Q e o F n v) :
    ∃ u, BKAt Q e o (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) F) n e u ∧
      SameRow Q u v := by
  let R := BSpRough Q e o t (BAOnes Q e)
  have rough := bsp_rough_data w (ba_ones w) ht nt
  have unit := bsp_rough_one w ht nt (show BAOnes Q e e e from am_refl)
  have rest : BOScan Q e o (BLRest Q e o F R n) o n o := by
    refine rc_induct hn (fun i => Within Q e o i n →
      BOScan Q e o (BLRest Q e o F R n) o i o)
      (fun _ io _ => bo_start io am_refl) ?_ (bo_inside w)
    intro i m hi ih im mn
    have hm := rc_succ hi im
    have nm := roc_live w hi im
    refine bo_next hi (ih (within_trans w ⟨e,count_one w,im⟩ mn)) im
      (.inl ⟨cd_zero w hm am_refl,o,?_,(rc_add_zero w am_refl).mpr am_refl⟩)
    rcases hs_row_cases w m e with me|ne
    · exact .inl ⟨me,am_refl⟩
    obtain ⟨p,hp,pm⟩ := count_prime_factor w hm nm ne
    obtain ⟨b,atM⟩ := (bk_at_data w data hn).1 m hm nm
    exact .inr ⟨ne,o,b,.inl ⟨fun keep =>
      keep p hp pm (cd_trans w pm (cover m hm nm mn)),am_refl⟩,atM,am_zero_left⟩
  have left := bds_data w data rough
  have right := bds_data w rough data
  obtain ⟨z,read⟩ := bo_exists w (bo_sum_data w left) (rc_null am_refl) hn
  have vz := (rc_add_zero w am_refl).mp (bds_split w data rough unit hn nn hit rest read)
  obtain ⟨u,atE⟩ := (bk_at_data w right hn).1 e (count_one w) (am_one_live w)
  refine ⟨u,atE,am_rev (am_trans vz (bk_total_prefix w
    (bk_stride w right (count_one w) (am_one_live w)) ?_ read atE))⟩
  intro i a b hi ni _ ia ib
  obtain ⟨c,ic⟩ := right.1 i hi ni
  exact am_trans (bds_flip w data rough i a c hi ni ia ic)
    ((bk_stride w right (count_one w) (am_one_live w)).2.2 i i c b hi ni am_refl
      (.inl ⟨i,hi,am_one_left,ic⟩) ib)

#print axioms biv_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
