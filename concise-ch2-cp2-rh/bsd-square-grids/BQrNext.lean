import BQrPass
import BQrBound
import BQrCover
import BQrRemove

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

/-- Under the current layer's estimate we can delete every fresh prime
    spacing from the next square test, uniformly in the returned square.
    The omitted spacings are exactly those used in the depth increment. -/
theorem bqr_next (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (thin : BOThin Q e o G) :
    BWnSquare Q e o (BODiv Q e o G) ↔
    ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      ∃ b, rc_count Q e o b ∧ ∀ r n v x y, rc_count Q e o r → ¬ SameRow Q r o →
        Within Q e o b r → am_mul Q e o r r n →
        BOScan Q e o (BFsKeep Q o (fun d => ¬ (CountPrime Q e o d ∧ ¬ Within Q e o d r)) (BKAt Q e o G n)) o n v →
        am_mul Q e o m v x → am_mul Q e o n n y → Box Q e o x y := by
  have out := bo_sum_data w (bo_repeat_data w data)
  have part := fun n t (hn : rc_count Q e o n) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) =>
    bo_exists w (bl_at_data w data (bfs_keep w (ba_ones w) (bqr_test w ht nt)) hn) (rc_null am_refl) hn
  constructor
  · intro full m hm nm
    obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
    obtain ⟨j,hj,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
    have nj := aq_live w pm (ri_two_live w two) nm
    obtain ⟨a,ha,small⟩ := bqr_bound w data thin hj nj
    obtain ⟨b,hb,late⟩ := full j hj nj
    obtain ⟨l,hl,after⟩ := bb_middle_after w ha hb
    refine ⟨l,hl,?_⟩
    intro r n v x y hr nr lr rr raw mv sq
    obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
    have read := (bqr_rest w hr rr cover only (bo_inside w)).mpr raw
    obtain ⟨ar,br,_⟩ := after r lr
    have hn := count_mul w hr hr rr
    have an := within_trans w ar (count_square_bound w hr rr)
    obtain ⟨u,left⟩ := part n t hn ht nt
    obtain ⟨s,total⟩ := bo_exists w out (rc_null am_refl) hn
    obtain ⟨c,ju,_⟩ := am_total w (cd_axis w hj) u
    obtain ⟨d,jv,_⟩ := am_total w (cd_axis w hj) v
    obtain ⟨k,js,_⟩ := am_total w (cd_axis w hj) s
    have whole := bo_signed w (bfs_keep w (bk_at_data w data hn) (bfs_neg (bqr_test w ht nt))) read
    have uv := bqr_pass w data ht nt hn left read total
    refine bb_middle_half w two hm pm whole (count_mul w hn hn sq) mv jv ?_
    intro h yy
    exact bq_box_diff w (late r n s k y hr nr br rr total js sq)
      (small r n t n u c y hr ar rr ht nt cover hn an (bo_inside w) left ju sq)
      (ag_distrib w (an_swap w uv) jv ju js) yy
  intro rest m hm nm
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨j,hj,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  have nj := aq_live w pm (ri_two_live w two) nm
  obtain ⟨a,ha,small⟩ := bqr_bound w data thin hj nj
  obtain ⟨b,hb,late⟩ := rest j hj nj
  obtain ⟨l,hl,after⟩ := bb_middle_after w ha hb
  refine ⟨l,hl,?_⟩
  intro r n s x y hr nr lr rr total ms sq
  obtain ⟨ar,br,_⟩ := after r lr
  have hn := count_mul w hr hr rr
  have an := within_trans w ar (count_square_bound w hr rr)
  obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
  obtain ⟨u,left⟩ := part n t hn ht nt
  obtain ⟨v,read⟩ := bo_exists w (bfs_keep w (bk_at_data w data hn) (bfs_neg (bqr_test w ht nt)))
    (rc_null am_refl) hn
  obtain ⟨c,ju,_⟩ := am_total w (cd_axis w hj) u
  obtain ⟨d,jv,_⟩ := am_total w (cd_axis w hj) v
  obtain ⟨k,js,_⟩ := am_total w (cd_axis w hj) s
  have uv := bqr_pass w data ht nt hn left read total
  refine bb_middle_half w two hm pm (bo_signed w out total) (count_mul w hn hn sq) ms js ?_
  intro h yy
  exact be_plus w (small r n t n u c y hr ar rr ht nt cover hn an (bo_inside w) left ju sq)
    (late r n v d y hr nr br rr ((bqr_rest w hr rr cover only (bo_inside w)).mp read) jv sq)
    (ag_distrib w uv ju jv js) yy

#print axioms bqr_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
