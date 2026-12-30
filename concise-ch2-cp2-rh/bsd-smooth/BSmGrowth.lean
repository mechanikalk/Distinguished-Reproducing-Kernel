import BSmOuter
import BSmAbsolute
import BSmPacket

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

/-- If the next pass fades, one cutoff handles the spacing scan over
    small primes and the sum of the magnitudes of the individual
    large prime contributions at every prefix through the square. -/
theorem bsm_growth (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (thin : BOThin Q e o (BODiv Q e o G)) :
    ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      ∃ b, rc_count Q e o b ∧
        ∀ r z n a v x y s, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
          rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → Within Q e o n z →
          BOScan Q e o (BFsKeep Q o
            (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) (BKAt Q e o G n)) o n a →
          BOScan Q e o (BSmSize Q e o (BLAt Q e o (BODiv Q e o G)
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o n v →
          am_mul Q e o m a x → am_mul Q e o m v y → am_mul Q e o n n s →
          Box Q e o x s ∧ Box Q e o y s := by
  intro m hm nm
  have out := bo_repeat_data w data
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨j,hj,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  have nj := aq_live w pm (ri_two_live w two) nm
  obtain ⟨c,hc,late⟩ := thin j hj nj
  obtain ⟨d,hd,small⟩ := bqr_bound w out thin hj nj
  obtain ⟨k,hk,absolute⟩ := bsm_absolute w out thin hm nm
  obtain ⟨l,hl,after⟩ := bb_middle_after w hc hd
  obtain ⟨b,hb,final⟩ := bb_middle_after w hl hk
  refine ⟨b,hb,?_⟩
  intro r z n a v x y s hr br rr hn nn bn nz left right ma mv sq
  obtain ⟨lr,kr,_⟩ := final r br
  obtain ⟨ln,kn,_⟩ := final n bn
  obtain ⟨_,dr,_⟩ := after r lr
  obtain ⟨cn,dn,_⟩ := after n ln
  refine ⟨?_,absolute r z n v y s hr kr rr hn kn nz right mv sq⟩
  obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
  have coeff := bfs_keep w (ba_ones w) (bqr_test w ht nt)
  obtain ⟨u,prime⟩ := bo_exists w (bl_at_data w out coeff hn) (rc_null am_refl) hn
  obtain ⟨g,full⟩ := bo_exists w (bo_sum_data w out) (rc_null am_refl) hn
  have au := bsm_transfer w data hr rr hn nz left ((bqr_weight w hr rr cover only nz).mp prime) full
  obtain ⟨h,ju,_⟩ := am_total w (cd_axis w hj) u
  obtain ⟨q,jg,_⟩ := am_total w (cd_axis w hj) g
  obtain ⟨i,ja,_⟩ := am_total w (cd_axis w hj) a
  have whole := bo_signed w (bfs_keep w (bk_at_data w data hn) (bsm_test w hr)) left
  refine bb_middle_half w two hm pm whole (count_mul w hn hn sq) ma ja ?_
  intro f ss
  exact bq_box_diff w (late n g q s hn nn cn full jg sq)
    (small r z t n u h s hr dr rr ht nt cover hn dn nz prime ju sq)
    (ag_distrib w au ja ju jg) ss

/-- Conversely only the two estimates at the square itself are needed
    for the square test. Existence of both scans is proved here. -/
theorem bsm_square (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (test : ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      ∃ b, rc_count Q e o b ∧
        ∀ r n a v x y s, rc_count Q e o r → ¬ SameRow Q r o → Within Q e o b r → am_mul Q e o r r n →
          BOScan Q e o (BFsKeep Q o
            (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) (BKAt Q e o G n)) o n a →
          BOScan Q e o (BSmSize Q e o (BLAt Q e o (BODiv Q e o G)
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o n v →
          am_mul Q e o m a x → am_mul Q e o m v y → am_mul Q e o n n s →
          Box Q e o x s ∧ Box Q e o y s) :
    BWnSquare Q e o (BODiv Q e o G) := by
  intro m hm nm
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨j,hj,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  obtain ⟨b,hb,late⟩ := test j hj (aq_live w pm (ri_two_live w two) nm)
  refine ⟨b,hb,?_⟩
  intro r n g x s hr nr br rr full mg sq
  have hn := count_mul w hr hr rr
  obtain ⟨a,left⟩ := bo_exists w (bfs_keep w (bk_at_data w data hn) (bsm_test w hr))
    (rc_null am_refl) hn
  obtain ⟨u,v,prime,right,box⟩ := bsm_packet w data hr rr hn (bo_inside w)
  have au := bsm_transfer w data hr rr hn (bo_inside w) left prime full
  obtain ⟨c,ja,_⟩ := am_total w (cd_axis w hj) a
  obtain ⟨d,jv,_⟩ := am_total w (cd_axis w hj) v
  obtain ⟨k,ju,_⟩ := am_total w (cd_axis w hj) u
  obtain ⟨l,jg,_⟩ := am_total w (cd_axis w hj) g
  obtain ⟨small,abs⟩ := late r n a v c d s hr nr br rr left right ja jv sq
  have whole := bo_signed w (bo_sum_data w (bo_repeat_data w data)) full
  refine bb_middle_half w two hm pm whole (count_mul w hn hn sq) mg jg ?_
  intro f ss
  exact be_plus w small (be_extent w (bk_upper w abs) (bq_box_mul w (be_self w hj) box ju jv))
    (ag_distrib w au ja ju jg) ss

#print axioms bsm_growth
#print axioms bsm_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
