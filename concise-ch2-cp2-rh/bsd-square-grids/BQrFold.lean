import BQrTerm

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

/-- Sum the existing weighted spacings at the endpoint. The left
    summand contains every intersection using primes through r. -/
theorem bqr_fold (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fac : BBFactors Q e o G)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (cover : BACovers Q e o r t)
    (hn : rc_count Q e o n) (nz : Within Q e o n z) (full : BOTotal Q e o G n x) :
    ∃ a b, BOTotal Q e o (BFsKeep Q o (BFsInside Q e o t) G) n a ∧
      BOScan Q e o (BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t) G) n) o n b ∧ IntrinsicSum Q a b x := by
  have ok := bfs_inside w ht
  have left := bfs_keep w data ok
  have rest := bfs_keep w data (bfs_neg ok)
  have right := bfs_keep w data (bqr_test w ht nt)
  have zero : rc_count Q e o o := rc_null am_refl
  obtain ⟨a,sa⟩ := bo_exists w (bo_sum_data w left) zero hn
  obtain ⟨v,rv⟩ := bo_exists w (bo_sum_data w rest) zero hn
  obtain ⟨b,pb⟩ := bo_exists w (bo_sum_data w (bds_data w data right)) zero hn
  have vb := bk_total_prefix w (bds_data w data right)
    (fun _ _ _ hd nd dn => bqr_term w data fac hr rr ht nt cover hd nd (within_trans w dn nz)) rv pb
  have av := (bfs_totals w left rest data (bfs_add w data ok)).1 n a v x sa rv full
  exact ⟨a,b,sa,bds_fold w data right hn pb,(ag_rows w am_refl vb am_refl).mp av⟩

/-- Keep the common factor i outside the scan. Only comparisons up
    to this endpoint are used. -/
theorem bqr_sum (w : rw_marked Q e o f M D P)
    (mid : BOData Q e o G) (out : BOData Q e o H) (hi : rc_count Q e o i)
    (row : ∀ d a b c v, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o d n →
      F d a → G d b → H d c → am_mul Q e o i b v → IntrinsicSum Q a v c)
    (first : BOScan Q e o F o n x) (second : BOScan Q e o G o n y)
    (last : BOScan Q e o H o n z) (iy : am_mul Q e o i y u) : IntrinsicSum Q x u z := by
  refine first (fun d a => Within Q e o d n → ∀ b c v, BOScan Q e o G o d b →
    BOScan Q e o H o d c → am_mul Q e o i b v → IntrinsicSum Q a v c)
    ?_ ?_ (bo_inside w) y z u second last iy
  · intro d a do' ao _ b c v old new ib
    exact (rc_add_zero w ((am_zero w ib).mpr (.inr (bk_empty w do' old)))).mpr
      (am_trans ao (am_rev (bk_empty w do' new)))
  intro d m a a₁ hd prev dm step mn b c v old new ib
  have hm := rc_succ hd dm
  have nm := roc_live w hd dm
  obtain ⟨_,l,ml,al⟩ := step.resolve_right (fun no => no.1 (cd_zero w hm am_refl))
  obtain ⟨j,mj⟩ := mid.1 m hm nm
  obtain ⟨k,mk⟩ := out.1 m hm nm
  obtain ⟨s,gs⟩ := bo_exists w mid (rc_null am_refl) hd
  obtain ⟨t,ht⟩ := bo_exists w out (rc_null am_refl) hd
  obtain ⟨p,ip,_⟩ := am_total w (cd_axis w hi) s
  obtain ⟨q,iq,_⟩ := am_total w (cd_axis w hi) j
  exact bp_grid w (prev (within_trans w ⟨e,count_one w,dm⟩ mn) s t p gs ht ip)
    (row m l j k q hm nm mn ml mj mk iq) (bk_next w out hd dm ht mk new)
    al (ag_distrib w (bk_next w mid hd dm gs mj old) ip iq ib)

#print axioms bqr_fold
#print axioms bqr_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
