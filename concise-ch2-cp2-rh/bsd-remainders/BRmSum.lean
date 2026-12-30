import BRmParts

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

/-- The same prime test is applied to both parts of each spacing. -/
theorem brm_entry (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hn : rc_count Q e o n)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (past : BFsKeep Q o C (BRmPast Q e o G n) d x)
    (last : BFsKeep Q o C (BRmEnd Q e o G n) d y)
    (read : BLAt Q e o G (BFsKeep Q o C (BAOnes Q e)) n d z) : IntrinsicSum Q x y z := by
  obtain ⟨a,b,da,db,ab⟩ := read
  rcases da with ⟨yes,ae⟩|⟨no,ao⟩
  · obtain ⟨u,v,du,dv,uv⟩ := brm_parts w data hn hd nd db
    have ok := brm_data w data hn
    have ux := ok.1.2.2 d d u x hd nd am_refl du (past.resolve_right (fun h => h.1 yes)).2
    have vy := ok.2.2.2 d d v y hd nd am_refl dv (last.resolve_right (fun h => h.1 yes)).2
    exact (ag_rows w ux vy (am_rev (am_congr w ab am_one_left ae am_refl))).mp uv
  have xo := (past.resolve_left (fun h => no h.1)).2
  have yo := (last.resolve_left (fun h => no h.1)).2
  exact (rc_add_zero w yo).mpr (am_trans xo (am_rev ((am_zero w ab).mpr (.inl ao))))

/-- Both signed scans exist on exactly the primes in (r,n].
    The last scan is bounded by the sum of its magnitudes. -/
theorem brm_sum (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (hn : rc_count Q e o n) (nz : Within Q e o n z)
    (read : BOScan Q e o (BLAt Q e o G
      (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n) o n x) :
    ∃ a b c, BOScan Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmPast Q e o G n)) o n a ∧
      BOScan Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmEnd Q e o G n)) o n b ∧
      BOScan Q e o (BSmSize Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmEnd Q e o G n))) o n c ∧
      IntrinsicSum Q a b x ∧ Box Q e o b c := by
  obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
  have ok := bqr_test w ht nt
  have src := brm_data w data hn
  have left := bfs_keep w src.1 ok
  have right := bfs_keep w src.2 ok
  have out := bl_at_data w data (bfs_keep w (ba_ones w) ok) hn
  obtain ⟨a,old⟩ := bo_exists w left (rc_null am_refl) hn
  obtain ⟨b,last⟩ := bo_exists w right (rc_null am_refl) hn
  obtain ⟨c,mag,box⟩ := bsm_size w right last
  have full := (bqr_weight w hr rr cover only nz).mpr read
  have eq := bk_sum w right out (fun _ _ _ _ => brm_entry w data hn) old last full
  refine ⟨a,b,c,?_,?_,?_,eq,box⟩
  · exact bqr_scan w (fun _ _ hd nd dn => bqr_keep
      (bqr_outside w hr rr cover only hd nd (within_trans w dn nz))) old
  · exact bqr_scan w (fun _ _ hd nd dn => bqr_keep
      (bqr_outside w hr rr cover only hd nd (within_trans w dn nz))) last
  refine bqr_scan w ?_ mag
  rintro i y hi ni sn ⟨hy,v,iv,sign⟩
  exact ⟨hy,v,bqr_keep (bqr_outside w hr rr cover only hi ni (within_trans w sn nz)) iv,sign⟩

/-- All presentations of the complete blocks have the same sum. -/
theorem brm_same (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (hn : rc_count Q e o n) (nz : Within Q e o n z)
    (left : BOScan Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmPast Q e o G n)) o n a)
    (right : BOScan Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmPast Q e o G n)) o n b) :
    SameRow Q a b := by
  obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
  have test := bfs_keep w (brm_data w data hn).1 (bqr_test w ht nt)
  exact bk_same w test
    (bqr_scan w (fun _ _ hd nd dn => bqr_keep
      (bqr_outside w hr rr cover only hd nd (within_trans w dn nz)).symm) left)
    (bqr_scan w (fun _ _ hd nd dn => bqr_keep
      (bqr_outside w hr rr cover only hd nd (within_trans w dn nz)).symm) right)

#print axioms brm_entry
#print axioms brm_sum
#print axioms brm_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
