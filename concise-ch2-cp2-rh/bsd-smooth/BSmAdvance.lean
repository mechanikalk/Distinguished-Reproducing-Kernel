import BSmPair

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

/-- One and the same point and earlier family must work throughout
    the returned squares. The change in the two signed scans is the
    full contribution of spacings carrying any large prime. -/
theorem bsm_advance (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BUAdvance Q e o A B i ↔
    ∃ C H a c b, rc_count Q e o b ∧ BUPoint Q e o A B a c ∧
      ∀ r z n v x, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
        rc_count Q e o n → Within Q e o n z →
        BOScan Q e o (BFsKeep Q o
            (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v →
        BOScan Q e o (BLAt Q e o (BODiv Q e o G)
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o (BODiv Q e o G))) n) o n x →
        ∃ u, IntrinsicSum Q x v u ∧
          BOScan Q e o (BLAt Q e o (BODiv Q e o G)
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (fun p y => ¬ CountDvd Q e o p h ∧
              ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
                CountRead Q e o (BVLeft Q e o A B p H) m y s)) n) o n u ∧
          BOScan Q e o (BLAt Q e o (BODiv Q e o G)
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (fun p y => ¬ CountDvd Q e o p h ∧
              ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m (BUSpan Q e o A B C a) (BVInsert Q H a c) ∧
                CountRead Q e o (BVLeft Q e o A B p (BVInsert Q H a c)) m y s)) n) o n x := by
  have src := (bu_reading w hA hB mask).1
  have hi := (bo_layer w src path).1
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  constructor
  · rintro ⟨C,a,chain,⟨c,pt⟩,interval⟩
    have free := (bu_interval w (bu_closed w chain).2 ⟨c,pt⟩).mpr interval
    obtain ⟨H,pick⟩ := bv_pick chain
    have more : BVPick Q e o A B j (BUSpan Q e o A B C a) (BVInsert Q H a c) :=
      fun R start step => step i j C H a c (pick R start step) ij pt free
    obtain ⟨b,hb,both⟩ := (bsm_pair w sol ee kc lc hA hB mask nh path ij
      (C:=C) (H:=H) (a:=a) (c:=c)).mp ⟨pick,more⟩
    exact ⟨C,H,a,c,b,hb,pt,both⟩
  rintro ⟨C,H,a,c,b,hb,_,both⟩
  have pair := (bsm_pair w sol ee kc lc hA hB mask nh path ij
    (C:=C) (H:=H) (a:=a) (c:=c)).mpr ⟨b,hb,both⟩
  exact (bu_advance w hi ij).mp ⟨_,(bv_forget w pair.2).1⟩

#print axioms bsm_advance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
