import BPgPrime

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

/-- The primes present before the exclusion was enlarged from t to g
    and absent afterwards. -/
def BPgBlock (Q : X → X → Prop) (e o t g : X) : X → X → Prop :=
  BFsKeep Q o (fun p => ¬ BPgPrime Q e o g p) (BPgUnit Q e o t)

theorem bpg_block (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t) (hg : rc_count Q e o g) :
    BOData Q e o (BPgBlock Q e o t g) :=
  bfs_keep w (bpg_unit w ht) (bfs_neg (bpg_test w hg))

theorem bpg_block_pos (w : rw_marked Q e o f M D P) (p x : X)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (read : BPgBlock Q e o t g p x) : rc_count Q e o x :=
  read.elim (fun hit => bpg_pos w p x hp np hit.2) (fun miss => rc_null miss.2)

theorem bpg_split (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t) (hg : rc_count Q e o g)
    (tg : CountDvd Q e o t g) :
    ∀ p x y z, rc_count Q e o p → ¬ SameRow Q p o →
      BPgUnit Q e o g p x → BPgBlock Q e o t g p y → BPgUnit Q e o t p z →
        IntrinsicSum Q x y z := by
  intro p x y z hp np px py pz
  refine bfs_add w (bpg_unit w ht) (bpg_test w hg) p x y z hp np ?_ py pz
  rcases px with ⟨yes,xe⟩|⟨no,xo⟩
  · exact .inl ⟨yes,.inl ⟨⟨yes.1,fun pt => yes.2 (cd_trans w pt tg)⟩,xe⟩⟩
  exact .inr ⟨no,xo⟩

/-- Either n avoids the new primes, or the original divisor scan
    sees at least one of them. No disjointness of multiples is needed. -/
theorem bpg_hit (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hg : rc_count Q e o g) (ug : CountDvd Q e o u g)
    (fresh : ∀ p, CountPrime Q e o p → CountDvd Q e o p u → ¬ CountDvd Q e o p t) :
    ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      BODiv Q e o (BPgBlock Q e o t g) n x → BSpRough Q e o u (BAOnes Q e) n y →
        IntrinsicSum Q x y z → Within Q e o e z := by
  intro n x y z _ nn scan rough xy
  have hx := bsz_div_scan w (bpg_block_pos w) scan
  rcases rough with ⟨no,yo⟩|⟨_,ye⟩
  · have xz := (rc_add_zero w yo).mp xy
    refine be_pos w (count_move w hx xz) (fun zo => no ?_)
    intro p hp pn pu
    have hit : BPgBlock Q e o t g p e :=
      .inl ⟨fun keep => keep.2 (cd_trans w pu ug),.inl ⟨⟨hp,fresh p hp pu⟩,am_refl⟩⟩
    exact am_one_live w (bsz_scan_zero w (bpg_block w ht hg) (bpg_block_pos w)
      scan (am_trans xz zo) hp.1 hp.2.1 pn (divisor_within w hp.1 nn pn) hit)
  exact ⟨x,hx,an_swap w ((ag_rows w am_refl ye am_refl).mp xy)⟩

#print axioms BPgBlock
#print axioms bpg_block
#print axioms bpg_block_pos
#print axioms bpg_split
#print axioms bpg_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
