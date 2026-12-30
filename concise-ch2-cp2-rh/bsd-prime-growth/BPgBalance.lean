import BPgChange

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

/-- Retain the complementary summands of the *same* divisor scan.
    These include the unit, all composites and the excluded primes. -/
def BPgRest (Q : X → X → Prop) (e o t : X) (F : X → X → Prop) : X → X → Prop :=
  BOTotal Q e o (BODiv Q e o (BFsKeep Q o (fun p => ¬ BPgPrime Q e o t p) F))

theorem bpg_parts (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (ht : rc_count Q e o t) (hn : rc_count Q e o n)
    (total : BOTotal Q e o (BODiv Q e o F) n x) (rest : BPgRest Q e o t F n y) :
    ∃ a, BOTotal Q e o (BODiv Q e o (BFsKeep Q o (BPgPrime Q e o t) F)) n a ∧
      IntrinsicSum Q a y x := by
  have ok := bpg_test w ht
  have left := bfs_keep w src ok
  have right := bfs_keep w src (bfs_neg ok)
  obtain ⟨a,pa⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w left)) (rc_null am_refl) hn
  exact ⟨a,pa,bpg_total_add w (bo_repeat_data w left) (bo_repeat_data w right)
    (bo_repeat_data w src) (bpg_div_add w left right src (bfs_add w src ok))
      n a y x hn pa rest total⟩

/-- In the original totals, the change after i passes equals i copies
    of the prime-divisor total plus the change of the complementary
    summands. The same exclusion is used on both sides, at every endpoint. -/
theorem bpg_balance (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (norm : F e e) (path : BORepeat Q e o F i G) (ht : rc_count Q e o t)
    (hn : rc_count Q e o n) (first : BOTotal Q e o (BODiv Q e o F) n x)
    (last : BOTotal Q e o (BODiv Q e o G) n y)
    (old : BPgRest Q e o t F n u) (new : BPgRest Q e o t G n v)
    (unit : BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n a)
    (prod : am_mul Q e o i a c) :
    ∃ d s, IntrinsicSum Q x c d ∧ IntrinsicSum Q d v s ∧ IntrinsicSum Q y u s := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨hi,dst⟩ := bo_layer w src path
  obtain ⟨p,left,pu⟩ := bpg_parts w src ht hn first old
  obtain ⟨q,right,qv⟩ := bpg_parts w dst ht hn last new
  have pc := bpg_change w src norm hi path ht hn left right unit prod
  obtain ⟨d,xc⟩ := plus x c
  obtain ⟨s,yu⟩ := plus y u
  exact ⟨d,s,xc,bp_swap w qv yu (bp_swap w pu xc pc),yu⟩

#print axioms BPgRest
#print axioms bpg_parts
#print axioms bpg_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
