import BDvRuns
import BPgBalance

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

/-- Split the actual two sums before their last pass. For each
    exclusion t, the scan returns u and v as its complementary totals.
    The same signed difference d works for every t, even one selected
    after n. The prime contribution is j times the prime unit total. -/
def BDvPrime (Q : X → X → Prop) (e o : X) (G H : X → X → Prop) (j n d : X) : Prop :=
  ∀ t, rc_count Q e o t →
    (∃ u v a, BPgRest Q e o t G n u ∧ BPgRest Q e o t H n v ∧
      BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n a) ∧
    ∀ u v a b z, BPgRest Q e o t G n u → BPgRest Q e o t H n v →
      BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n a →
      am_mul Q e o j a b → IntrinsicSum Q v b z → IntrinsicSum Q u d z

theorem bdv_prime (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (walk : BORepeat Q e o G j H)
    (hn : rc_count Q e o n)
    (first : BOTotal Q e o (BODiv Q e o G) n x)
    (last : BOTotal Q e o (BODiv Q e o H) n y)
    (xd : IntrinsicSum Q x d y) : BDvPrime Q e o G H j n d := by
  intro t ht
  have ho : rc_count Q e o o := rc_null am_refl
  have keep := bfs_neg (bpg_test w ht)
  have out := (bo_layer w data walk).2
  constructor
  · obtain ⟨u,old⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w (bfs_keep w data keep))) ho hn
    obtain ⟨v,new⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w (bfs_keep w out keep))) ho hn
    obtain ⟨a,unit⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w (bpg_unit w ht))) ho hn
    exact ⟨u,v,a,old,new,unit⟩
  intro u v a b z old new unit ja vb
  obtain ⟨p,s,xb,pv,yu⟩ := bpg_balance w data one walk ht hn first last old new unit ja
  obtain ⟨r,du⟩ := (an_group w).reversible.toProbeSum.total d u
  have rz := (an_group w).cancel (az_rotate w xd du yu)
    (az_rotate w xb (an_swap w vb) pv) am_refl
  exact (ag_rows w am_refl am_refl rz).mp (an_swap w du)

/-- Represent the very same change before asking how small it is.
    At a strict reversal the complementary decrease beats the entire
    prime increase, simultaneously for all exclusions. -/
theorem bdv_excess (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (one : F e e)
    (path : BORepeat Q e o F i G) (walk : BORepeat Q e o G j H)
    (nj : ¬ SameRow Q j o) (ia : IntrinsicSum Q i j a) (ac : IntrinsicSum Q a e c)
    (ck : Smaller Q e o c k) (fade : BOFades Q e o F k) :
    ∃ n x y d, rc_count Q e o n ∧ ¬ SameRow Q n o ∧
      BOTotal Q e o (BODiv Q e o G) n x ∧ BOTotal Q e o (BODiv Q e o H) n y ∧
      IntrinsicSum Q x d y ∧ Smaller Q e o d o ∧ BDvPrime Q e o G H j n d := by
  have data := (bo_layer w src path).2
  obtain ⟨l,il⟩ := (an_group w).reversible.toProbeSum.total i e
  have lc : Smaller Q e o l c :=
    ⟨j,(bo_layer w data walk).1,nj,bp_swap w ia ac il⟩
  obtain ⟨n,x,y,hn,nn,nx,ny,g,hg,ng,yg⟩ := bdv_reverse w src one
    (bo_more path il) (bo_more (bsp_join w path walk ia) ac) lc ck fade
  obtain ⟨d,gd⟩ := (an_group w).reversible.onto g o
  have xd := ro_back w yg gd
  exact ⟨n,x,y,d,hn,nn,nx,ny,xd,⟨g,hg,ng,an_swap w gd⟩,
    bdv_prime w data (bk_unit w one path) walk hn nx ny xd⟩

#print axioms BDvPrime
#print axioms bdv_prime
#print axioms bdv_excess
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
