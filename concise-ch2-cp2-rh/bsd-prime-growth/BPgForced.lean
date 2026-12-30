import BPgGrowth
import BPgBalance
import BPgCancel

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

/-- When both whole scans fade, the complementary contribution must
    decrease by at least k squares at every sufficiently large endpoint.
    No sign or growth hypothesis on those summands is used. -/
theorem bpg_forced (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (norm : F e e) (path : BORepeat Q e o F i G) (ni : ¬ SameRow Q i o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (thin : BOThin Q e o (BODiv Q e o F)) (next : BOThin Q e o (BODiv Q e o G))
    (hk : rc_count Q e o k) :
    ∃ b, rc_count Q e o b ∧ ∀ n r s u z p, rc_count Q e o n → Within Q e o b n →
      BPgRest Q e o t F n r → BPgRest Q e o t G n s →
      am_mul Q e o n n u → am_mul Q e o k u z → IntrinsicSum Q s z p →
      Within Q e o p r := by
  have plus := (an_group w).reversible.toProbeSum.total
  have ho : rc_count Q e o o := rc_null am_refl
  obtain ⟨hi,dst⟩ := bo_layer w src path
  obtain ⟨l,ke⟩ := plus k e
  obtain ⟨m,le⟩ := plus l e
  have hm := rc_succ (rc_succ hk ke) le
  obtain ⟨b,hb,large⟩ := bpg_growth w ht nt hm
  obtain ⟨j,hj,bound⟩ := bpg_cancel_bound w thin next hi ni hk ke le
  obtain ⟨q,bj⟩ := plus b j
  refine ⟨q,count_add w hb hj bj,?_⟩
  intro n r s u z p hn qn old new nn ku sz
  obtain ⟨x,first⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w src)) ho hn
  obtain ⟨y,last⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w dst)) ho hn
  obtain ⟨a,unit⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w (bpg_unit w ht))) ho hn
  obtain ⟨v,_,mu⟩ := cd_mul w hm (count_mul w hn hn nn)
  obtain ⟨c,ia,_⟩ := am_total w (cd_axis w hi) a
  obtain ⟨d,h,xc,ds,yr⟩ := bpg_balance w src norm path ht hn first last old new unit ia
  have va := large n a u v hn (within_trans w ⟨j,hj,bj⟩ qn) unit nn mu
  exact bound n x y u v a c d s h r z hn (within_trans w ⟨b,hb,an_swap w bj⟩ qn)
    first last nn mu va ia xc ds yr ku p sz

#print axioms bpg_forced
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
