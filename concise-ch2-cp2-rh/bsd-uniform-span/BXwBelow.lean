import BXwGrid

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

/-- For every challenge y use the same centers at every radius. The
    center count can be chosen before the radius, prime or old marks. -/
def BXwRoom (Q : X → X → Prop) (e o A B h d : X) (C : X → Prop) (x : X) : Prop :=
  ¬ C x ∧ ∀ y, BUSpan Q e o A B C x y → ¬ C y →
    ∀ k, rc_count Q e o k → ∃ I, BVList Q e o A B k I ∧ BPoOrder Q e o A B C I ∧
      ∀ s, rc_count Q e o s →
        BVOutside Q e o (fun p => BXwGrid Q e o A B h d k s p y C I)

/-- First descend once from y. Every copy inside the resulting smaller
    span is then unable to recover y over the old family. -/
theorem bxw_below (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (old : BUClosed Q e o A B C)
    (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (pt : BULive Q e o A B x) (free : BUFree Q e o A B C x) :
    BXwRoom Q e o A B h d C x := by
  have even : BPEven Q e o d d := ⟨e,.inl (count_one w),am_one_right w (cd_axis w prime.1)⟩
  have poles := bpo_closed w two prime hA hB (.inl prime.1) even
  refine ⟨free.1,?_⟩
  intro y xy miss k hk
  obtain ⟨z,yz,cz,no⟩ := free.2 y xy miss
  have xz := bu_nested xy yz
  have live := (bu_span w old pt).1 z xz
  have start : BCuList Q e o A B o (fun _ _ => False) := bcu_empty am_refl
  have one : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  obtain ⟨m,km⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨I,_,_,reps,order,_,_,_,sub,blocks,_⟩ :=
    bsr_grow w hA hB mask nh old poles (fun _ => bpo_span w two prime hA hB mask nh old)
      start (fun _ _ bad => bad.elim) live (bu_replace free xz cz) hk km one
      (am_one_right w (cd_axis w (rc_succ hk km)))
  refine ⟨I,reps,order,fun _ hs => bxw_grid w hA hB mask nh old prime poles reps order ?_ hs⟩
  intro u v uv
  obtain ⟨here,cu,_⟩ := blocks.1 u v uv
  obtain ⟨zu,pu⟩ := sub u v here
  exact ⟨pu.2,cu,bu_nested yz zu,fun uy => no (bu_nested zu uy)⟩

#print axioms BXwRoom
#print axioms bxw_below
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
