import BHqSingle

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

/-- Use the same table to test a position and every comparison
    inside its span. The last comparison reverses the two positions. -/
def BHqStep (Q : X → X → Prop) (e o A B i : X) (T : X → X → Prop)
    (C : X → Prop) (x : X) : Prop :=
  BHqNew Q e o A B i T C x ∧
  ∀ y, BUSpan Q e o A B C x y → BHqNew Q e o A B i T C y →
    ∃ z, BUSpan Q e o A B C y z ∧ BHqNew Q e o A B i T C z ∧
      BHqNew Q e o A B i T (BUSpan Q e o A B C z) y

theorem bhq_step (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (closed : BUClosed Q e o A B C) :
    BHqStep Q e o A B i (BOTotal Q e o G) C x ↔
      BULive Q e o A B x ∧ BUFree Q e o A B C x := by
  have test := fun {u} => bhq_new (x:=u) w hA hB mask nh path closed.2.1
  have next := fun {u v} (live : BULive Q e o A B u) =>
    bhq_new (x:=v) w hA hB mask nh path (bu_span w closed live).2.1
  constructor
  · rintro ⟨first,all⟩
    obtain ⟨live,out⟩ := test.mp first
    refine ⟨live,out,?_⟩
    intro y xy cy
    obtain ⟨z,yz,new,more⟩ := all y xy (test.mpr ⟨(bu_span w closed live).1 y xy,cy⟩)
    obtain ⟨pt,miss⟩ := test.mp new
    exact ⟨z,yz,miss,((next pt).mp more).2⟩
  rintro ⟨live,free⟩
  refine ⟨test.mpr ⟨live,free.1⟩,?_⟩
  intro y xy seen
  obtain ⟨pt,miss⟩ := test.mp seen
  obtain ⟨z,yz,out,no⟩ := free.2 y xy miss
  have lz := (bu_span w closed pt).1 z yz
  exact ⟨z,yz,test.mpr ⟨lz,out⟩,(next lz).mpr ⟨pt,no⟩⟩

/-- Fix the signed table before choosing any positions or even the
    number of steps. Use the original span at each insertion. -/
def BHqChain (Q : X → X → Prop) (e o A B i : X) (T : X → X → Prop)
    (k : X) (C : X → Prop) : Prop :=
  ∀ R : X → (X → Prop) → Prop,
    (∀ j, SameRow Q j o → R j (fun _ => False)) →
    (∀ j l H x, R j H → IntrinsicSum Q j e l → BHqStep Q e o A B i T H x →
      R l (BUSpan Q e o A B H x)) → R k C

theorem bhq_chain (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BHqChain Q e o A B i (BOTotal Q e o G) k C ↔ BUChain Q e o A B k C := by
  constructor
  · intro seen
    refine seen (BUChain Q e o A B) (fun _ => bu_begin) ?_
    intro j l H x prev jl read
    obtain ⟨live,free⟩ := (bhq_step w hA hB mask nh path (bu_closed w prev).2).mp read
    exact bu_more prev jl live free
  intro chain
  refine (chain (fun j H => BUChain Q e o A B j H ∧
    BHqChain Q e o A B i (BOTotal Q e o G) j H) ?_ ?_).2
  · exact fun _ jo => ⟨bu_begin jo,fun _ start _ => start _ jo⟩
  rintro j l H x ⟨prev,seen⟩ jl live free
  have read := (bhq_step w hA hB mask nh path (bu_closed w prev).2).mpr ⟨live,free⟩
  exact ⟨bu_more prev jl live free,fun R start step =>
    step j l H x (seen R start step) jl read⟩

#print axioms BHqStep
#print axioms bhq_step
#print axioms BHqChain
#print axioms bhq_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
