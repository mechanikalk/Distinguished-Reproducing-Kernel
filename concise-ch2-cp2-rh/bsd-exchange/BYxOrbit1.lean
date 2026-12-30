import BYwModel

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

/-- The only translates still needing an output are those of x.
    Keep x and its actual predecessor y together with the covered
    family, so the preceding point can be recovered at the next step. -/
def BYxEnd (Q : X → X → Prop) (e o A B : X) (C : X → Prop) (r x y : X) : Prop :=
  ∃ H, BYsArm Q e o A B C H ∧ (∀ c, C c → H c) ∧ H r ∧
    BYsSmall Q e o A B C H ∧ H x ∧ H y ∧ ¬ C x ∧ ¬ BYsNear Q e o A B C r x ∧
    BULine Q e o A B r x y ∧
    ∀ u z, H u → BYsStep Q e o A B r u z → H z ∨ BYsNear Q e o A B C x u

/-- The true tangent starts the walk with predecessor r. The entire
    first neighbourhood has already been covered. -/
theorem byx_end_start (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (live : BULive Q e o A B r)
    (free : BUFree Q e o A B C r) :
    ∃ t, BYxEnd Q e o A B C r t r ∧
      ∀ z, BULine Q e o A B r r z → SameRow Q r z ∨ SameRow Q t z := by
  obtain ⟨ρ,pt⟩ := live
  obtain ⟨t,_,_,_,_,_,tan,form,pair,law⟩ :=
    byr_tangent w hA hB pt (byr_live w hA hB mask nh closed free pt)
  obtain ⟨⟨left,right,old,hit,small,cross,_⟩,miss,nt,ne⟩ :=
    bys_base w hA hB mask nh closed free tan form pair law
  have line := (bcu_lines w tan).1
  refine ⟨t,⟨_,bys_union left right,old,hit,small,.inl (.inr (.inl am_refl)),hit,nt,
    fun near => miss (.inr (bys_near_rev w near)),byr_rotate w line,?_⟩,?_⟩
  · rintro u z ((oldHit|atT)|near) step
    · exact .inl (.inr (.inr ⟨u,oldHit,byr_rotate w step.1⟩))
    · exact .inr atT
    exact .inl (.inl (cross u z near step))
  intro z edge
  exact (hs_row_cases w r z).elim Or.inl
    (fun nz => .inr (byr_unique w hA hB mask nh pt line edge ne nz))

/-- A line through the current endpoint either returns to its
    predecessor or reaches a new endpoint outside the covered family.
    If the other output were covered, every translate would be covered
    under one more step and the family would contain the free span. -/
theorem byx_end_more (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C) (free : BUFree Q e o A B C r)
    (atX : BYxEnd Q e o A B C r x y) :
    ∃ t, BYxEnd Q e o A B C r t x ∧
      ∀ z, BULine Q e o A B r x z → SameRow Q y z ∨ SameRow Q t z := by
  obtain ⟨H,arm,old,hr,small,hx,hy,nx,away,line,rest⟩ := atX
  obtain ⟨t,edge,choices⟩ := bys_other w hA hB line (fun rx => away (.inl rx))
  have next : ∀ L : X → Prop, BYsArm Q e o A B C L →
      (∀ u, H u → L u) → L t → BYsCross Q e o A B r H L := by
    intro L outer incl lt
    have all : ∀ z, BULine Q e o A B r x z → L z := fun z test =>
      (choices z test).elim (outer.2.1 y z (incl y hy)) (outer.2.1 t z lt)
    intro u z hu step
    exact (rest u z hu step).elim (incl z)
      (fun near => bys_next w hA hB closed nx away outer all u z near step)
  have miss : ¬ H t := fun ht =>
    bys_full w hA hB free arm old hr small (next H arm (fun _ h => h) ht)
  have nt : ¬ C t := fun ct => miss (old t ct)
  have far : ¬ BYsNear Q e o A B C r t := fun near =>
    miss (bys_include w arm hr near)
  have pt := (bu_live_closed w (A := A) (B := B)).2.2 r x t (arm.1 r hr) (arm.1 x hx) edge
  let L := fun z => H z ∨ BYsNear Q e o A B C t z
  have larger : BYsArm Q e o A B C L := bys_union arm (bys_slice w hA hB closed pt nt)
  have lt : L t := .inr (.inl am_refl)
  have cross := next L larger (fun _ h => .inl h) lt
  refine ⟨t,⟨L,larger,fun c cc => .inl (old c cc),.inl hr,bys_small w closed small nt,
    lt,.inl hx,nt,far,byr_rotate w edge,?_⟩,choices⟩
  rintro u z (hu|near) step
  · exact .inl (cross u z hu step)
  exact .inr near

#print axioms BYxEnd
#print axioms byx_end_start
#print axioms byx_end_more
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
