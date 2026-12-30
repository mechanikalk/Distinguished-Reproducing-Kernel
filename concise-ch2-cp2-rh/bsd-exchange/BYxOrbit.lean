import BYxOrbit1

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

/-- Start at r and retain the current endpoint only when its recorded
    predecessor has already been reached. No infinite choice is needed. -/
def BYxOrbit (Q : X → X → Prop) (e o A B : X) (C : X → Prop) (r x : X) : Prop :=
  ∀ S : X → Prop,
    (∀ z, SameRow Q r z → S z) →
    (∀ a b z, BYxEnd Q e o A B C r a b → S b → SameRow Q a z → S z) → S x

theorem byx_seed (rx : SameRow Q r x) : BYxOrbit Q e o A B C r x :=
  fun _ first _ => first x rx

theorem byx_more (edge : BYxEnd Q e o A B C r x y)
    (prev : BYxOrbit Q e o A B C r y) (xz : SameRow Q x z) :
    BYxOrbit Q e o A B C r z :=
  fun S first step => step x y z edge (prev S first step) xz

theorem byx_last (hit : BYxOrbit Q e o A B C r x) :
    SameRow Q r x ∨
      ∃ a b, BYxEnd Q e o A B C r a b ∧ BYxOrbit Q e o A B C r b ∧ SameRow Q a x := by
  refine (hit (fun z => BYxOrbit Q e o A B C r z ∧ (SameRow Q r z ∨
    ∃ a b, BYxEnd Q e o A B C r a b ∧ BYxOrbit Q e o A B C r b ∧ SameRow Q a z))
    (fun _ rz => ⟨byx_seed rz,.inl rz⟩) ?_).2
  exact fun a b _ edge prev az =>
    ⟨byx_more edge prev.1 az,.inr ⟨a,b,edge,prev.1,az⟩⟩

theorem byx_move (hit : BYxOrbit Q e o A B C r x) (xz : SameRow Q x z) :
    BYxOrbit Q e o A B C r z := by
  rcases byx_last hit with rx|⟨_,_,edge,prev,ax⟩
  · exact byx_seed (am_trans rx xz)
  exact byx_more edge prev (am_trans ax xz)

theorem byx_outside (w : rw_marked Q e o f M D P)
    (closed : BUClosed Q e o A B C) (live : BULive Q e o A B r)
    (free : BUFree Q e o A B C r) (hit : BYxOrbit Q e o A B C r x) :
    BULive Q e o A B x ∧ ¬ C x := by
  rcases byx_last hit with rx|⟨a,_,⟨_,arm,_,_,_,ha,_,na,_⟩,_,ax⟩
  · exact ⟨bu_live_move w live rx,fun cx => free.1 (closed.2.1 x r cx (am_rev rx))⟩
  exact ⟨bu_live_move w (arm.1 a ha) ax,fun cx => na (closed.2.1 x a cx (am_rev ax))⟩

/-- Both outputs on a line through r have been accounted for.
    One is the recorded predecessor, the other a newly available
    endpoint. The repeated input starts at the tangent instead. -/
theorem byx_step (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (live : BULive Q e o A B r)
    (free : BUFree Q e o A B C r) (hit : BYxOrbit Q e o A B C r x)
    (line : BULine Q e o A B r x z) : BYxOrbit Q e o A B C r z := by
  rcases byx_last hit with rx|⟨a,b,edge,prev,ax⟩
  · obtain ⟨_,first,choice⟩ := byx_end_start w hA hB mask nh closed live free
    exact (choice z (byr_move w line am_refl (am_rev rx) am_refl)).elim
      byx_seed (byx_more first (byx_seed am_refl))
  obtain ⟨_,next,choice⟩ := byx_end_more w hA hB closed free edge
  exact (choice z (byr_move w line am_refl (am_rev ax) am_refl)).elim
    (byx_move prev) (byx_more next (byx_more edge prev am_refl))

/-- The span obtained using only the free seed contains no point of
    the old family. Closure under the seed suffices by the line rules. -/
theorem byx_disjoint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (live : BULive Q e o A B r)
    (free : BUFree Q e o A B C r)
    (hit : BUSpan Q e o A B (fun _ => False) r x) : ¬ C x := by
  refine (byx_outside w closed live free (x := x) ?_).2
  refine bys_action w hA hB (C := fun _ => False) (H' := BYxOrbit Q e o A B C r)
    (fun _ seen => (byx_outside w closed live free seen).1)
    (fun _ _ => byx_move) (fun _ bad => bad.elim) (byx_seed am_refl) ?_ x hit
  rintro a y z (bad|ra) seen line
  · exact bad.elim
  exact byx_step w hA hB mask nh closed live free seen (byr_move w line (am_rev ra) am_refl am_refl)

#print axioms BYxOrbit
#print axioms byx_seed
#print axioms byx_more
#print axioms byx_last
#print axioms byx_move
#print axioms byx_outside
#print axioms byx_step
#print axioms byx_disjoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
