import BGdPair
import BGdRange
import BGdRoom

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

/-- Two actual hits of the returned grid, in different columns, fix
    both whole coefficients among all candidates in the signed range. -/
def BGdPins (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B p t s : X) : Prop :=
  BGdRange Q e o p A ∧ BGdRange Q e o p B ∧
  (∃ m x y a b, am_mul Q e o p p m ∧
    BQCell Q e o p t x y ∧ BQCell Q e o p s a b ∧ ¬ SameRow Q x a ∧
    BQSeen Q e o (BBHit Q e o f K L A B p) m t ∧ BQSeen Q e o (BBHit Q e o f K L A B p) m s) ∧
  ∀ E J, BGdRange Q e o p E → BGdRange Q e o p J →
    BBHit Q e o f K L E J p t → BBHit Q e o f K L E J p s →
      SameRow Q A E ∧ SameRow Q B J

/-- Existence and uniqueness are simultaneous, for each fixed equation.
    A competing pair is allowed to depend on the prime. -/
theorem bgd_pins (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
      ∃ t s, BGdPins Q e o f K L A B p t s) := by
  have keep := bv_keep ((bu_mask w hA hB).2 h mask).1 nh
  refine bv_map (bv_join w keep (bv_join w (bgd_range w hA)
    (bv_join w (bgd_range w hB) (bgd_room w hA hB mask nh)))) ?_
  rintro p hp ⟨ph,ar,br,m,t,s,x,y,a,b,pp,cell,next,xp,ap,⟨ht,nt,tm,hit⟩,⟨hs,ns,sm,also⟩,ne⟩
  refine ⟨ph,t,s,ar,br,⟨m,x,y,a,b,pp,cell,next,ne,⟨ht,nt,tm,(bb_hit w kc lc).mpr hit⟩,
    hs,ns,sm,(bb_hit w kc lc).mpr also⟩,?_⟩
  intro E J er jr first last
  obtain ⟨ae,bj⟩ := bgd_pair w hA hB (bgd_whole w er) (bgd_whole w jr) hp
    cell next xp ap hit also ne ((bb_hit w kc lc).mp first) ((bb_hit w kc lc).mp last)
  exact ⟨bgd_equal w hp ar er ae,bgd_equal w hp br jr bj⟩

#print axioms BGdPins
#print axioms bgd_pins
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
