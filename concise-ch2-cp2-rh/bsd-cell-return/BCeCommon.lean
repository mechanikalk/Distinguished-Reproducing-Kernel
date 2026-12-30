import BCeCover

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

theorem bce_prime (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (hr : rc_count Q e o r) :
    ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ BCeWide Q e o r p := by
  obtain ⟨p,_,hp,_,ph,wide⟩ := bv_witness w (bv_join w (bv_keep hh nh) (bce_wide w hr))
  exact ⟨p,hp,ph,wide⟩

/-- One count for all retained primes beyond the box bound and all
    depths. No choice of a list of points occurs in its definition. -/
def BCeTotal (Q : X → X → Prop) (e o A B h n r l : X) : Prop :=
  rc_count Q e o l ∧ ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h →
    BCeWide Q e o r p → BCeTally Q e o A B p (BCeGate Q e o n r) l ∧
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      ∀ k, BCeFit Q e o A B p i k (BCeGate Q e o n r) (BOTotal Q e o G) ↔ SameRow Q k l

theorem bce_common (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) (prime : CountPrime Q e o n) :
    ∃ l, BCeTotal Q e o A B h n r l := by
  have hA := be_integer w ar
  have hB := be_integer w br
  obtain ⟨p,hp,ph,wide⟩ := bce_prime w ((bu_mask w hA hB).2 h mask).1 nh hr
  obtain ⟨_,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨l,hl,left,_⟩ := bce_tally w hA hB mask hp ph (bce_gate w prime hr hp wide pp)
  refine ⟨l,hl,?_⟩
  intro q hq qh room
  obtain ⟨_,_,qq⟩ := cd_mul w hq.1 hq.1
  obtain ⟨b,_,right,fit⟩ := bce_tally w hA hB mask hq qh (bce_gate w prime hr hq room qq)
  have take : ∀ x y, BCeGate Q e o n r x y → BCeIn Q e o r x y := fun _ _ hit => hit.1
  have keep : ∀ x y, BCeGate Q e o n r x y →
      BCeIn Q e o r x y ∧ BCeGate Q e o n r x y := fun _ _ hit => ⟨hit.1,hit⟩
  have bl := count_bound_antisymm w
    (bce_transfer w hr ar br hq room hr hp wide take keep right left)
    (bce_transfer w hr ar br hp wide hr hq room take keep left right)
  obtain ⟨m,s,mul,read⟩ := right
  exact ⟨⟨m,s,mul,bce_read_move w read bl⟩,fun i G path k =>
    (fit i G path k).trans ⟨fun kb => am_trans kb bl,fun kl => am_trans kl (am_rev bl)⟩⟩

theorem bce_mono (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hs : rc_count Q e o s) (rs : Within Q e o r s)
    (left : BCeTotal Q e o A B h n r a) (right : BCeTotal Q e o A B h n s b) :
    Within Q e o a b := by
  have hh := ((bu_mask w (be_integer w ar) (be_integer w br)).2 h mask).1
  obtain ⟨p,hp,ph,wide⟩ := bce_prime w hh nh hr
  obtain ⟨q,hq,qh,room⟩ := bce_prime w hh nh hs
  refine bce_transfer w hr ar br hp wide hs hq room (fun _ _ hit => hit.1) ?_
    (left.2 p hp ph wide).1 (right.2 q hq qh room).1
  exact fun _ _ hit => ⟨bce_extend w rs hit.1,bce_extend w rs hit.1,hit.2⟩

#print axioms bce_prime
#print axioms BCeTotal
#print axioms bce_common
#print axioms bce_mono
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
