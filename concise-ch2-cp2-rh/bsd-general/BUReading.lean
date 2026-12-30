import BUPrime
import BUMask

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- The grid, prime factors and running totals all use the same A and B. -/
def BUReading (Q : X → X → Prop) (e o A B h : X) : Prop :=
  BOData Q e o (BUCoeff Q e o A B h) ∧
  (∀ p, CountPrime Q e o p →
    (∃ N, BUCount Q e o A B p N ∧ rc_count Q e o N ∧
      ∀ q R, SameRow Q p q → BUCount Q e o A B q R → SameRow Q N R) ∧
    (CountDvd Q e o p h → ∀ x y, CountDvd Q e o p x →
      BUCoeff Q e o A B h x y → SameRow Q y o)) ∧
  (∀ s, rc_count Q e o s → ∃ G, BORepeat Q e o (BUCoeff Q e o A B h) s G) ∧
  (∀ s G, BORepeat Q e o (BUCoeff Q e o A B h) s G →
    BOData Q e o G ∧ BOData Q e o (BOTotal Q e o G) ∧
    (∀ p N R S v, CountPrime Q e o p → ¬ CountDvd Q e o p h → BUCount Q e o A B p N →
      IntrinsicSum Q e p R → IntrinsicSum Q R s S → G p v → IntrinsicSum Q N v S) ∧
    ∀ t H, BORepeat Q e o (BUCoeff Q e o A B h) t H →
      (BOAgree Q e o (BOTotal Q e o G) (BOTotal Q e o H) ↔ SameRow Q s t))

theorem bu_reading (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) :
    BUReading Q e o A B h := by
  obtain ⟨hh,⟨n,two,hn,nh⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have law := bu_law w hA hB hh
  have data := bu_data w law
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have blank : BUCoeff Q e o A B h n o := bu_at w hn (.inl ⟨nh,am_refl⟩) (am_null w)
  refine ⟨data,fun _ hp => ⟨bu_count w hA hB hp,
    fun hit _ _ => bu_omit w law hp hit⟩,fun _ => bo_supply,?_⟩
  intro s G path
  have level := (bo_layer w data path).2
  refine ⟨level,bo_sum_data w (bo_sum_data w level),?_,?_⟩
  · intro p N R S v hp keep read ep rs got
    obtain ⟨T,_,hT,single⟩ := bu_count w hA hB hp
    obtain ⟨u,old,Nu⟩ := bu_prime w hp (count_move w hT (single p N am_refl read)) read keep ep
    exact az_rotate w Nu (bo_prime w data one path hp old got) rs
  intro t H next
  have eq := bo_recover w two data data one blank one blank path next
  exact ⟨fun h => (eq.mp h).1,fun st => eq.mpr ⟨st,fun x _ _ hx nx =>
    data.2.2 x x _ _ hx nx am_refl⟩⟩

#print axioms BUReading
#print axioms bu_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
