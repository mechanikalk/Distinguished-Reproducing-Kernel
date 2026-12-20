import CountEuclid

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P A B : X → X → Prop}
variable {e o f a b p x y z : X}

/-- Divisibility reverses inclusion of the sets of multiples. The
    generator b itself tests the implication from inclusion. -/
theorem count_image_order (w : rw_marked Q e o f M D P) (hb : rc_count Q e o b) :
    CountDvd Q e o a b ↔ Inside (CountDvd Q e o b) (CountDvd Q e o a) :=
  ⟨fun ab {_} h => cd_trans w ab h,fun sub => sub (cd_self w hb)⟩

theorem count_image_equal (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) :
    SameRow Q a b ↔ ∀ z, CountDvd Q e o a z ↔ CountDvd Q e o b z := by
  refine ⟨fun ab _ => ⟨fun h => cd_move w h ab am_refl,
    fun h => cd_move w h (am_rev ab) am_refl⟩,?_⟩
  intro eq
  exact cd_antisymm w ((eq b).mpr (cd_self w hb)) ((eq a).mp (cd_self w ha))

theorem count_image_inside (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a) :
    Inside (CountDvd Q e o a) (rc_count Q e o) := by
  rintro z ⟨x,hx,ax⟩
  exact count_mul w ha hx ax

theorem count_image_top (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a) :
    Inside (rc_count Q e o) (CountDvd Q e o a) ↔ SameRow Q a e := by
  constructor
  · intro full
    obtain ⟨x,hx,ax⟩ := full (count_one w)
    exact (factor_one w ha hx ax).1
  intro ae x hx
  exact ⟨x,hx,am_move w am_one_left (am_rev ae) am_refl am_refl⟩

/-- The image is proper. Every intermediate image of a count is
    either the given image or the entire counting set. -/
def CountCover (Q : X → X → Prop) (e o p : X) : Prop :=
  Inside (CountDvd Q e o p) (rc_count Q e o) ∧
  (¬ Inside (rc_count Q e o) (CountDvd Q e o p)) ∧
  ∀ a, rc_count Q e o a → Inside (CountDvd Q e o p) (CountDvd Q e o a) →
    Inside (CountDvd Q e o a) (CountDvd Q e o p) ∨ Inside (rc_count Q e o) (CountDvd Q e o a)

theorem count_image_prime (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) :
    CountPrime Q e o p ↔ CountCover Q e o p := by
  constructor
  · intro prime
    refine ⟨count_image_inside w hp,fun full => prime.2.2.1 ((count_image_top w hp).mp full),?_⟩
    intro a ha sub
    obtain ⟨b,hb,ab⟩ := (count_image_order w hp).mpr sub
    rcases prime.2.2.2 a b ha hb ab with ae|be
    · exact .inr ((count_image_top w ha).mpr ae)
    have ap := am_congr w (am_one_right w (cd_axis w ha)) ab am_refl (am_rev be)
    exact .inl (fun {_} h => cd_move w h ap am_refl)
  rintro ⟨_,proper,gap⟩
  refine ⟨hp,np,fun pe => proper ((count_image_top w hp).mpr pe),?_⟩
  intro a b ha hb ab
  have div : CountDvd Q e o a p := ⟨b,hb,ab⟩
  rcases gap a ha ((count_image_order w hp).mp div) with sub|full
  · have ap := cd_antisymm w div ((count_image_order w ha).mpr sub)
    exact .inr ((am_cancel w np (am_move w ab ap am_refl am_refl)
      (am_one_right w (cd_axis w hp))).mpr am_refl)
  exact .inl ((count_image_top w ha).mp full)

/-- An image retains every name of every output row. -/
def RowMoved (Q : X → X → Prop) (S : X → Prop) (A : X → X → Prop) (z : X) : Prop :=
  ∃ y, Moved S A y ∧ SameRow Q y z

/-- Compare a candidate T with images of S under paired contact motions.
    Only the relation and the two predicates enter this test. -/
def ImmediateRowImage (Q : X → X → Prop) (S T : X → Prop) : Prop :=
  Inside T S ∧ (¬ Inside S T) ∧
  ∀ A B, pmv_pair Q A B → Inside (RowMoved Q S A) S → Inside T (RowMoved Q S A) →
    Inside (RowMoved Q S A) T ∨ Inside S (RowMoved Q S A)

theorem count_image_action (w : rw_marked Q e o f M D P)
    (pair : pmv_pair Q A B) (ep : A e p) (z : X) :
    RowMoved Q (rc_count Q e o) A z ↔ CountDvd Q e o p z := by
  constructor
  · rintro ⟨y,⟨x,hx,xy⟩,yz⟩
    exact ⟨x,hx,am_move w (am_of (am_exact w pair) ep xy) am_refl am_refl yz⟩
  rintro ⟨x,hx,px⟩
  obtain ⟨y,xy⟩ := pair.1.1 x
  exact ⟨y,⟨x,hx,xy⟩,am_congr w (am_of (am_exact w pair) ep xy) px am_refl am_refl⟩

theorem count_action_cover (w : rw_marked Q e o f M D P)
    (pair : pmv_pair Q A B) (ep : A e p) :
    CountCover Q e o p ↔ ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) := by
  have toP := count_image_action w pair ep
  constructor
  · rintro ⟨sub,proper,gap⟩
    refine ⟨fun {z} h => sub ((toP z).mp h),
      fun full => proper (fun {z} h => (toP z).mp (full h)),?_⟩
    intro C E pc inside ac
    obtain ⟨a,ea⟩ := pc.1.1 e
    have ha : rc_count Q e o a := inside ⟨a,⟨e,count_one w,ea⟩,am_refl⟩
    have toA := count_image_action w pc ea
    rcases gap a ha (fun {z} h => (toA z).mp (ac ((toP z).mpr h))) with back|full
    · exact .inl (fun {z} h => (toP z).mpr (back ((toA z).mp h)))
    exact .inr (fun {z} h => (toA z).mpr (full h))
  rintro ⟨sub,proper,gap⟩
  refine ⟨fun {z} h => sub ((toP z).mpr h),
    fun full => proper (fun {z} h => (toP z).mpr (full h)),?_⟩
  intro a ha pa
  have hp : rc_count Q e o p := sub ⟨p,⟨e,count_one w,ep⟩,am_refl⟩
  obtain ⟨b,_,ab⟩ := pa (cd_self w hp)
  have na := fun ao => mark_live w pair ep ((am_zero w ab).mpr (.inl ao))
  obtain ⟨C,E,pair',ea⟩ := (ra_axis w (cd_axis w ha)).resolve_left na
  have pc := pmv_of pair'
  have toA := count_image_action w pc ea
  rcases gap C E pc (fun {z} h => count_image_inside w ha ((toA z).mp h))
      (fun {z} h => (toA z).mpr (pa ((toP z).mp h))) with back|full
  · exact .inl (fun {z} h => (toP z).mp (back ((toA z).mpr h)))
  exact .inr (fun {z} h => (toA z).mp (full h))

/-- A prime is exactly a possible destination of the unit under a
    motion giving an immediate proper image of the counting rows. -/
theorem count_prime_motion (w : rw_marked Q e o f M D P) :
    CountPrime Q e o p ↔ ∃ A B, pmv_pair Q A B ∧ A e p ∧
      ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) := by
  constructor
  · intro prime
    obtain ⟨A,B,pair,ep⟩ := (ra_axis w (cd_axis w prime.1)).resolve_left prime.2.1
    exact ⟨A,B,pmv_of pair,ep,(count_action_cover w (pmv_of pair) ep).mp
      ((count_image_prime w prime.1 prime.2.1).mp prime)⟩
  rintro ⟨A,B,pair,ep,test⟩
  have hp : rc_count Q e o p := test.1 ⟨p,⟨e,count_one w,ep⟩,am_refl⟩
  exact (count_image_prime w hp (mark_live w pair ep)).mpr ((count_action_cover w pair ep).mpr test)

#print axioms count_image_order
#print axioms count_image_equal
#print axioms count_image_inside
#print axioms count_image_top
#print axioms CountCover
#print axioms count_image_prime
#print axioms RowMoved
#print axioms ImmediateRowImage
#print axioms count_image_action
#print axioms count_action_cover
#print axioms count_prime_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
