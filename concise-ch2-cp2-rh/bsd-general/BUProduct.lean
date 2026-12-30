import BOReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {L : X → X → X → Prop}
variable {e o f a b d k p u v x y : X}

/-- At a prime and a repetition count, a reading exists, is a signed
    count, and agrees across names of the two input rows. -/
def BULaw (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop) : Prop :=
  ∀ p k, CountPrime Q e o p → rc_count Q e o k →
    (∃ u, L p k u) ∧ (∀ u, L p k u → Whole Q e o u) ∧
    ∀ q j u v, SameRow Q p q → SameRow Q k j → L p k u → L q j v → SameRow Q u v

/-- Multiply full prime powers and their readings together. The unit
    is the empty product, and the order of the primes is unrestricted. -/
def BUProduct (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop) (x y : X) : Prop :=
  ∀ S : X → X → Prop, (∀ a b, SameRow Q a e → SameRow Q b e → S a b) →
    (∀ p k d a x u v y, BXBlock Q e o p k d a x → L p k u →
      S a v → am_mul Q e o u v y → S x y) → S x y

theorem bu_start (xe : SameRow Q x e) (ye : SameRow Q y e) :
    BUProduct Q e o L x y := fun _ base _ => base x y xe ye

theorem bu_push (block : BXBlock Q e o p k d a x) (loc : L p k u)
    (prev : BUProduct Q e o L a v) (uv : am_mul Q e o u v y) :
    BUProduct Q e o L x y :=
  fun S base step => step p k d a x u v y block loc (prev S base step) uv

theorem bu_induct (t : BUProduct Q e o L x y) (S : X → X → Prop)
    (base : ∀ a b, SameRow Q a e → SameRow Q b e → S a b)
    (step : ∀ p k d a x u v y, BXBlock Q e o p k d a x → L p k u →
      BUProduct Q e o L a v → S a v → am_mul Q e o u v y → S x y) : S x y := by
  refine (t (fun a b => BUProduct Q e o L a b ∧ S a b)
    (fun _ _ ae be => ⟨bu_start ae be,base _ _ ae be⟩) ?_).2
  intro p k d a x u v y block loc h uv
  exact ⟨bu_push block loc h.1 uv,step p k d a x u v y block loc h.1 h.2 uv⟩

theorem bu_move (w : rw_marked Q e o f M D P) (t : BUProduct Q e o L x y)
    (xa : SameRow Q x a) (yb : SameRow Q y b) : BUProduct Q e o L a b := by
  refine bu_induct t (fun x y => ∀ a b, SameRow Q x a → SameRow Q y b →
    BUProduct Q e o L a b) ?_ ?_ a b xa yb
  · exact fun _ _ xe ye _ _ xa yb =>
      bu_start (am_trans (am_rev xa) xe) (am_trans (am_rev yb) ye)
  rintro p k d m x u v y ⟨hp,nk,pow,hm,no,dm⟩ loc prev _ uv a b xa yb
  exact bu_push ⟨hp,nk,pow,hm,no,am_move w dm am_refl am_refl xa⟩ loc prev
    (am_move w uv am_refl am_refl yb)

#print axioms BULaw
#print axioms BUProduct
#print axioms bu_start
#print axioms bu_push
#print axioms bu_induct
#print axioms bu_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
