import BXBlock
import BXCount
import BXRepeat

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


/-- Read a positive repetition at the measured displacement.
    On a critical reduction we omit the factor, so its positive
    coefficients are blank. The unit is supplied separately. -/
def BXLocal (Q : X → X → Prop) (e o c p k u : X) : Prop :=
  (BQCritical Q e o p c ∧ SameRow Q u o) ∨
  (¬ BQCritical Q e o p c ∧ ∃ N z h,
    BQCount Q e o p c N ∧ IntrinsicSum Q N z o ∧ BQRepeat Q e o p z k u h)

/-- Read the product of indices and of their column entries together.
    A prime is exhausted at its first use. No order is specified. -/
def BXProduct (Q : X → X → Prop) (e o c x y : X) : Prop :=
  ∀ S : X → X → Prop, (∀ a b, SameRow Q a e → SameRow Q b e → S a b) →
    (∀ p k d a x u v y, BXBlock Q e o p k d a x → BXLocal Q e o c p k u →
      S a v → am_mul Q e o u v y → S x y) → S x y

theorem bx_start (xe : SameRow Q x e) (ye : SameRow Q y e) :
    BXProduct Q e o c x y := fun _ base _ => base x y xe ye

theorem bx_push (block : BXBlock Q e o p k d a x) (loc : BXLocal Q e o c p k u)
    (prev : BXProduct Q e o c a v) (uv : am_mul Q e o u v y) :
    BXProduct Q e o c x y :=
  fun S base step => step p k d a x u v y block loc (prev S base step) uv

theorem bx_induct (t : BXProduct Q e o c x y) (S : X → X → Prop)
    (base : ∀ a b, SameRow Q a e → SameRow Q b e → S a b)
    (step : ∀ p k d a x u v y, BXBlock Q e o p k d a x → BXLocal Q e o c p k u →
      BXProduct Q e o c a v → S a v → am_mul Q e o u v y → S x y) : S x y := by
  refine (t (fun a b => BXProduct Q e o c a b ∧ S a b)
    (fun _ _ ae be => ⟨bx_start ae be,base _ _ ae be⟩) ?_).2
  intro p k d a x u v y block loc h uv
  exact ⟨bx_push block loc h.1 uv,step p k d a x u v y block loc h.1 h.2 uv⟩

theorem bx_move (w : rw_marked Q e o f M D P) (t : BXProduct Q e o c x y)
    (xa : SameRow Q x a) (yb : SameRow Q y b) : BXProduct Q e o c a b := by
  refine bx_induct t (fun x y => ∀ a b, SameRow Q x a → SameRow Q y b →
    BXProduct Q e o c a b) ?_ ?_ a b xa yb
  · exact fun _ _ xe ye _ _ xa yb =>
      bx_start (am_trans (am_rev xa) xe) (am_trans (am_rev yb) ye)
  rintro p k d m x u v y ⟨hp,nk,pow,hm,no,dm⟩ loc prev _ uv a b xa yb
  exact bx_push ⟨hp,nk,pow,hm,no,am_move w dm am_refl am_refl xa⟩ loc prev
    (am_move w uv am_refl am_refl yb)

theorem bx_input (w : rw_marked Q e o f M D P) (t : BXProduct Q e o c x y) :
    rc_count Q e o x ∧ ¬ SameRow Q x o := by
  refine t (fun x _ => rc_count Q e o x ∧ ¬ SameRow Q x o) ?_ ?_
  · exact fun _ _ xe _ => ⟨count_move w (count_one w) (am_rev xe),
      fun xo => am_one_live w (am_trans (am_rev xe) xo)⟩
  intro p k d a x u v y block _ _ _
  obtain ⟨_,_,_,hx,nx,_⟩ := bx_block_info w block
  exact ⟨hx,nx⟩

#print axioms BXLocal
#print axioms BXProduct
#print axioms bx_start
#print axioms bx_push
#print axioms bx_induct
#print axioms bx_move
#print axioms bx_input
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
