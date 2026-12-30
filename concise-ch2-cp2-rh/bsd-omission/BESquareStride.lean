import BESquareSupply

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- Each side of the comparison may be read one spacing earlier.
    If the spacing misses the index, all four readings vanish. -/
theorem be_square_lift (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ra : Aligned Q e a)
    (rel : BEFilter Q e o p a F G) :
    BEFilter Q e o p a (BKStride Q e o F p) (BKStride Q e o G p) := by
  intro n x y z t hn nn nx ny nz nt
  have first := bk_stride w data hp np
  have second := bk_stride w first hp np
  have third := bk_stride w second hp np
  have other := bk_stride w out hp np
  rcases nx with ⟨d,hd,pd,dx⟩|⟨miss,xo⟩
  · have nd := fun do' => nn ((am_zero w pd).mpr (.inr do'))
    obtain ⟨i,di⟩ := first.1 d hd nd
    obtain ⟨j,dj⟩ := second.1 d hd nd
    obtain ⟨k,dk⟩ := out.1 d hd nd
    exact be_square_rows w (rel d x i j k hd nd dx di dj dk) am_refl
      (second.2.2 n n i y hn nn am_refl (.inl ⟨d,hd,pd,di⟩) ny)
      (third.2.2 n n j z hn nn am_refl (.inl ⟨d,hd,pd,dj⟩) nz)
      (other.2.2 n n k t hn nn am_refl (.inl ⟨d,hd,pd,dk⟩) nt)
  have yo := second.2.2 n n y o hn nn am_refl ny (.inr ⟨miss,am_refl⟩)
  have zo := third.2.2 n n z o hn nn am_refl nz (.inr ⟨miss,am_refl⟩)
  have to' := other.2.2 n n t o hn nn am_refl nt (.inr ⟨miss,am_refl⟩)
  exact ⟨o,o,o,am_move w (am_zero_right w (cd_axis w hp)) am_refl (am_rev zo) am_refl,
    am_move w (am_zero_right w ra) am_refl (am_rev yo) am_refl,
    (rc_add_zero w am_refl).mpr xo,(rc_add_zero w am_refl).mpr to'⟩

/-- Two consecutive strides by p equal one by p², including misses
    at the first and at the second division. -/
theorem be_square_pair (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (pp : am_mul Q e o p p m)
    (move : ∀ d y, F d y → G d y)
    (read : BKStride Q e o (BKStride Q e o F p) p n x) :
    BKStride Q e o G m n x := by
  rcases read with ⟨q,hq,pq,inner⟩|⟨miss,xo⟩
  · rcases inner with ⟨d,hd,pd,hit⟩|⟨miss,xo⟩
    · exact .inl ⟨d,hd,am_compose w pp pd pq,move d x hit⟩
    exact .inr ⟨fun yes => miss (bhc_unscale w np hp pp pq yes),xo⟩
  exact .inr ⟨fun yes => miss (cd_trans w ⟨p,hp,pp⟩ yes),xo⟩

#print axioms be_square_lift
#print axioms be_square_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
