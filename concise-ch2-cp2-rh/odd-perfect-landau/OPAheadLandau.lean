import OPAheadPrime


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Unbounded prime norms are equivalent to unbounded positive
    even inputs whose first later shared prime occurs beyond
    the double. Existence of the first hit is unconditional. -/
theorem op_ahead_landau (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) :
    (∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
    (∀ b, rc_count Q e o b → ∃ y c r v x, rc_count Q e o y ∧ CountDvd Q e o d y ∧
      Smaller Q e o b y ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧ am_mul Q e o d y v ∧
      OPAheadNext Q e o d y r x ∧ Smaller Q e o v x) := by
  constructor
  · intro many b hb
    have one := count_one w
    have hd := rc_succ one two
    obtain ⟨t,be⟩ := (an_group w).reversible.toProbeSum.total b e
    obtain ⟨y,c,r,hy,ty,yy,ce,prime⟩ := many t (rc_succ hb be)
    have ey := op_limit_strict w one hy ⟨b,hb,an_swap w be⟩ ty
    have ny := op_pow_positive w ey
    have dy := (cd_decide w hd hy).resolve_right fun odd => read_no_back w ey
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ((op_square_odd w two hy odd yy ce).2.mp prime)⟩
    obtain ⟨v,_,dv⟩ := cd_mul w hd hy
    obtain ⟨x,next⟩ := op_ahead_next w two hy ny dy yy ce
    exact ⟨y,c,r,v,x,hy,dy,op_limit_strict w hb hy ⟨e,one,be⟩ ty,yy,ce,dv,next,
      (op_ahead_prime w two hy ny dy yy ce dv next prime).1⟩
  intro pass b hb
  obtain ⟨y,c,r,v,x,hy,dy,by',yy,ce,dv,next,vx⟩ := pass b hb
  have ny : ¬ SameRow Q y o := fun yo =>
    read_no_back w by' ⟨b,hb,an_swap w ((rc_add_zero w yo).mpr am_refl)⟩
  exact ⟨y,c,r,hy,by',yy,ce,(op_ahead_decide w two three hy ny dy yy ce dv next).1.mpr vx⟩

#print axioms op_ahead_landau
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
