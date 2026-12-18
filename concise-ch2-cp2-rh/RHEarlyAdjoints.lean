import RHEarlyOperator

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- A common change in both slots preserves every comparison.
    It respects addition, and it commutes with scalar multiplication. -/
theorem early_operator_linear (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (slide : Slide Q f T) (oe : T o e)
    (p : Contact.Paired Q H H) (xu : H x u) (yv : H y v) :
    Contact.Match Q u v x y ∧
    (∀ z t, H z t → (IntrinsicSum Q x y z ↔ IntrinsicSum Q u v t)) ∧
    (∀ a, am_mul Q e o a x y → am_mul Q e o a u v) := by
  have run := ((raw_whole sym loop).mp whole).1
  have comm : hs_pair_order Q := early_order sym loop zero rot fe run slide oe
  have h := repeat_paired.mp p
  have map : Bridge Q Q H := ⟨h.1.1,h.1.2.1,h.2.2⟩
  refine ⟨?_,fun z t zt => ⟨push_sum map xu yv zt,push_sum map.flip xu yv zt⟩,?_⟩
  · intro A B pair l r ul xr
    obtain ⟨s,rs⟩ := h.1.1 r
    have ls := comm h (repeat_paired.mp pair) xu ul xr rs
    exact (ls v).trans (h.2.2 rs yv).symm
  intro a ax
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  rcases (early_action sym loop run zero off).mp ax with ⟨za,zy⟩|⟨_,_,q,ea,xy⟩
  · exact (early_action sym loop run zero off).mpr (.inl ⟨za,(sc_origin h yv).mp zy⟩)
  obtain ⟨w,uw⟩ := q.1.1 u
  exact early_mul_move sym loop run zero off (am_of q ea uw) am_refl am_refl
    (comm h q xu uw xy yv)

/-- On all vectors, the third power is the negative of the first
    and the fourth power is the identity, up to row equality. -/
theorem early_fourth (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (p : Contact.Paired Q H H) (ei : H e i) (step : H i n)
    (nb : H n b) (be : H b e) (ne : ¬ Contact.Row Q e n)
    (xu : H x u) (uv : H u v) (vw : H v z) (zt : H z t) :
    IntrinsicSum Q u z o ∧ SameRow Q x t := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨_,_,_,comm,cancel,_⟩ := early_abelian sym loop zero rot fe run cover both slide oe
  have half := early_half sym loop zero rot fe whole cover both slide oe p ei step nb be ne xu uv
  have last := early_half sym loop zero rot fe whole cover both slide oe p ei step nb be ne vw zt
  obtain ⟨r,vx⟩ := (early_intrinsic_reversible sym loop zero rot fe run cover both slide oe).toProbeSum.total v x
  exact ⟨early_half sym loop zero rot fe whole cover both slide oe p ei step nb be ne uv vw,
    cancel vx last (am_rev (comm half vx))⟩

/-- If the readings of (Jx,y) and (x,Jy) are r and s, then
    r+s is the blank. This is skew-adjointness on the full plane. -/
theorem early_skew (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (p : Contact.Paired Q H H) (ei : H e i) (step : H i n)
    (nb : H n b) (be : H b e) (ne : ¬ Contact.Row Q e n)
    (xu : H x u) (yv : H y v) (uy : RawRead Q e u y r) (xv : RawRead Q e x v s) :
    IntrinsicSum Q r s o := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp whole
  obtain ⟨a,xy⟩ := total x y
  obtain ⟨l,la⟩ := p.1.2.1 a
  obtain ⟨m,am⟩ := p.1.1 a
  have h := repeat_paired.mp p
  have lread := early_pair_first sym loop run (early_order sym loop zero rot fe run slide oe) h xu la xy
  have dir := frame_direction.mpr ((h.1.2.2 am e).mp (frame_direction.mp xy.1))
  have mread := raw_of_match sym loop run dir (raw_second xy.2.1 (rb_shift_back h) yv am)
  have lr := raw_unique sym loop run lread uy
  have ms := raw_unique sym loop run mread xv
  exact (ir_carry_sum (dc_rows sym) lr ms am_refl).mp
    (early_half sym loop zero rot fe whole cover both slide oe p ei step nb be ne la am)

/-- Moving the square from one argument to the other leaves the
    complete set of readings unchanged, with the same output names. -/
theorem early_self (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (p : Contact.Paired Q H H) (ei : H e i) (step : H i n)
    (nb : H n b) (be : H b e) (ne : ¬ Contact.Row Q e n)
    (xu : H x u) (ur : H u r) (yv : H y v) (vs : H v s) (a : X) :
    RawRead Q e r y a ↔ RawRead Q e x s a := by
  obtain ⟨k,sk⟩ := p.1.1 s
  obtain ⟨l,kl⟩ := p.1.1 k
  have yl := (early_fourth sym loop zero rot fe whole cover both slide oe p ei step nb be ne yv vs sk kl).2
  have first := (early_operator_linear sym loop zero rot fe whole slide oe p xu sk).1
  have second := (early_operator_linear sym loop zero rot fe whole slide oe p ur kl).1
  have row : Contact.Match Q r y r l := fun _ _ q _ _ h g =>
    (rw_column sym yl).trans (sc_row (repeat_paired.mp q) h g l)
  have eq := raw_chain row (raw_chain second first)
  have run := ((raw_whole sym loop).mp whole).1
  exact ⟨fun h => raw_of_match sym loop run h.1 (raw_chain (raw_flip eq) h.2.1),
    fun h => raw_of_match sym loop run h.1 (raw_chain eq h.2.1)⟩

#print axioms early_operator_linear
#print axioms early_fourth
#print axioms early_skew
#print axioms early_self
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
