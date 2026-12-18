import RHEarlyOperator
import RHEarlyConjPeriod
import RHEarlyLaws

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


/-- Two perpendicular turns take an axial point to its negative.
    Transport the unit and its predecessor by a common scale. -/
theorem early_opposite_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ex : Aligned Q e x) (xy : R x y) (yz : R y z) : IntrinsicSum Q x z o := by
  have ax : AxisSum Q f o x z o := by
    rcases contact_reach sym loop run ex with zx|⟨_,_,h,k⟩
    · have zz := (rot.1.origin yz).mp ((rot.1.origin xy).mp zx)
      have ox : SameRow Q o x := fun t => ⟨fun q => (zero t q).elim,fun q => (zx t q).elim⟩
      have zo : SameRow Q z o := fun t => ⟨fun q => (zz t q).elim,fun q => (zero t q).elim⟩
      exact axis_sum_move sym (axis_sum_left o f z) ox am_refl zo
    obtain ⟨n,nf⟩ := rot.1.right f
    obtain ⟨d,ed⟩ := rot.1.left e
    obtain ⟨a,da⟩ := rot.1.left d
    have na := early_square_mark sym loop zero rot fe slide oe run cover nf ed da
    obtain ⟨l,lo⟩ := slide.toParallel.onto o
    have la := am_trans (am_rev (hs_slide_preimage sym rot fe zero slide oe lo nf)) na
    have ea : AxisSum Q f o e a o := axis_sum_move sym ⟨_,slide,oe,lo⟩ am_refl la am_refl
    obtain ⟨u,au⟩ := h.1.1 a
    obtain ⟨v,ov⟩ := h.1.1 o
    have zv := (sc_origin h ov).mp zero
    have vo : SameRow Q v o := fun t => ⟨fun q => (zv t q).elim,fun q => (zero t q).elim⟩
    have zu := early_conj_twice sym loop zero rot fe slide oe run h ed da k xy yz au
    exact axis_sum_move sym (axis_sum_pair sym zero h ea k au ov) am_refl (am_rev zu) vo
  obtain ⟨A,m,ox,zo⟩ := ax
  obtain ⟨B,q,oo,xx⟩ := axis_sum_left (Q := Q) o e x
  exact (early_intrinsic sym loop zero rot fe run cover both slide oe x z o).mpr
    ⟨A,B,m,q,⟨x,ox,xx⟩,o,zo,oo⟩

/-- The first reading of any point cancels the first reading of
    its double turn. The second reading follows by one more turn. -/
theorem early_opposite_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (xy : R x y) (yz : R y z) (sum : IntrinsicSum Q x z t) : Same Q e t o := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨a,ea,xa⟩ := raw_projection sym loop whole x
  obtain ⟨b,ab⟩ := rot.1.left a
  obtain ⟨c,bc⟩ := rot.1.left b
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left (fun ⟨s,fs,ns⟩ => hs_perp_line rot nf (rw_align fs) ns)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run en).resolve_left (fun q => q n nn)
  have xn := rsl_read sym p h ((frame_directional sym).mp xa)
  have yb := hs_turn_same rot.1 nf xy ab xn
  have zc := hs_turn_same rot.1 fe yz bc yb
  have ac := early_opposite_axis sym loop zero rot fe run cover both slide oe
    (frame_direction.mp ea) ab bc
  have probe := (early_intrinsic_reversible sym loop zero rot fe run cover both slide oe).toProbeSum
  exact probe.compatible (fun q => q e loop) ((frame_directional sym).mp xa) zc sum ac

/-- The perpendicular turn squares to minus identity without a
    four-cycle on the scalar axis. -/
theorem early_perp_square (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (xy : R x y) (yz : R y z) : IntrinsicSum Q x z o := by
  have run := ((raw_whole sym loop).mp whole).1
  have probe := (early_intrinsic_reversible sym loop zero rot fe run cover both slide oe).toProbeSum
  obtain ⟨t,xz⟩ := probe.total x z
  obtain ⟨u,tu⟩ := rot.1.left t
  obtain ⟨v,zv⟩ := rot.1.left z
  obtain ⟨r,orr⟩ := rot.1.left o
  have zr := (rot.1.origin orr).mp zero
  have a := early_opposite_read sym loop zero rot fe whole cover both slide oe xy yz xz
  have b := early_opposite_read sym loop zero rot fe whole cover both slide oe yz zv
    (push_sum rot.1 xy zv tu xz)
  have ur : Same Q e u r := fun i ei => (b i ei).trans
    ⟨fun q => (zero i q).elim,fun q => (zr i q).elim⟩
  have row := both t o ((frame_directional sym).mpr a)
    ((frame_directional sym).mpr (hs_turn_same rot.1.flip fe tu orr ur))
  exact (ir_carry_sum (dc_rows sym) am_refl am_refl row).mp xz

/-- A paired motion using the same change in both slots keeps the
    reference direction. Its image of e differs from the perpendicular
    image, which has no contact anywhere on that direction. -/
theorem early_distinct_turns (loop : Q e e) (rot : hs_perp_motion Q R)
    (p : Contact.Paired Q H H) (ei : H e i) (ed : R e d) : ¬ SameRow Q i d := by
  intro row
  have dir := frame_direction.mp ((p.1.2.2 ei e).mp (.inl (fun _ => Iff.rfl)))
  exact rot.2 e d ed i (total_aligned_flip dir) ((row d).mpr ((rot.1.edge ed ed).mp loop))

/-- The same-scale change is inverted when passed through a
    perpendicular turn. -/
theorem early_opposite_inverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (slide : Slide Q f T) (oe : T o e) (p : Contact.Paired Q H H)
    (xy : H x y) (xu : R x u) (yl : R y l) (ku : H k u) : SameRow Q l k :=
  early_conj_motion sym loop zero rot fe slide oe run (repeat_paired.mp p) xy xu yl ku

/-- The two orders of composition cancel. Both squares act as
    minus identity, hence they agree on every row. -/
theorem early_opposite (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (p : Contact.Paired Q H H) (ei : H e i) (step : H i n)
    (nb : H n b) (be : H b e) (ne : ¬ Contact.Row Q e n)
    (xy : H x y) (yz : H y z) (xu : R x u) (uv : R u v) (yl : R y l) (uk : H u k) :
    SameRow Q z v ∧ IntrinsicSum Q x z o ∧ IntrinsicSum Q x v o ∧ IntrinsicSum Q l k o := by
  have run := ((raw_whole sym loop).mp whole).1
  have hh := early_half sym loop zero rot fe whole cover both slide oe p ei step nb be ne xy yz
  have rr := early_perp_square sym loop zero rot fe whole cover both slide oe xu uv
  have zv := (early_abelian sym loop zero rot fe run cover both slide oe).2.2.2.2.1 hh rr am_refl
  obtain ⟨t,tu⟩ := p.1.2.1 u
  have lt := early_opposite_inverse sym loop zero rot fe run slide oe p xy xu yl tu
  have tk := early_half sym loop zero rot fe whole cover both slide oe p ei step nb be ne tu uk
  exact ⟨zv,hh,rr,(ir_carry_sum (dc_rows sym) lt am_refl am_refl).mpr tk⟩

#print axioms early_opposite_axis
#print axioms early_opposite_read
#print axioms early_perp_square
#print axioms early_distinct_turns
#print axioms early_opposite_inverse
#print axioms early_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
