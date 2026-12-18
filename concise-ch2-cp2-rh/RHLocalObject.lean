import RHLocalGenerate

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

/-- Every live point silent at the unit is a paired image of f.
    This supplies the return direction of the turn and reciprocity
    of zero readings at the unit. -/
theorem local_reciprocal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) :
    (∀ j, R e j → Contact.A Q f j) ∧
    (∀ k, ¬ Origin Q k → sx_quiet Q e k → sx_quiet Q k e) := by
  have run := ((raw_whole sym loop).mp whole).1
  constructor
  · intro j ej
    have live : ¬ Origin Q j := fun z => (rot.1.origin ej).mpr z e loop
    have jo : Same Q e j o := fun t et =>
      ⟨fun h => (rot.2 e j ej t (total_aligned_flip (rw_align et)) (sym _ _ h)).elim,
        fun h => (zero t h).elim⟩
    obtain ⟨_,_,p,fj⟩ := local_transverse sym loop zero rot fe run cover live jo
    exact frame_direction.mpr ((p.1.2.2 fj f).mp am_unit)
  intro k live ek
  have ko : Same Q e k o := fun t et =>
    ⟨fun h => (ek t et h).elim,fun h => (zero t h).elim⟩
  obtain ⟨_,_,p,fk⟩ := local_transverse sym loop zero rot fe run cover live ko
  have eo : Same Q f e o := fun t ft =>
    ⟨fun h => (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ h)).elim,
      fun h => (zero t h).elim⟩
  exact fun t kt et => zero t ((rsl_read sym p fk eo t kt).mp et)

/-- With an available reversible unit change, the exact additional
    content of the two-direction requirement is mutual silence at
    the unit, return to the transverse axis and single generation. -/
theorem local_object_iff (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (zero : Origin Q o) (slide : Slide Q f T) (oe : T o e)
    (turn : ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) :
    (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ↔
    (∀ j, R e j → Contact.A Q f j) ∧
    (∀ k, ¬ Origin Q k → sx_quiet Q e k → sx_quiet Q k e) ∧
    (∀ C : X → Prop, C e →
      (∀ x y, R x y → C x → C y) →
      (∀ H G, Contact.Paired Q H G → ∀ x y, H x y → C x → C y) →
      (∀ x y z, IntrinsicSum Q x y z → C x → C y → C z) → ∀ x, C x) := by
  constructor
  · intro both
    have fibre := fun x => (local_polar sym loop whole rot fe both x).mp
    have cover := local_cover sym loop whole rot fe fibre
    have pair := local_reciprocal sym loop zero rot fe whole cover
    exact ⟨pair.1,pair.2,local_generated sym loop zero rot fe whole cover both slide oe turn⟩
  rintro ⟨axis,recip,generate⟩
  exact local_from_generation sym loop whole rot fe zero slide oe axis recip generate

/-- If two applications of the perpendicular motion agree with the
    square of the scalar turn on f, the directional return is automatic. -/
theorem local_square_axis (fe : R f e) (p : Contact.Paired Q H H)
    (square : ∀ x y z u v, H x y → H y z → R x u → R u v → Contact.Row Q z v) :
    ∀ j, R e j → Contact.A Q f j := by
  intro j ej
  obtain ⟨u,fu⟩ := p.1.1 f
  obtain ⟨z,uz⟩ := p.1.1 u
  have q := repeat_paired.mp p
  have fz := (q.1.2.2 uz f).mp ((q.1.2.2 fu f).mp am_unit)
  exact frame_direction.mpr (am_along fz (square _ _ _ _ _ fu uz fe ej))

/-- No two-dimensional premise occurs here. A shared square, the
    reciprocal blank, one reversible step and generation suffice. -/
theorem local_dimension (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (zero : Origin Q o) (slide : Slide Q f T) (oe : T o e)
    (p : Contact.Paired Q H H)
    (square : ∀ x y z u v, H x y → H y z → R x u → R u v → Contact.Row Q z v)
    (recip : ∀ k, ¬ Origin Q k → sx_quiet Q e k → sx_quiet Q k e)
    (generate : ∀ C : X → Prop, C e →
      (∀ x y, R x y → C x → C y) →
      (∀ H G, Contact.Paired Q H G → ∀ x y, H x y → C x → C y) →
      (∀ x y z, IntrinsicSum Q x y z → C x → C y → C z) → ∀ x, C x) :
    (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
    (∀ k, ¬ Origin Q k → ∃ u, ¬ Origin Q u ∧ Contact.Agree Q k u o ∧ ¬ Contact.Row Q u o) ∧
    (∀ x, ∃ a b u v z, RawRead Q e e x a ∧ RawRead Q e f x b ∧
      am_mul Q e o a e u ∧ am_mul Q e o b f v ∧ IntrinsicSum Q u v z ∧
      Contact.Row Q z x ∧
      (∀ i j, RawRead Q e e x i → RawRead Q e f x j → Contact.Row Q a i ∧ Contact.Row Q b j)) := by
  have axis := local_square_axis fe p square
  have both := local_from_generation sym loop whole rot fe zero slide oe axis recip generate
  have cover := local_cover sym loop whole rot fe (fun x => (local_polar sym loop whole rot fe both x).mp)
  exact ⟨both,fun _ nk => local_one_misses sym zero rot nk,
    local_span sym loop zero rot fe whole cover both slide oe⟩

#print axioms local_reciprocal
#print axioms local_object_iff
#print axioms local_square_axis
#print axioms local_dimension
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
