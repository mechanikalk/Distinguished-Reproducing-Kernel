import RHEarlyBalance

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


/-- The second slot transforms by precisely the original scalar.
    This applies to every vector, including the blank. -/
theorem early_scale_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (r : RawRead Q e x y a) (ky : am_mul Q e o k y z) (ka : am_mul Q e o k a b) :
    RawRead Q e x z b := by
  rcases (early_action sym loop run zero off).mp ky with ⟨zk,zz⟩|⟨_,_,p,h,g⟩
  · have bo := early_single sym loop run zero off ka
      ((early_action sym loop run zero off).mpr (.inl ⟨zk,zero⟩))
    have zb : Origin Q b := fun t u => zero t ((bo t).mp u)
    exact ⟨.inr (fun ⟨i,_,u⟩ => zb i u),fun _ _ _ i j _ _ =>
      ⟨fun t => (zz i (sym _ _ t)).elim,fun t => (zb j (sym _ _ t)).elim⟩,.inl zb⟩
  obtain ⟨t,at'⟩ := p.1.1 a
  have tb := early_single sym loop run zero off (am_of p h at') ka
  have et := frame_direction.mpr ((p.1.2.2 at' e).mp (frame_direction.mp r.1))
  exact early_rename sym loop run
    (raw_of_match sym loop run et (raw_second r.2.1 (rb_shift_back (sc_swap sym p)) g at')) tb

/-- Scaling the unit and the blank. -/
theorem early_scale_mark (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (ea : Contact.A Q e a) : am_mul Q e o a e a ∧ am_mul Q e o a o o := by
  rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
  · exact ⟨(early_action sym loop run zero off).mpr (.inl ⟨z,z⟩),
      (early_action sym loop run zero off).mpr (.inl ⟨z,zero⟩)⟩
  obtain ⟨r,orr⟩ := p.1.1 o
  have zr := (sc_origin p orr).mp zero
  have ro : SameRow Q r o := fun t => ⟨fun u => (zr t u).elim,fun u => (zero t u).elim⟩
  exact ⟨am_of p h h,early_mul_move sym loop run zero off (am_of p h orr) am_refl am_refl ro⟩

/-- An orthogonal pair of self-contacting points reads exactly the
    unit on the diagonal and the blank in both other cells. -/
theorem early_orthogonal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (whole : WholeReading Q e)
    (cc : Q c c) (cd : R c d) :
    RawRead Q e c c e ∧ RawRead Q e d d e ∧ RawRead Q e c d o ∧ RawRead Q e d c o := by
  have eo : Contact.A Q e o := .inr (fun ⟨t,_,h⟩ => zero t h)
  refine ⟨(raw_contact sym loop whole c c).mp cc,
    (raw_contact sym loop whole d d).mp ((rot.1.edge cd cd).mp cc),⟨eo,?_,.inl zero⟩,
    ⟨eo,?_,.inl zero⟩⟩
  · intro H G p i j ci _
    have ici := ((repeat_paired.mp p).1.2.2 ci c).mp am_unit
    exact ⟨fun h => (rot.2 c d cd i (total_aligned_flip ici) h).elim,
      fun h => (zero j (sym _ _ h)).elim⟩
  intro H G p i j di _
  have di' := ((repeat_paired.mp p).1.2.2 di d).mp am_unit
  exact ⟨fun h => (hs_perp_line rot cd di' (sym _ _ h)).elim,fun h => (zero j (sym _ _ h)).elim⟩

#print axioms early_scale_read
#print axioms early_scale_mark
#print axioms early_orthogonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
