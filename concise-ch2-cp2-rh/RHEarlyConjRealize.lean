import RHEarlyConjNorm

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


/-- Every axial value occurs as the transverse reading of a point
    contacting the reference. -/
theorem early_realize (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (whole : WholeReading Q e)
    (eb : Contact.A Q e b) : ∃ x, Q x e ∧ RawRead Q e f x b := by
  have run := ((raw_whole sym loop).mp whole).1
  have rep : ∃ w, Same Q e o w ∧ Contact.Match Q f w e b := by
    rcases contact_reach sym loop run (frame_direction.mp eb) with zb|⟨H,G,h,k⟩
    · exact ⟨o,fun _ _ => Iff.rfl,fun _ _ _ i j _ _ =>
        ⟨fun q => (zero i (sym _ _ q)).elim,fun q => (zb j (sym _ _ q)).elim⟩⟩
    obtain ⟨w,fw⟩ := h.1.1 f
    have quiet := oc_quiet sym h fw (fun t et => hs_perp_line rot fe (rw_align et))
    have unit := (raw_contact sym loop whole f f).mp ((rot.1.edge fe fe).mpr loop)
    exact ⟨w,fun t et => ⟨fun q => (zero t q).elim,fun q => (quiet t et q).elim⟩,
      raw_second unit.2.1 (rb_shift_back (sc_swap sym h)) fw k⟩
  obtain ⟨w,ow,read⟩ := rep
  obtain ⟨x,wx⟩ := slide.toParallel.total w
  have ex := (slide.toParallel.compare (fun q => q e loop) oe wx).mp ow
  refine ⟨x,(ex e (.inl rfl)).mp loop,raw_of_match sym loop run eb ?_⟩
  intro H G p i j fi ej
  have line := ((repeat_paired.mp p).1.2.2 fi f).mp am_unit
  exact (hs_read_aligned sym (slide.along wx) line).symm.trans (read H G p i j fi ej)

/-- A live diagonal at every contact of e is equivalent to the
    impossibility of cancelling the unit by a scalar times its adjoint. -/
theorem early_no_norm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) :
    (∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) ↔
      ¬ ∃ b d u, am_star Q e o b d ∧ am_mul Q e o b d u ∧ AxisSum Q f o e u o := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp whole
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  constructor
  · rintro diag ⟨b,d,u,bd,mul,sum⟩
    have eb := ((early_star_iff sym loop run zero off).mp bd).1
    obtain ⟨x,xe,read⟩ := early_realize sym loop zero rot fe slide oe whole eb
    exact diag x o xe (early_contact_norm sym loop zero rot fe whole cover both xe read bd mul sum) zero
  intro no x a xe read za
  obtain ⟨b,fx⟩ := total f x
  obtain ⟨d,star,_,_⟩ := raw_involution sym loop run fx.1
  have bd := (early_star_iff sym loop run zero off).mpr ⟨fx.1,star⟩
  obtain ⟨u,mul⟩ := early_total sym loop run zero fx.1 d
  obtain ⟨v,uv⟩ := slide.toParallel.total u
  have sum : AxisSum Q f o e u v := ⟨_,slide,oe,uv⟩
  have value := early_contact_norm sym loop zero rot fe whole cover both xe fx bd mul sum
  have va := raw_unique sym loop run value read
  have ao : SameRow Q a o := fun t => ⟨fun h => (za t h).elim,fun h => (zero t h).elim⟩
  exact no ⟨b,d,u,bd,mul,axis_sum_move sym sum am_refl am_refl (am_trans va ao)⟩

#print axioms early_realize
#print axioms early_no_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
