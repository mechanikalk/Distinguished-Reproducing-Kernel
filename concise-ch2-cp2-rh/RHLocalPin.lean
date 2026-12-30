import RHLocalPinBlank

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

/-- The blank predecessor forces every point missed by both
    readings to be blank. No separation assumption is used. -/
theorem pin_hidden (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e)
    (pin : ∀ x, Q x e → sx_quiet Q f x → SameRow Q x e)
    (move : ∃ a H G, ¬ SameRow Q e a ∧ sc_pair Q H G ∧ H e a ∧ H a e)
    (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨n,nf⟩ := rot.1.right f
  obtain ⟨z,nz⟩ := m.1 n
  have en := pin_predecessor_axis sym loop whole rot fe nf m fy ye pin
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  have zero := pin_predecessor_blank sym loop whole rot fe nf m fy ye pin move en nz
  obtain ⟨u,xu⟩ := m.1 x
  have ue := pin_landing loop rot fe m fy ye pin ex fx xu
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run en).resolve_left (fun b => b n nn)
  refine pin_clear sym loop run en nn ?_ ex
  apply rw_align
  right
  rintro ⟨t,nt,xt⟩
  have live : ¬ Origin Q t := fun b => b n (sym _ _ nt)
  have uz := m.2.1 live xu nz (rb_shift_meet sym xt nt)
  obtain ⟨v,vt⟩ := p.2.1.2.1 t
  have ev := (p.2.2 h vt).mpr nt
  obtain ⟨w,tw,uw⟩ := rw_hit sym
    (rw_line.mpr ((p.2.1.2.2 vt t).mpr am_unit)) ((ue v).mpr ev)
  exact zero w ((uz w tw).mp uw)

/-- The one contact of the unit inside its transverse fibre suffices
    to identify the entire fibre with the direction of the unit. -/
theorem local_pin_fibre (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e)
    (turn : ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n)
    (pin : ∀ x, Q x e → Contact.Agree Q f x e → Contact.Row Q x e) :
    ∀ x, Contact.Agree Q f x e → Contact.A Q e x := by
  have base : sx_quiet Q f e := fun t ft et =>
    rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et)
  have test : ∀ x, Q x e → sx_quiet Q f x → SameRow Q x e :=
    fun a ae fa => pin a ae ((frame_directional sym).mpr (fun t ft =>
      ⟨fun q => (fa t ft q).elim,fun q => (base t ft q).elim⟩))
  intro x fx
  have miss : sx_quiet Q f x := fun t ft xt =>
    base t ft ((fx t (frame_direction.mpr (rw_align ft))).mp xt)
  rcases pin_split sym loop whole test miss with along|ex
  · exact frame_direction.mpr along
  have blank := pin_hidden sym loop whole rot fe m fy ye test (early_orbit loop turn).2 ex miss
  exact .inr (fun ⟨t,_,xt⟩ => blank t xt)

#print axioms pin_hidden
#print axioms local_pin_fibre
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
