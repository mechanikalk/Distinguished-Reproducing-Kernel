import RHShearRank
import RHEarlyJoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- Move the direction of a transverse live point back to
    the unit. Silence there can be read in either order. -/
theorem shear_transverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (live : ¬ Origin Q n) (silent : Same Q e n o) : Same Q n e o := by
  obtain ⟨u,un⟩ := rot.1.right n
  have fu := rr_quiet rot.1.flip fe un (fun t et nt => zero t ((silent t et).mp nt))
  have eu := (cover u).resolve_left (fun ⟨t,ft,ut⟩ => fu t ft ut)
  obtain ⟨H,_,p,h⟩ := (contact_reach sym loop run eu).resolve_left
    (fun z => live ((rot.1.origin un).mp z))
  obtain ⟨d,ed⟩ := rot.1.left e
  have dn : ir_push R H d n := ⟨e,u,ed,un,h⟩
  intro t nt
  have dt := total_aligned_flip
    (((ir_pair rot.1 p).1.2.2 dn t).mpr (total_aligned_flip (rw_align nt)))
  exact ⟨fun et => (hs_perp_line rot ed dt et).elim,fun ot => (zero t ot).elim⟩

/-- If a contact x has a blank diagonal reading, solve x+n=e
    and n+u=o. The reading of n at x equals the reading of e.
    Then n contacts its own opposite u. -/
theorem shear_isotropic (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (rev : Seed.Reversible Q (IntrinsicSum Q))
    (xe : Q x e) (read : RawRead Q e x x o) :
    ∃ n u, IntrinsicSum Q n u o ∧ Q n u := by
  have nx : ¬ Origin Q x := fun z => z e xe
  have ne : ¬ Origin Q e := fun z => z e loop
  have xx := early_diag_silent sym loop zero rot fe run cover xe read
  obtain ⟨n,xn⟩ := rev.onto x e
  have en := rev.toProbeSum.compatible nx xx (fun _ _ => Iff.rfl) xn
    (rev.toProbeSum.zero zero n).1
  have xn' : Q n x := (en x (.inl rfl)).mp (sym x e xe)
  have nn : ¬ Origin Q n := fun z => z x xn'
  have no := rev.back ne xn (rev.toProbeSum.zero zero x).2 (rb_shift_meet sym loop xe)
  have eo := shear_transverse sym loop zero rot fe run cover nn no
  obtain ⟨u,nu⟩ := rev.onto n o
  have xu := rev.back nn (frame_swap xn) nu eo
  exact ⟨n,u,nu,sym u n ((xu n (.inl rfl)).mp (sym n x xn'))⟩

/-- Absence of a diagonal contact in the opposite reading
    forces the same four-cycle as point recognition. -/
theorem shear_cycle (common : (∀ x y, Q x y → Q y x) ∧ Q e e ∧ WholeReading Q e ∧
    ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e)
    (off : ∀ b n u, Origin Q b → IntrinsicSum Q n u b → ¬ Q n u) :
    ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n := by
  apply (early_alternatives common).2.2.mp
  obtain ⟨sym,loop,whole,_,_,_,_,tr,fe,ej,jj,quiet,both,_,_,m,fy,ye⟩ := common
  obtain ⟨rot,o,_,zero,slide,oe,cover⟩ := early_prepare sym loop whole tr fe ej jj quiet both m fy ye
  have run := ((raw_whole sym loop).mp whole).1
  have rev := early_intrinsic_reversible sym loop zero rot fe run cover both slide oe
  intro x a xe read blank
  have ao : SameRow Q a o := fun t =>
    ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩
  have value : RawRead Q e x x o := by
    apply raw_of_match sym loop run (.inr (fun ⟨i,_,oi⟩ => zero i oi))
    exact fun _ _ p _ j h g => (read.2.1 _ _ p _ j h g).trans (rw_column sym ao)
  obtain ⟨n,u,nu,hit⟩ := shear_isotropic sym loop zero rot fe run cover rev xe value
  exact off _ n u zero nu hit

#print axioms shear_transverse
#print axioms shear_isotropic
#print axioms shear_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
