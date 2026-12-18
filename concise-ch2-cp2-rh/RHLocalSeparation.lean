import RHLocalRigid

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

/-- Conjugate the shift to move to its predecessor. The composite
    fixes the blank, so rigidity proves reversibility before separation. -/
theorem local_slide (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oe : M o e) :
    Slide Q f (fun x y => ∃ z, M x z ∧ SameRow Q z y) := by
  have run := ((raw_whole sym loop).mp whole).1
  let A := fun x y => ∃ z, M x z ∧ SameRow Q z y
  have p : ContactForward Q f A := contact_saturate m
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left
    (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨_,_,pair,h⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  obtain ⟨H,q,sat⟩ := ge_saturate pair
  obtain ⟨r,orr⟩ := pair.1.1 o
  have zr := (sc_origin pair orr).mp zero
  have oo := sat o r o orr (fun t => ⟨fun h => (zr t h).elim,fun h => (zero t h).elim⟩)
  let N := fun x y => ∃ a b, H a x ∧ A a b ∧ H b y
  obtain ⟨b,surj⟩ := contact_conjugate sym p q
  have on' : N o n := ⟨o,e,oo,⟨e,oe,am_refl⟩,sat _ _ _ h am_refl⟩
  obtain ⟨z,nz⟩ := m.1 n
  have blank := contact_predecessor sym loop zero rot fe run cover nf m oe nz
  have no : A n o := ⟨z,nz,fun t =>
    ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩⟩
  have id {x y z} (xy : N x y) (yz : A y z) : SameRow Q x z := by
    refine local_rigid (M:=Chain N A) sym loop zero rot fe whole cover
      ⟨?_,?_,?_⟩ ⟨n,on',no⟩ ⟨y,xy,yz⟩
    · intro u
      obtain ⟨v,uv⟩ := b.1 u
      obtain ⟨w,vw⟩ := p.1 v
      exact ⟨w,v,uv,vw⟩
    · rintro _ _ _ _ _ nk ⟨_,l,q⟩ ⟨_,r,s⟩ same
      exact p.2.1 nk q s (b.2.1 nk l r same)
    rintro a c ⟨_,l,q⟩ t ft
    exact (b.2.2 l t ft).trans (p.2.2 q t ft)
  have onto : ∀ y, ∃ x, A x y := by
    intro y
    obtain ⟨x,yx⟩ := b.1 y
    obtain ⟨u,xu⟩ := m.1 x
    exact ⟨x,u,xu,am_rev (id yx ⟨u,xu,am_refl⟩)⟩
  refine ⟨⟨p.1,onto,?_⟩,p.2.2⟩
  intro k x y u v nk xu yv
  refine ⟨p.2.1 nk xu yv,?_⟩
  intro same
  obtain ⟨i,ix⟩ := surj onto x
  obtain ⟨j,jy⟩ := surj onto y
  exact b.2.1 nk ix jy (fun t kt =>
    (id ix xu t).trans ((same t kt).trans (id jy yv t).symm))


/-- A single fibre determines joint separation. Translate the
    common transverse reading to the blank and separate there. -/
theorem local_separate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (fibre : ∀ x, Contact.Agree Q f x e → Contact.A Q e x)
    (zero : Origin Q o) (m : ContactForward Q f M) (oe : M o e) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  have run := ((raw_whole sym loop).mp whole).1
  have cover := local_cover sym loop whole rot fe fibre
  have slide := local_slide sym loop zero rot fe whole cover m oe
  intro x y a b
  exact early_separate_f sym loop zero rot fe run cover slide ⟨e,oe,am_refl⟩ loop
    ((frame_directional sym).mp b) ((frame_directional sym).mp a)

/-- With separation the blank transverse fibre is exactly the
    direction of the unit, including all names of each row. -/
theorem local_polar (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (x : X) : Contact.Agree Q f x e ↔ Contact.A Q e x := by
  have run := ((raw_whole sym loop).mp whole).1
  have quiet (a : X) (ea : Contact.A Q e a) : Contact.Agree Q f a e := by
    have base : sx_quiet Q f e := fun t ft et =>
      rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et)
    have miss : sx_quiet Q f a := by
      rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
      · exact fun t _ => z t
      exact oc_quiet sym p h base
    exact (frame_directional sym).mpr (fun t ft =>
      ⟨fun q => (miss t ft q).elim,fun q => (base t ft q).elim⟩)
  refine ⟨?_,quiet x⟩
  intro s
  obtain ⟨a,ea,xa⟩ := raw_projection sym loop whole x
  have ax := both a x (fun t et => (xa t et).symm)
    (fun t ft => (quiet a ea t ft).trans (s t ft).symm)
  exact frame_direction.mpr (am_along (frame_direction.mp ea) ax)

#print axioms local_slide
#print axioms local_separate
#print axioms local_polar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
