import RHContactForward
import RHContactInverse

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


/-- Preimages and reflection of every reading are forced. Only
    names of the same row are added to the output relation. -/
theorem contact_reverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (m : ContactForward Q f M) (oe : M o e) :
    Slide Q f (fun x y => ∃ z, M x z ∧ SameRow Q z y) := by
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
  have id {x y z} (xy : N x y) (yz : A y z) : SameRow Q x z :=
    contact_cancel sym loop zero rot fe run cover turn b.1 p.1 b.2.1 p.2.1 b.2.2 p.2.2 on' no xy yz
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

/-- A one-way change suffices for the earlier frame theorem. -/
theorem contact_forward_frame (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (m : ContactForward Q f M) (oe : M o e) : ∃ o f R N, hs_frame_input Q e o f R N :=
  ⟨o,f,R,_,⟨sym,zero,.inl loop,rot,fe,
    contact_reverse sym loop zero rot fe run cover turn m oe,⟨e,oe,am_refl⟩,cover,turn⟩,repeat_closure sym loop run⟩

#print axioms contact_reverse
#print axioms contact_forward_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
