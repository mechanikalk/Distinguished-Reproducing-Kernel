import RHRepeatSupply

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


/-- The reference direction is reached by a paired change for each
    live value. This only uses the motion obtained from a comparison. -/
theorem contact_reach (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ea : Aligned Q e a) :
    Origin Q a ∨ ∃ H G, sc_pair Q H G ∧ H e a := by
  rcases repeat_roots sym loop run a ea with z|⟨H,G,u,h,eu,ua⟩
  · exact .inl z
  exact .inr ⟨_,_,sc_join h h,u,eu,ua⟩

/-- Extend placement at a contact of the mark to any row,
    by first carrying a transverse contact to the reference axis.
    This is the argument of SignedShiftPlane with the new axis proof. -/
theorem contact_every (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (x : X) : ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  rcases cover x with ⟨t,ft,xt⟩|ex
  · obtain ⟨y,xy⟩ := rot.1.left x
    obtain ⟨u,tu,_,eu⟩ := rot.1.ray fe ft
    have yu := (rot.1.edge xy tu).mp xt
    obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (rw_align eu)).resolve_left
      (fun z => z y (sym _ _ yu))
    have localTurn : ∀ t, Q t e →
        ∃ a V, Bridge Q Q V ∧ V t a ∧ ∃ A B, sc_pair Q A B ∧ A e a := by
      intro t te
      obtain ⟨a,V,g,ta,ea⟩ := turn t te
      exact ⟨a,V,g,ta,(contact_reach sym loop run ea).resolve_left
        (fun z => (g.origin ta).mpr z e te)⟩
    obtain ⟨b,D,d,yb,eb⟩ := lc_touch sym localTurn p h yu
    exact ⟨b,_,bridge_chain rot.1 d,⟨y,xy,yb⟩,eb⟩
  have id : Bridge Q Q Eq := ⟨fun a => ⟨a,rfl⟩,fun a => ⟨a,rfl⟩,
    by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  exact ⟨x,Eq,id,rfl,ex⟩

/-- A test that preserves agreement with the blank in every
    nonblank direction can only move x along its own direction. -/
theorem contact_radial (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (lift : ∀ k, ¬ Origin Q k → Same Q k x o → Same Q k y o) :
    Aligned Q x y := by
  obtain ⟨a,V,d,xa,ea⟩ := contact_every sym loop rot fe run cover turn x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨k,kf⟩ := d.right f
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have nk : ¬ Origin Q k := fun z => nf ((d.origin kf).mp z)
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have quiet := hs_axis_quiet sym rot fe zero
    (fun h => hs_closure_axes zero sym (repeat_closure sym loop run) h) off ea
  have kx := rr_quiet d.flip kf xa quiet
  have ky : sx_quiet Q k y := by
    have sm := lift k nk (fun t rt =>
      ⟨fun h => (kx t rt h).elim,fun h => (zero t h).elim⟩)
    exact fun t rt yt => zero t ((sm t rt).mp yt)
  have fb := rr_quiet d kf yb ky
  have eb := (cover b).resolve_left (fun ⟨t,ft,bt⟩ => fb t ft bt)
  apply (ir_aligned d xa yb).mpr
  rcases contact_reach sym loop run ea with z|⟨_,_,p,pa⟩
  · exact rw_align (.inr (fun ⟨t,at',_⟩ => z t at'))
  exact total_aligned_flip ((p.1.2.2 pa b).mp (total_aligned_flip eb))

#print axioms contact_reach
#print axioms contact_every
#print axioms contact_radial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
