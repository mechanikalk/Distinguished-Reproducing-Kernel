import RHEarlyCorner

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


/-- The diagonal test needed for separation concerns just one
    point x. It is obtained by applying the root to f and then
    taking the slide. The point necessarily contacts e. -/
theorem early_phase_local (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) :
    ∃ d a H G i j b x, R e d ∧ R d a ∧ sc_pair Q H G ∧
      H e i ∧ H i a ∧ G j e ∧ H f b ∧ N b x ∧ Q x e ∧
      (SameRow Q i j → RawRead Q e x x o) := by
  have ne : ¬ Origin Q e := fun z => z e loop
  obtain ⟨d,ed⟩ := rot.1.left e
  obtain ⟨a,da⟩ := rot.1.left d
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  obtain ⟨z,zf⟩ := rot.1.right f
  have zn := hs_slide_preimage sym rot fe zero slide oe no zf
  have ez := (cover z).resolve_left (fun ⟨t,ft,zt⟩ =>
    zero t ((slide.along no t ft).mp ((zn t).mp zt)))
  have nz : ¬ Origin Q z := fun q => ne ((rot.1.origin fe).mp ((rot.1.origin zf).mp q))
  obtain ⟨U,V,g,ez'⟩ := (contact_reach sym loop run ez).resolve_left nz
  have m := ir_pair rot.1 g
  have df : ir_push R U d f := ⟨e,z,ed,zf,ez'⟩
  have fd := (m.1.2.2 df f).mpr am_unit
  have ea := (ir_aligned rot.1 fe da).mp fd
  have na : ¬ Origin Q a := fun q => ne ((rot.1.origin ed).mpr ((rot.1.origin da).mpr q))
  obtain ⟨H,G,i,p,ei,ia⟩ := (repeat_roots sym loop run a ea).resolve_left na
  obtain ⟨j,je⟩ := p.2.1.2.1 e
  obtain ⟨b,fb⟩ := p.1.1 f
  obtain ⟨x,bx⟩ := slide.toParallel.total b
  exact ⟨d,a,H,G,i,j,b,x,ed,da,p,ei,ia,je,fb,bx,
    early_root_corner sym loop zero rot fe slide oe run cover ed da m df p ei ia je fb bx⟩

/-- Anisotropy only at contacts of the unit suffices for the
    separating pair. Placement of these contacts is unnecessary. -/
theorem early_phase (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (diag : ∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) :
    ∃ P T i j, sc_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j := by
  obtain ⟨_,_,P,T,i,j,_,x,_,_,p,ei,_,je,_,_,xe,silent⟩ :=
    early_phase_local sym loop zero rot fe slide oe ((raw_whole sym loop).mp whole).1 cover
  exact ⟨P,T,i,j,p,ei,je,fun ij => diag x o xe (silent ij) zero⟩

#print axioms early_phase_local
#print axioms early_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
