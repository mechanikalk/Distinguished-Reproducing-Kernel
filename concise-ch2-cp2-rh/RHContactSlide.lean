import RHContactInverse
import RHContactCell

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


/-- Saturating the output under row equality recovers an onto slide.
    Its inverse is obtained by evaluating the other argument. -/
theorem contact_slide {W : X → X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (probe : ProbeSum Q W) (back : W e b o) :
    Slide Q f (fun x y => ∃ z, W e x z ∧ SameRow Q z y) := by
  obtain ⟨along,_,left,right⟩ := contact_inverse sym loop zero rot fe run cover turn probe back
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨u,h⟩ := probe.total e x
    exact ⟨u,u,h,am_refl⟩
  · intro x
    obtain ⟨u,xu⟩ := probe.total x b
    obtain ⟨v,uv⟩ := probe.total e u
    exact ⟨u,v,uv,am_rev (right _ _ _ xu uv)⟩
  · rintro k x y u v nk ⟨a,xa,au⟩ ⟨d,yd,dv⟩
    constructor
    · intro h t rt
      exact (au t).symm.trans ((probe.compatible nk (fun _ _ => Iff.rfl) h xa yd t rt).trans (dv t))
    intro h
    obtain ⟨i,ai⟩ := probe.total a b
    obtain ⟨j,dj⟩ := probe.total d b
    have ad : Same Q k a d := fun t rt => (au t).trans ((h t rt).trans (dv t).symm)
    have ij := probe.compatible nk ad (fun _ _ => Iff.rfl) ai dj
    exact fun t rt => (left _ _ _ xa ai t).trans ((ij t rt).trans (left _ _ _ yd dj t).symm)
  rintro x y ⟨z,xz,zy⟩ t ft
  exact (along _ _ xz t ft).trans (zy t)

/-- One evaluation at the self-contact suffices to remove the slide
    and its specified value from the input of the frame criterion. -/
theorem contact_solution (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (row : SameRow Q i e) (z : CalSecond (Contact.Agree Q) i e e c) :
    ∃ K L, rax_solution Q e K L := by
  obtain ⟨_,probe,b,back⟩ := contact_cell sym loop zero rot fe run cover row z
  have slide := contact_slide sym loop zero rot fe run cover turn probe back
  exact (repeat_support loop).mpr ⟨run,o,f,R,_,sym,zero,.inl loop,rot,fe,slide,
    ⟨e,(probe.zero zero e).2,am_refl⟩,cover,turn⟩

#print axioms contact_slide
#print axioms contact_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
