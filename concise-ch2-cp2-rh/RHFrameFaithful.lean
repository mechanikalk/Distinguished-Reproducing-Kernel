import RHFrameHistoryLink
import RHFrameUnit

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

/-- Subtract the image of the origin. The remaining map is scalar
    multiplication. Surjectivity makes its scalar nonzero. -/
theorem frame_shift_scalar (w : rw_marked Q e o f M D P) :
    ∃ a, ¬ SameRow Q a o ∧ ∀ x u z, M x u → IntrinsicSum Q e z u → am_mul Q e o a x z := by
  have g := an_group w
  have m := w.2.1
  let N := fun x z => ∃ u, M x u ∧ IntrinsicSum Q e z u
  have total (x : X) : ∃ z, N x z := by
    obtain ⟨u,xu⟩ := m.1 x
    obtain ⟨z,ez⟩ := g.reversible.onto e u
    exact ⟨z,u,xu,ez⟩
  have pass : ∀ {k x y u v}, ¬ Origin Q k → N x u → N y v → Same Q k x y → Same Q k u v := by
    rintro k x y u v nk ⟨s,xs,eu⟩ ⟨t,yt,ev⟩ xy
    exact g.reversible.back nk eu ev (m.2.2 nk xs yt xy)
  have oo : N o o := ⟨e,w.2.2.1,(g.reversible.toProbeSum.zero g.origin e).2⟩
  obtain ⟨a,ea⟩ := total e
  have mul {x z : X} (h : N x z) : am_mul Q e o a x z :=
    (ad_iff w g).mpr ⟨N,total,pass,oo,ea,h⟩
  refine ⟨a,?_,fun _ u _ xu ez => mul ⟨u,xu,ez⟩⟩
  obtain ⟨t,ee⟩ := g.reversible.toProbeSum.total e e
  obtain ⟨x,xt⟩ := m.2.1 t
  have xe : N x e := ⟨t,xt,ee⟩
  exact fun zero => am_one_live w ((am_zero w (mul xe)).mpr (.inl zero))

/-- Two simultaneous axial readings of the output recover exactly
    the original row, even when several points name that row. -/
theorem frame_faithful (w : rw_marked Q e o f M D P) :
    ∀ x y u v, M x u → M y v → (SameRow Q x y ↔ Same Q e u v ∧ Same Q f u v) := by
  intro x y u v xu yv
  constructor
  · intro xy
    have uv := pmx_row w.1 w.2.1 xu yv xy
    exact ⟨fun t _ => uv t,fun t _ => uv t⟩
  rintro ⟨eu,fu⟩
  obtain ⟨a,live,mul⟩ := frame_shift_scalar w
  have g := an_group w
  obtain ⟨s,es⟩ := g.reversible.onto e u
  obtain ⟨t,et⟩ := g.reversible.onto e v
  exact (am_cancel w live (mul _ _ _ xu es) (mul _ _ _ yv et)).mpr
    (g.cancel es et (av_separate w eu fu))

#print axioms frame_shift_scalar
#print axioms frame_faithful
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
