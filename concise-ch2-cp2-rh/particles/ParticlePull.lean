import ParticleRay

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P F G : X → X → Prop}
variable {K : X → X → X → Prop} {e o f s : X}

/-- Scalar displacement pulls a compact section back into the same span.
    The adjoint acts on the column label, so the construction also
    covers zero displacement and requires no inverse or choice of names. -/
theorem particle_pull (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (sec : SectionSpan Q e o (fun _ => True) K F) (rs : Aligned Q e s) :
    ∃ G, SectionSpan Q e o (fun _ => True) K G ∧
      ∀ x y z, am_mul Q e o s x y → (G x z ↔ F y z) := by
  have move : ∃ G, SectionSpan Q e o (fun _ => True) K G ∧ SectionMove (am_mul Q e o s) G F := by
    refine sec (fun H => ∃ G, SectionSpan Q e o (fun _ => True) K G ∧
      SectionMove (am_mul Q e o s) G H) ?_ ?_ ?_ ?_
    · intro t ok
      obtain ⟨_,rm,_,ms,_⟩ := am_star_total w rs
      obtain ⟨u,mt,_⟩ := am_total w rm t
      refine ⟨fun x z => True ∧ K x u z,fun _ col _ _ _ => col u ok,?_⟩
      intro x y sx z
      obtain ⟨a,xt,_⟩ := ap_total w x t
      obtain ⟨_,sa,_⟩ := am_total w rs a
      have xu := aq_second w xt ms mt sa
      have yt := ap_linear w xt sx sa
      constructor
      · rintro ⟨tx,hit⟩
        obtain ⟨j,p,shift⟩ := (kc x u z).mp hit
        exact ⟨tx,(kc y t z).mpr ⟨j,ap_compat w yt am_refl am_refl (ap_unique w xu p),shift⟩⟩
      rintro ⟨ty,hit⟩
      obtain ⟨j,p,shift⟩ := (kc y t z).mp hit
      exact ⟨ty,(kc x u z).mpr ⟨j,ap_compat w xu am_refl am_refl (ap_unique w yt p),shift⟩⟩
    · rintro a H ra ⟨G,g,m⟩
      exact ⟨SectionScale Q e o a G,fun _ col mul add eq =>
        mul a G ra (g _ col mul add eq),section_scale (R:=am_mul Q e o s) (F:=G) (G:=H) m⟩
    · rintro H J ⟨A,h,m⟩ ⟨C,j,n⟩
      exact ⟨SectionAdd Q A C,fun _ col mul add eq =>
        add A C (h _ col mul add eq) (j _ col mul add eq),
        section_add (R:=am_mul Q e o s) (F:=A) (G:=H) (H:=C) (J:=J) m n⟩
    rintro H J ⟨G,g,m⟩ same
    refine ⟨G,g,?_⟩
    intro x y sx z
    exact (m sx z).trans (same y z)
  obtain ⟨G,g,m⟩ := move
  exact ⟨G,g,fun _ _ z sx => m sx z⟩

#print axioms particle_pull
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
