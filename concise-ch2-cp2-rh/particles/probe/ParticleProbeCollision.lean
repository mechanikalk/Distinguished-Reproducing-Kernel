import ParticleCovarianceReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K : X → X → X → Prop}
variable {e o f x r t : X}
variable {F' G' A' B' : X → X → Prop}

/-- The mixed cubic has two factorizations with the same live
    diagonal. Testing the first input at the two frame points
    distinguishes the tables in both directions. -/
theorem particle_probe_collision (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (fx : F' x e) (gx : G' x e) :
    let U := OuterReading Q e o F' B'
    let V := OuterReading Q e o G' A'
    (∀ y z, U y y z ↔ V y y z) ∧ U x x e ∧ V x x e ∧
      U e x e ∧ ¬ V e x e ∧ V f x e ∧ ¬ U f x e := by
  intro U V
  obtain ⟨a,xa⟩ := (particle_span w kc two three pa.1 x).1
  obtain ⟨b,xb⟩ := (particle_span w kc two three pb.1 x).1
  have ax := particle_section_rows w kc pa.1 xa
    (am_congr w (ff x e e a fx fx xa) am_one_left am_refl am_refl)
  have bx := particle_section_rows w kc pb.1 xb
    (am_congr w (fg x e e b fx gx xb) am_one_left am_refl am_refl)
  obtain ⟨ue,_,ve⟩ := particle_coupling_distinct w kc two three first second bx ax
  have frame := particle_primitive_basis w
  have gf := (second f e).mpr frame.2.2.1
  have fo := (first f o).mpr (ap_swap w frame.2.2.2 am_star_zero)
  refine ⟨?_,⟨e,e,fx,bx,am_one_left⟩,⟨e,e,gx,ax,am_one_left⟩,
    ue,ve,⟨e,e,gf,ax,am_one_left⟩,?_⟩
  · intro y z
    constructor
    · rintro ⟨i,j,yi,yj,ij⟩
      obtain ⟨k,yk⟩ := (particle_span w kc two three pg.1 y).1
      obtain ⟨l,yl⟩ := (particle_span w kc two three pa.1 y).1
      have lk := am_compose w (ff y i i l yi yi yl) (fg y i k j yi yk yj) ij
      exact ⟨k,l,yk,yl,aq_comm w lk (particle_section_aligned w kc pg.1 yk)⟩
    rintro ⟨k,l,yk,yl,kl⟩
    obtain ⟨i,yi⟩ := (particle_span w kc two three pf.1 y).1
    obtain ⟨j,yj⟩ := (particle_span w kc two three pb.1 y).1
    have lk := aq_comm w kl (particle_section_aligned w kc pa.1 yl)
    exact ⟨i,j,yi,yj,particle_reassociate w (ff y i i l yi yi yl) (fg y i k j yi yk yj) lk⟩
  rintro ⟨i,j,fi,_,ij⟩
  exact am_one_live w ((am_zero w ij).mpr (.inl (particle_section_single w kc two three pf.1 fi fo)))

#print axioms particle_probe_collision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
