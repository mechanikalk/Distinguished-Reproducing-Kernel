import ParticleFitSame
import ParticlePure

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}

/-- Test that the proposed four sections give the direct
    coefficients of the original section on every scalar ray.
    The test itself does not impose a transformation law. -/
def RayParts (Q : X → X → Prop) (e o : X) (F' A' B' C' D' : X → X → Prop) : Prop :=
  ∀ x a b c d, RayLaw Q e o F' x a b c d → A' x a ∧ B' x b ∧ C' x c ∧ D' x d

/-- Evaluate all four components at a single point. The components
    recover the original section, including every representative. -/
theorem particle_parts_sum (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sec : SectionSpan Q e o (fun _ => True) K F')
    (aa : SectionSpan Q e o (fun _ => True) K A') (bb : SectionSpan Q e o (fun _ => True) K B')
    (cc : SectionSpan Q e o (fun _ => True) K C') (dd : SectionSpan Q e o (fun _ => True) K D')
    (parts : RayParts Q e o F' A' B' C' D') :
    Equivalent F' (SectionAdd Q (SectionAdd Q A' C') (SectionAdd Q B' D')) := by
  have combined : SectionSpan Q e o (fun _ => True) K (SectionAdd Q (SectionAdd Q A' C') (SectionAdd Q B' D')) :=
    fun _ col mul add eq =>
      add _ _ (add _ _ (aa _ col mul add eq) (cc _ col mul add eq))
        (add _ _ (bb _ col mul add eq) (dd _ col mul add eq))
  intro x z
  obtain ⟨⟨v,fv⟩,a,b,c,d,ray⟩ := particle_span w kc two three sec x
  obtain ⟨ax,bx,cx,dx⟩ := parts x a b c d ray
  obtain ⟨_,_,_,_,g,h,ea,eb,ec,ed,ac,bd,gh⟩ :=
    (particle_blend_ray w am_one_left am_one_left).mpr (ray e x v am_one_left fv)
  have move : ∀ {u y}, am_mul Q e o e u y → SameRow Q y u :=
    fun mul => am_congr w mul am_one_left am_refl am_refl
  have hit : SectionAdd Q (SectionAdd Q A' C') (SectionAdd Q B' D') x v :=
    ⟨g,h,⟨a,c,ax,cx,(ag_rows w (move ea) (move ec) am_refl).mp ac⟩,
      ⟨b,d,bx,dx,(ag_rows w (move eb) (move ed) am_refl).mp bd⟩,gh⟩
  exact ⟨fun fz => particle_section_rows w kc combined hit (particle_section_single w kc two three sec fv fz),
    fun out => particle_section_rows w kc sec fv (particle_section_single w kc two three combined hit out)⟩

/-- The coefficient graphs are unique among sections. -/
theorem particle_parts_unique (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sec : SectionSpan Q e o (fun _ => True) K F')
    (aa : SectionSpan Q e o (fun _ => True) K A') (bb : SectionSpan Q e o (fun _ => True) K B')
    (cc : SectionSpan Q e o (fun _ => True) K C') (dd : SectionSpan Q e o (fun _ => True) K D')
    (gg : SectionSpan Q e o (fun _ => True) K G') (hh : SectionSpan Q e o (fun _ => True) K H')
    (ii : SectionSpan Q e o (fun _ => True) K I') (jj : SectionSpan Q e o (fun _ => True) K J')
    (first : RayParts Q e o F' A' B' C' D') (other : RayParts Q e o F' G' H' I' J') :
    Equivalent A' G' ∧ Equivalent B' H' ∧ Equivalent C' I' ∧ Equivalent D' J' := by
  have agree : ∀ {U V : X → X → Prop} {x y z}, SectionSpan Q e o (fun _ => True) K U →
      SectionSpan Q e o (fun _ => True) K V → U x y → V x y → (U x z ↔ V x z) :=
    fun u v uy vy =>
      ⟨fun uz => particle_section_rows w kc v vy (particle_section_single w kc two three u uy uz),
        fun vz => particle_section_rows w kc u uy (particle_section_single w kc two three v vy vz)⟩
  have atX : ∀ x z, (A' x z ↔ G' x z) ∧ (B' x z ↔ H' x z) ∧
      (C' x z ↔ I' x z) ∧ (D' x z ↔ J' x z) := by
    intro x z
    obtain ⟨_,_,_,_,ray⟩ := (particle_span w kc two three sec x).2
    obtain ⟨a,b,c,d⟩ := first _ _ _ _ _ ray
    obtain ⟨g,h,i,j⟩ := other _ _ _ _ _ ray
    exact ⟨agree aa gg a g,agree bb hh b h,agree cc ii c i,agree dd jj d j⟩
  exact ⟨fun x z => (atX x z).1,fun x z => (atX x z).2.1,
    fun x z => (atX x z).2.2.1,fun x z => (atX x z).2.2.2⟩

#print axioms RayParts
#print axioms particle_parts_sum
#print axioms particle_parts_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
