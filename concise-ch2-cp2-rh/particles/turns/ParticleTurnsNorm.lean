import ParticleClosureReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The squared norm of the unique normalization is the same
    third already recovered from the centered weights. -/
theorem particle_turns_norm (w : rw_marked Q e o f M D₀ P)
    (norm : NormAt Q e o h t) (sh : am_mul Q e o s h e)
    (td : am_mul Q e o t d e) : NormAt Q e o s d := by
  obtain ⟨n,sn⟩ := scalar_norm w (ad_axis w sh)
  have tn := norm_mul w norm sn (am_reverse w sh) ⟨e,am_star_one,am_one_left⟩
  have nt : ¬ SameRow Q t o := fun z => am_one_live w ((am_zero w td).mpr (.inl z))
  have nd := (am_cancel w nt tn td).mpr am_refl
  obtain ⟨u,su,prod⟩ := sn
  exact ⟨u,su,am_move w prod am_refl am_refl nd⟩

/-- Once one coordinate norm of a unit point is fixed the other
    is determined, in either order of the frame. -/
theorem particle_turns_complement (w : rw_marked Q e o f M D₀ P)
    (frame : PlaneFrame Q e o e u v)
    (dp : IntrinsicSum Q d p e) (xx : ap_value Q e o x x e)
    (xa : ap_value Q e o x u a) (xb : ap_value Q e o x v b)
    (ad : NormAt Q e o a d) : NormAt Q e o b p := by
  obtain ⟨i,ai,da⟩ := ad
  obtain ⟨q,j,bj,qb⟩ := scalar_norm w xb.1
  obtain ⟨z,dq⟩ := (an_group w).reversible.toProbeSum.total d q
  have atX := particle_frame_restore w frame xa xb
  have xe := ap_unique w (particle_frame_comparison w frame atX atX ai bj da qb dq) xx
  have qp := (an_group w).cancel dq dp xe
  exact ⟨j,bj,am_move w qb am_refl am_refl qp⟩

#print axioms particle_turns_norm
#print axioms particle_turns_complement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
