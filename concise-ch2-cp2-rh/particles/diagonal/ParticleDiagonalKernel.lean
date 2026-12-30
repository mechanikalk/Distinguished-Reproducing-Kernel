import ParticleDiagonalCube
import ParticleDiagonalExact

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


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Matching one compact diagonal entry per input already makes
    the two readings recover the entire pairing. The witnesses y
    need not be chosen as a function of x. -/
theorem particle_diagonal_kernel (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (basis : PlaneFrame Q e o e i j) :
    (∀ x, ∃ y z, JointReading Q e o i j F' G' x y ∧ K x x z ∧ K y y z) ↔ PairResolution Q e o F' G' := by
  constructor
  · intro cells
    refine (particle_diagonal_exact w kc lp two three).mpr ⟨sf,sg,?_⟩
    intro x a b fa gb
    obtain ⟨y,z,read,kx,ky⟩ := cells x
    have frame := particle_frame_restore w basis ((read.1 a).mp fa) ((read.2 b).mp gb)
    obtain ⟨n,p,q,⟨l,al,ap⟩,⟨m,bm,bq⟩,pq⟩ := particle_diagonal_total w
      (particle_section_aligned w kc sf fa) (particle_section_aligned w kc sg gb)
    have yy := particle_frame_comparison w basis frame frame al bm ap bq pq
    exact ⟨n,⟨p,q,⟨l,al,ap⟩,⟨m,bm,bq⟩,pq⟩,particle_diagonal_unwrap w kc kx ky yy⟩
  intro pair x
  have action := (particle_read_action w kc lp).mp
    (((particle_resolution_columns w kc lp basis).1 F' G').mp pair)
  obtain ⟨y,xy⟩ := action.total x
  obtain ⟨z,hit,_⟩ := (compact_entries w kc).2.2 x
  obtain ⟨p,xx,shift⟩ := (kc x x z).mp hit
  have yy := (hs_action_linear w kc lp action).1 xy xy xx
  exact ⟨y,z,xy,hit,(kc y y z).mpr ⟨p,yy,shift⟩⟩

/-- The other face and every other frame give simultaneous tests of
    exactly the same pair. -/
theorem particle_diagonal_actions (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (basis : PlaneFrame Q e o e i j) :
    (PairResolution Q e o F' G' ↔ TableAction K (JointReading Q e o i j F' G')) ∧
    (PairResolution Q e o F' G' ↔ TableAction L (JointReading Q e o i j F' G')) := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have left := ((particle_resolution_columns w kc lp basis).1 F' G').trans
    (particle_read_action w kc lp)
  exact ⟨left,left.trans (hs_same_group sol _).2⟩

#print axioms particle_diagonal_kernel
#print axioms particle_diagonal_actions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
