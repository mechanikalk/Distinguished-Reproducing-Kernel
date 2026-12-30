import ParticleDiagonalTurn
import ParticleDiagonalRadius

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

/-- At the two squared radii one and two the same coefficient
    norms occur. Properness removes both higher orders in both
    readings, including on a ray where a component is blank. -/
theorem particle_diagonal_ray (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (diag : DiagonalPair Q e o F' G')
    (law : RayLaw Q e o F' x o b c d) (other : RayLaw Q e o G' x o B C D)
    (xx : ap_value Q e o x x n)
    (jb : JointNorm Q e o b B i) (jc : JointNorm Q e o c C j)
    (jd : JointNorm Q e o d D k) :
    SameRow Q c o ∧ SameRow Q C o ∧ SameRow Q d o ∧ SameRow Q D o := by
  have one : NormAt Q e o e e := ⟨e,am_star_one,am_one_left⟩
  have first := particle_diagonal_average w kc two three sf sg diag law other xx jb jc jd
    one (am_one_live w) am_one_left am_one_left am_one_left
  obtain ⟨s,sr⟩ := particle_diagonal_two w two
  have rr := an_sum_axis w am_unit am_unit two
  obtain ⟨u,rj,_⟩ := am_total w rr j
  obtain ⟨v,sq,_⟩ := am_total w rr r
  obtain ⟨z,vk,_⟩ := am_total w (am_closed w sq rr) k
  obtain ⟨h,iz,uh⟩ := particle_diagonal_average w kc two three sf sg diag law other xx jb jc jd
    sr (ri_two_live w two) rj sq vk
  obtain ⟨jo,ko⟩ := particle_diagonal_radius w two (particle_diagonal_pos w jc)
    (particle_diagonal_pos w jd) first ⟨u,z,h,v,rj,sq,vk,iz,uh⟩
  obtain ⟨co,Co⟩ := particle_diagonal_zero w jc jo
  exact ⟨co,Co,particle_diagonal_zero w jd ko⟩

#print axioms particle_diagonal_ray
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
