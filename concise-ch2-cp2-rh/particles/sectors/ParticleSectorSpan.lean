import ParticleSectorColumns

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

/-- Extend a selected coordinate from the actual columns to
    every linear combination of them. The four coordinate maps
    preserve each of the pointwise product and sum relations. -/
theorem particle_space_span (w : rw_marked Q e o f M D₀ P) (π : X → X → X → X → X)
    (proj : ∀ (T : X → X → X → Prop) a b c d A B C D i l m n,
      T a A i → T b B l → T c C m → T d D n → T (π a b c d) (π A B C D) (π i l m n))
    (lin : LinearFamily Q e o 𝒮)
    (columns : ∀ y, ∃ G', 𝒮 G' ∧ ∀ x, ∃ a b c d, RayLaw Q e o (fun u z => K u y z) x a b c d ∧ G' x (π a b c d))
    (sec : SectionSpan Q e o (fun _ => True) K F') :
    ∃ G', 𝒮 G' ∧ ∀ x, ∃ a b c d, RayLaw Q e o F' x a b c d ∧ G' x (π a b c d) := by
  have add := (an_group w).reversible.toProbeSum.total
  refine sec (fun H' => ∃ G', 𝒮 G' ∧ ∀ x, ∃ a b c d,
    RayLaw Q e o H' x a b c d ∧ G' x (π a b c d)) ?_ ?_ ?_ ?_
  · intro y _
    obtain ⟨G',gg,read⟩ := columns y
    refine ⟨G',gg,?_⟩
    intro x
    obtain ⟨a,b,c,d,law,hit⟩ := read x
    exact ⟨a,b,c,d,fun s v z sx vz => law s v z sx vz.2,hit⟩
  · rintro p H' rp ⟨G',gg,read⟩
    refine ⟨_,lin.1 p _ rp gg,?_⟩
    intro x
    obtain ⟨a,b,c,d,law,hit⟩ := read x
    obtain ⟨A,pa,_⟩ := am_total w rp a
    obtain ⟨B,pb,_⟩ := am_total w rp b
    obtain ⟨C,pc,_⟩ := am_total w rp c
    obtain ⟨D,pd,_⟩ := am_total w rp d
    refine ⟨A,B,C,D,?_,_,hit,proj (fun a _ i => am_mul Q e o p a i)
      a b c d a b c d A B C D pa pb pc pd⟩
    rintro s y _ sx ⟨v,hv,pv⟩
    exact particle_ray_scale w (law s y v sx hv) pa pb pc pd pv
  · rintro H' J' ⟨G',gg,read⟩ ⟨I',ii,read'⟩
    refine ⟨_,lin.2 _ _ gg ii,?_⟩
    intro x
    obtain ⟨a,b,c,d,law,hit⟩ := read x
    obtain ⟨A,B,C,D,law',hit'⟩ := read' x
    obtain ⟨i,aa⟩ := add a A
    obtain ⟨l,bb⟩ := add b B
    obtain ⟨m,cc⟩ := add c C
    obtain ⟨n,dd⟩ := add d D
    refine ⟨i,l,m,n,?_,_,_,hit,hit',proj (IntrinsicSum Q) a b c d A B C D i l m n aa bb cc dd⟩
    rintro s y _ sx ⟨u,v,hu,jv,uv⟩
    exact particle_ray_add w (law _ _ _ sx hu) (law' _ _ _ sx jv) aa bb cc dd uv
  rintro H' J' ⟨G',gg,read⟩ eq
  refine ⟨G',gg,?_⟩
  intro x
  obtain ⟨a,b,c,d,law,hit⟩ := read x
  exact ⟨a,b,c,d,fun s y v sx jv => law s y v sx ((eq y v).mpr jv),hit⟩

/-- For a homogeneous target the selected coordinate recovers
    the target itself, up to agreement of the full graphs. -/
theorem particle_space_recover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (π : X → X → X → X → X)
    (proj : ∀ (T : X → X → X → Prop) a b c d A B C D i l m n,
      T a A i → T b B l → T c C m → T d D n → T (π a b c d) (π A B C D) (π i l m n))
    (space : SharedSpace Q e o K L 𝒮) (mem : 𝒮 H') (power : SectionPower Q e o H' j)
    (cj : rc_count Q e o j)
    (take : ∀ x a b c d, RayLaw Q e o (fun u z => K u e z) x a b c d → H' x (π a b c d))
    (sec : SectionSpan Q e o (fun _ => True) K F')
    (matchValue : ∀ x z a b c d, F' x z → RayLaw Q e o F' x a b c d → SameRow Q (π a b c d) z) : 𝒮 F' := by
  have columns := particle_space_columns w kc lp two three π space mem power cj take
  obtain ⟨G',gg,read⟩ := particle_space_span w π proj space.2.1 columns sec
  have sec' := space.1 _ gg
  refine space.2.2.1 _ _ gg ?_
  intro x z
  obtain ⟨a,b,c,d,law,hit⟩ := read x
  constructor
  · intro gz
    obtain ⟨y,fy⟩ := (particle_span w kc two three sec x).1
    exact particle_section_rows w kc sec fy (am_trans (am_rev (matchValue _ _ _ _ _ _ fy law))
      (particle_section_single w kc two three sec' hit gz))
  exact fun fz => particle_section_rows w kc sec' hit (matchValue _ _ _ _ _ _ fz law)

#print axioms particle_space_span
#print axioms particle_space_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
