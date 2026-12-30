import ParticleSectorPhases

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

/-- Whole-point unit phases already suffice to split every member.
    The four projected graphs are members of the original family. -/
theorem particle_space_split (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (space : SharedSpace Q e o K L 𝒮) (mem : 𝒮 F')
    (aa : SectionSpan Q e o (fun _ => True) K A') (bb : SectionSpan Q e o (fun _ => True) K B')
    (cc : SectionSpan Q e o (fun _ => True) K C') (dd : SectionSpan Q e o (fun _ => True) K D')
    (parts : RayParts Q e o F' A' B' C' D') :
    𝒮 A' ∧ 𝒮 B' ∧ 𝒮 C' ∧ 𝒮 D' := by
  obtain ⟨i,hi⟩ := turn_exists w
  have sec := space.1 F' mem
  have all : ∀ s, NormAt Q e o s e → ∃ G', 𝒮 G' ∧
      ∀ x a b c d, RayLaw Q e o F' x a b c d → ∃ z, G' x z ∧ RayValue Q e o s a b c d z := by
    rintro s ⟨t',star,prod⟩
    have kr : TableAction K (am_mul Q e o s) :=
      (hs_phase_central w kc lp star prod (R:=am_mul Q e o s) (fun _ _ => Iff.rfl)).1
    have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
    obtain ⟨G',gg,move⟩ := particle_space_pull space kr ((hs_same_group sol _).2.mp kr) mem
    refine ⟨G',gg,?_⟩
    intro x a b c d ray
    obtain ⟨y,sx,_⟩ := am_total w (ad_axis w prod) x
    obtain ⟨z,fz⟩ := (particle_span w kc two three sec y).1
    exact ⟨z,(move x y z sx).mpr fz,ray s y z sx fz⟩
  obtain ⟨_,_,_,_,gg,hh,ii,jj,take⟩ :=
    particle_phase_family w hi space.2.1 (RayLaw Q e o F') all
  obtain ⟨ga,hb,ic,jd⟩ := particle_parts_unique w kc two three sec (space.1 _ gg)
    (space.1 _ hh) (space.1 _ ii) (space.1 _ jj) aa bb cc dd take parts
  exact ⟨space.2.2.1 _ _ gg ga,space.2.2.1 _ _ hh hb,
    space.2.2.1 _ _ ii ic,space.2.2.1 _ _ jj jd⟩

/-- A live family contains a live homogeneous section. Only four
    actual values need to be checked for blankness. -/
theorem particle_space_live (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (space : SharedSpace Q e o K L 𝒮) (live : LiveFamily Q o 𝒮) :
    ∃ j F' x z, 𝒮 F' ∧ SectionPower Q e o F' j ∧ F' x z ∧ ¬ SameRow Q z o := by
  obtain ⟨F',x,z,mem,hit,nz⟩ := live
  obtain ⟨_,turn⟩ := turn_exists w
  obtain ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,take,_⟩ :=
    particle_components w kc two three (space.1 F' mem) turn
  obtain ⟨sa,sb,sc,sd⟩ := particle_space_split w kc lp two three space mem aa bb cc dd take
  obtain ⟨a,b,c,d,law⟩ := (particle_span w kc two three (space.1 _ mem) x).2
  obtain ⟨ax,bx,cx,dx⟩ := take _ _ _ _ _ law
  rcases particle_ray_live w nz (law e x z am_one_left hit) with na|nb|nc|nd
  · exact ⟨o,A',x,a,sa,pa,ax,na⟩
  · exact ⟨e,B',x,b,sb,pb,bx,nb⟩
  · exact ⟨r,C',x,c,sc,pc,cx,nc⟩
  exact ⟨t,D',x,d,sd,pd,dx,nd⟩

#print axioms particle_space_split
#print axioms particle_space_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
