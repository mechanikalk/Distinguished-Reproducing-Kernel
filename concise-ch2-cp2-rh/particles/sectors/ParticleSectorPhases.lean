import ParticleSectorPair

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

/-- Two opposite members of a family separate the even and odd
    responses at their common square. The same two sections work
    for every tuple reported by the relation. -/
theorem particle_phase_pair (w : rw_marked Q e o f M D₀ P)
    (lin : LinearFamily Q e o 𝒮) (R : X → X → X → X → X → Prop)
    (family : ∀ s, NormAt Q e o s e → ∃ F, 𝒮 F ∧
      ∀ x a b c d, R x a b c d → ∃ z, F x z ∧ RayValue Q e o s a b c d z)
    (us : NormAt Q e o s e) (up : NormAt Q e o p e)
    (sp : IntrinsicSum Q s p o) (ns : ¬ SameRow Q s o) (ss : am_mul Q e o s s n) :
    ∃ G H, 𝒮 G ∧ 𝒮 H ∧
      ∀ x a b c d, R x a b c d →
        ∃ g h k l, G x g ∧ H x h ∧ am_mul Q e o n c k ∧ am_mul Q e o n d l ∧
          IntrinsicSum Q a k g ∧ IntrinsicSum Q b l h := by
  have rs := ad_axis w ss
  obtain ⟨U,left,atS⟩ := family s us
  obtain ⟨V,right,atP⟩ := family p up
  obtain ⟨G,H,gg,hh,split⟩ := particle_linear_pair w lin sp rs ns left right
  refine ⟨G,H,gg,hh,?_⟩
  intro x a b c d hit
  obtain ⟨y,uy,sy⟩ := atS x a b c d hit
  obtain ⟨z,vz,pz⟩ := atP x a b c d hit
  obtain ⟨k,l,g,h,_,_,nc,nd,ak,bl,sh,ph,gy,gz⟩ := particle_ray_factor w sp ss sy pz
  obtain ⟨gx,hx⟩ := split x g h _ _ y z uy vz sh ph gy gz
  exact ⟨g,h,k,l,gx,hx,nc,nd,ak,bl⟩

/-- If each unit phase evaluation of a cubic family occurs in the
    section span, every coefficient is realized there as a section.
    Only the unit, a quarter turn and their opposites are needed. -/
theorem particle_phase_family (w : rw_marked Q e o f M D₀ P) (hi : Turn Q e o i)
    (lin : LinearFamily Q e o 𝒮) (R : X → X → X → X → X → Prop)
    (family : ∀ s, NormAt Q e o s e → ∃ F, 𝒮 F ∧
      ∀ x a b c d, R x a b c d → ∃ z, F x z ∧ RayValue Q e o s a b c d z) :
    ∃ A' B' C' D' : X → X → Prop,
      𝒮 A' ∧ 𝒮 B' ∧
      𝒮 C' ∧ 𝒮 D' ∧
      ∀ x a b c d, R x a b c d → A' x a ∧ B' x b ∧ C' x c ∧ D' x d := by
  obtain ⟨p,_,star,_⟩ := am_star_total w (turn_axis w hi)
  obtain ⟨ip,unit⟩ := turn_star w hi star
  obtain ⟨n,en,ii⟩ := hi
  obtain ⟨z,nn,_⟩ := am_total w (am_star_axis w (an_self w en)) n
  have nz := ad_right w (an_group w) en am_one_left nn am_zero_left
  have un : NormAt Q e o n e := ⟨n,an_self w en,am_move w nn am_refl am_refl (an_unique w nz (an_swap w en))⟩
  have ni : ¬ SameRow Q i o := fun io =>
    am_one_live w ((am_zero w (an_square_inverse w en ii ip)).mpr (.inl io))
  obtain ⟨G,H,gg,hh,plus⟩ := particle_phase_pair w lin R family ⟨e,am_star_one,am_one_left⟩ un en (am_one_live w) am_one_left
  obtain ⟨U,V,uu,vv,minus⟩ := particle_phase_pair w lin R family
    ⟨p,star,unit⟩ ⟨i,am_star_rev w star,am_reverse w unit⟩ ip ni ii
  obtain ⟨A',C',aa,cc,even⟩ := particle_linear_pair w lin en am_unit (am_one_live w) gg uu
  obtain ⟨B',D',bb,dd,odd⟩ := particle_linear_pair w lin en am_unit (am_one_live w) hh vv
  refine ⟨A',B',C',D',aa,bb,cc,dd,?_⟩
  intro x a b c d hit
  obtain ⟨g,h,_,_,gx,hx,ec,ed,ac,bd⟩ := plus x a b c d hit
  obtain ⟨u,v,_,_,ux,vx,nc,nd,ac',bd'⟩ := minus x a b c d hit
  obtain ⟨ax,cx⟩ := even x a c _ _ g u gx ux ec nc ac ac'
  obtain ⟨bx,dx⟩ := odd x b d _ _ h v hx vx ed nd bd bd'
  exact ⟨ax,bx,cx,dx⟩

#print axioms particle_phase_pair
#print axioms particle_phase_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
