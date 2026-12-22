import ParticleExchangeReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K : X → X → X → Prop} {e o f i n p s : X}

/-- Two opposite members of a family separate the even and odd
    responses at their common square. The same two sections work
    for every tuple reported by the relation. -/
theorem particle_family_pair (w : rw_marked Q e o f M D₀ P)
    (R : X → X → X → X → X → Prop)
    (family : ∀ s, Aligned Q e s → ∃ F, SectionSpan Q e o (fun _ => True) K F ∧
      ∀ x a b c d, R x a b c d → ∃ z, F x z ∧ RayValue Q e o s a b c d z)
    (sp : IntrinsicSum Q s p o) (ns : ¬ SameRow Q s o) (ss : am_mul Q e o s s n) :
    ∃ G H, SectionSpan Q e o (fun _ => True) K G ∧ SectionSpan Q e o (fun _ => True) K H ∧
      ∀ x a b c d, R x a b c d →
        ∃ g h k l, G x g ∧ H x h ∧ am_mul Q e o n c k ∧ am_mul Q e o n d l ∧
          IntrinsicSum Q a k g ∧ IntrinsicSum Q b l h := by
  have rs := ad_axis w ss
  obtain ⟨U,left,atS⟩ := family s rs
  obtain ⟨V,right,atP⟩ := family p (az_diff_axis w rs (am_null w) sp)
  obtain ⟨G,H,gg,hh,split⟩ := particle_bisect w sp rs ns left right
  refine ⟨G,H,gg,hh,?_⟩
  intro x a b c d hit
  obtain ⟨y,uy,sy⟩ := atS x a b c d hit
  obtain ⟨z,vz,pz⟩ := atP x a b c d hit
  obtain ⟨k,l,g,h,_,_,nc,nd,ak,bl,sh,ph,gy,gz⟩ := particle_ray_factor w sp ss sy pz
  obtain ⟨gx,hx⟩ := split x g h _ _ y z uy vz sh ph gy gz
  exact ⟨g,h,k,l,gx,hx,nc,nd,ak,bl⟩

/-- If each scalar evaluation of a cubic family occurs in the
    section span, every coefficient is realized there as a section.
    Only the unit, a quarter turn and their opposites are needed. -/
theorem particle_family (w : rw_marked Q e o f M D₀ P) (hi : Turn Q e o i)
    (R : X → X → X → X → X → Prop)
    (family : ∀ s, Aligned Q e s → ∃ F, SectionSpan Q e o (fun _ => True) K F ∧
      ∀ x a b c d, R x a b c d → ∃ z, F x z ∧ RayValue Q e o s a b c d z) :
    ∃ A' B' C' D' : X → X → Prop,
      SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
      SectionSpan Q e o (fun _ => True) K C' ∧ SectionSpan Q e o (fun _ => True) K D' ∧
      ∀ x a b c d, R x a b c d → A' x a ∧ B' x b ∧ C' x c ∧ D' x d := by
  obtain ⟨n,en,ii⟩ := hi
  obtain ⟨p,ip,_⟩ := (an_group w).inverse i
  have ni : ¬ SameRow Q i o := fun io =>
    am_one_live w ((am_zero w (an_square_inverse w en ii ip)).mpr (.inl io))
  obtain ⟨G,H,gg,hh,plus⟩ := particle_family_pair w R family en (am_one_live w) am_one_left
  obtain ⟨U,V,uu,vv,minus⟩ := particle_family_pair w R family ip ni ii
  obtain ⟨A',C',aa,cc,even⟩ := particle_bisect w en am_unit (am_one_live w) gg uu
  obtain ⟨B',D',bb,dd,odd⟩ := particle_bisect w en am_unit (am_one_live w) hh vv
  refine ⟨A',B',C',D',aa,bb,cc,dd,?_⟩
  intro x a b c d hit
  obtain ⟨g,h,_,_,gx,hx,ec,ed,ac,bd⟩ := plus x a b c d hit
  obtain ⟨u,v,_,_,ux,vx,nc,nd,ac',bd'⟩ := minus x a b c d hit
  obtain ⟨ax,cx⟩ := even x a c _ _ g u gx ux ec nc ac ac'
  obtain ⟨bx,dx⟩ := odd x b d _ _ h v hx vx ed nd bd bd'
  exact ⟨ax,bx,cx,dx⟩

#print axioms particle_family_pair
#print axioms particle_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
