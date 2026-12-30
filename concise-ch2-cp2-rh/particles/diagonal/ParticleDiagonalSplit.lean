import ParticleDiagonalScale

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

theorem particle_diagonal_axes (w : rw_marked Q e o f M D₀ P)
    (ab : JointNorm Q e o a b n) : Aligned Q e a ∧ Aligned Q e b := by
  obtain ⟨_,_,⟨_,ac,_⟩,⟨_,bd,_⟩,_⟩ := ab
  exact ⟨am_star_axis w ac,am_star_axis w bd⟩

/-- On opposite inputs a centered cubic gives the same quadratic
    term and opposite copies of the combined odd term. -/
theorem particle_diagonal_split (w : rw_marked Q e o f M D₀ P)
    (sp : IntrinsicSum Q s p o) (ss : am_mul Q e o s s t)
    (left : RayValue Q e o s o b c d y) (right : RayValue Q e o p o b c d z) :
    ∃ g v h k l, am_mul Q e o t c g ∧ am_mul Q e o t d v ∧
      IntrinsicSum Q b v h ∧ am_mul Q e o s h k ∧
      IntrinsicSum Q k l o ∧ IntrinsicSum Q g k y ∧ IntrinsicSum Q g l z := by
  obtain ⟨a,v,g,h,k,l,ta,tv,oa,bv,sk,pl,gk,gl⟩ := particle_ray_factor w sp ss left right
  have ag := (rc_add_zero w am_refl).mp (an_swap w oa)
  exact ⟨g,v,h,k,l,am_move w ta am_refl am_refl ag,tv,bv,sk,
    ad_right w (an_group w) sp sk pl am_zero_left,gk,gl⟩

/-- The two measurements have a common joint norm. We retain
    the opposite readings themselves for comparing the odd terms. -/
theorem particle_diagonal_opposite (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (diag : DiagonalPair Q e o F' G')
    (law : RayLaw Q e o F' x o b c d) (other : RayLaw Q e o G' x o B C D)
    (xx : ap_value Q e o x x n)
    (su : NormAt Q e o s u) (ss : am_mul Q e o s s p) (un : am_mul Q e o u n m) :
    ∃ a A v V h H l L₁ y Y z Z k K₁,
      am_mul Q e o p c a ∧ am_mul Q e o p C A ∧
      am_mul Q e o p d v ∧ am_mul Q e o p D V ∧
      IntrinsicSum Q b v h ∧ IntrinsicSum Q B V H ∧
      am_mul Q e o s h k ∧ am_mul Q e o s H K₁ ∧
      IntrinsicSum Q k l o ∧ IntrinsicSum Q K₁ L₁ o ∧
      IntrinsicSum Q a k y ∧ IntrinsicSum Q a l z ∧
      IntrinsicSum Q A K₁ Y ∧ IntrinsicSum Q A L₁ Z ∧
      JointNorm Q e o y Y m ∧ JointNorm Q e o z Z m := by
  obtain ⟨g,eg,ge⟩ := (an_group w).inverse e
  obtain ⟨l,sl,_⟩ := (an_group w).inverse s
  have unit : NormAt Q e o g e := ⟨g,an_self w eg,(an_left w eg).mpr ge⟩
  have lu := particle_diagonal_phase w unit su ((an_left w eg).mpr sl)
  obtain ⟨y,Y,fy,gy,plus⟩ := particle_diagonal_sample w kc two three sf sg diag law other xx su un
  obtain ⟨z,Z,fz,gz,minus⟩ := particle_diagonal_sample w kc two three sf sg diag law other xx lu un
  obtain ⟨a,v,h,k,f₁,ca,dv,bh,sh,kf,ak,af⟩ := particle_diagonal_split w sl ss fy fz
  obtain ⟨A,V,H,Q₁,g₁,CA,DV,BH,sH,kg,AK,Ag⟩ := particle_diagonal_split w sl ss gy gz
  exact ⟨a,A,v,V,h,H,f₁,g₁,y,Y,z,Z,k,Q₁,ca,CA,dv,DV,bh,BH,sh,sH,
    kf,kg,ak,af,AK,Ag,plus,minus⟩

#print axioms particle_diagonal_axes
#print axioms particle_diagonal_split
#print axioms particle_diagonal_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
