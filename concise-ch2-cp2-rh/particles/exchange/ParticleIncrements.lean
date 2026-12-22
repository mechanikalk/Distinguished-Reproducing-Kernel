import ParticleResponseReturn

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

/-- Read the same three summands from the opposite end. -/
theorem particle_regroup (w : rw_marked Q e o f M D₀ P) (ab : IntrinsicSum Q a b c)
    (bd : IntrinsicSum Q b d l) (af : IntrinsicSum Q a l g) :
    IntrinsicSum Q c d g :=
  an_swap w (az_rotate w (an_swap w bd) (an_swap w ab) (an_swap w af))

theorem particle_merge (w : rw_marked Q e o f M D₀ P) (ab : IntrinsicSum Q a b c)
    (ka : am_mul Q e o k a x) (kb : am_mul Q e o k b y) (xy : IntrinsicSum Q x y z) :
    am_mul Q e o k c z := by
  obtain ⟨_,kc,_⟩ := am_total w (ad_axis w ka) c
  exact am_move w kc am_refl am_refl ((an_group w).single (ag_distrib w ab ka kb kc) xy)

/-- In the measured basis the three successive increments are
    x, x+y and x+2y+d, where the third count sends x to b and y to c. -/
theorem particle_increments (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p)
    (input : DegreeCoordinates Q e o h p a b c d I J N W) :
    ∃ x y u v j, IntrinsicSum Q I x J ∧ IntrinsicSum Q J u N ∧ IntrinsicSum Q N v W ∧
      IntrinsicSum Q x y u ∧ IntrinsicSum Q y d j ∧ IntrinsicSum Q u j v ∧
      am_mul Q e o t x b ∧ am_mul Q e o t y c := by
  obtain ⟨ai,x,X₂,y,g,l,hb,pb,hc,ax,ag,gy,ab,_,lc,ld⟩ := input
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  have xx := ad_right w group twice hb hb pb
  have tx := particle_reassociate w third hb am_one_left
  have ty := particle_reassociate w third hc am_one_left
  obtain ⟨ry,ry',_⟩ := am_total w (am_star_axis w (rc_self w (rc_succ (count_one w) two))) y
  have yy := ad_right w group two am_one_left am_one_left ry'
  have yy' := ad_right w group three ry' am_one_left ty
  obtain ⟨R,rx',_⟩ := am_total w (ad_axis w ry') x
  have xx' := ad_right w group two am_one_left am_one_left rx'
  have rx₂ := am_move w rx' am_refl am_refl (group.single xx' xx)
  have gx := particle_regroup w ag (ad_right w group three rx₂ am_one_left tx) ab
  obtain ⟨u,xy⟩ := add x y
  obtain ⟨j,yd⟩ := add y d
  obtain ⟨v,uj⟩ := add u j
  have ju := az_rotate w (particle_regroup w ax xx ag) xy gy
  obtain ⟨s,ls⟩ := add l ry
  have nu := raq_medial w gx yy gy xy ls
  have sy := particle_regroup w ls yy' lc
  exact ⟨x,y,u,v,j,(ag_rows w ai am_refl am_refl).mp ax,ju,
    az_rotate w nu uj (az_rotate w sy yd ld),xy,yd,uj,tx,ty⟩

#print axioms particle_regroup
#print axioms particle_merge
#print axioms particle_increments
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
