import AbcMirrorCompare

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {K U V : X}

/-- The index and fourth power of the proposed coefficient are fixed
    before the original sums. A failed comparison supplies a strict
    reading at that coefficient on a genuine primitive Gaussian square. -/
def AbcMirrorTransfer (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k d, rc_count Q e o k → rc_count Q e o d → (¬ SameRow Q d o) →
    ∃ p U V, rc_count Q e o p ∧ (¬ SameRow Q p o) ∧ AbcMirrorIndex Q e k p ∧
      am_mul Q e o d d U ∧ am_mul Q e o U U V ∧
      ∀ a b c n r, AbcPoint Q e o a b c n r →
        AbcEstimate Q e o c r k d ∨
        ∃ K s x y z, AbcMirrorImage Q e o a b c r K s ∧
          AbcReading Q e o K s p V x y z ∧ Smaller Q e o z x

theorem abc_mirror_transfer (w : rw_marked Q e o f M D P) : AbcMirrorTransfer Q e o := by
  intro k d hk hd nd
  obtain ⟨p,hp,np,index⟩ := abc_mirror_index w hk
  obtain ⟨U,hU,dd⟩ := cd_mul w hd hd
  obtain ⟨V,hV,UU⟩ := cd_mul w hU hU
  have nU := aq_live w dd nd nd
  have nV := aq_live w UU nU nU
  refine ⟨p,U,V,hp,np,index,dd,UU,?_⟩
  intro a b c n r point
  obtain ⟨x,y,z,⟨ck,⟨l,kl,rl⟩,dy⟩,hx,hy,hz,_,_,nz,unique⟩ :=
    abc_reading_exists w point hk hd nd
  rcases abc_order w hx hz with ⟨g,hg,xg⟩|zx
  · left
    intro i j t read
    obtain ⟨xi,_,zt⟩ := unique i j t read
    exact ⟨g,hg,(ag_rows w xi am_refl zt).mp xg⟩
  have yz := divisor_within w hy nz ⟨d,hd,aq_comm w dy (cd_axis w hy)⟩
  have diff := abc_smooth_reach w point kl ck rl (abc_smooth_above w hy hx yz zx)
  obtain ⟨K,s,image⟩ := abc_mirror_construct w point diff
  obtain ⟨_,_,_,out⟩ := abc_tri_output image.1
  obtain ⟨X',Y,Z,read,hX,_,hZ,_,_,_,agree⟩ := abc_reading_exists w out hp hV nV
  refine .inr ⟨K,s,X',Y,Z,image,read,(abc_order w hX hZ).resolve_left ?_⟩
  rintro ⟨g,hg,Xg⟩
  have upper : AbcEstimate Q e o K s p V := by
    intro i j t test
    obtain ⟨Xi,_,Zt⟩ := agree i j t test
    exact ⟨g,hg,(ag_rows w Xi am_refl Zt).mp Xg⟩
  exact read_no_back w zx ((abc_mirror_descent w point image index hd nd dd UU upper)
    x y z ⟨ck,⟨l,kl,rl⟩,dy⟩)

#print axioms AbcMirrorTransfer
#print axioms abc_mirror_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
