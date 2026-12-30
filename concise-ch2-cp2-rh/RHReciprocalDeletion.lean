import RHDefectProjectorReturn
import RHDeletionLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- Two one-sided deletions and their paired coefficient. The reconstructed
    actions need not preserve a table. -/
def SplitDeletion (Q : X → X → Prop) (e o n a c x u v b h y z : X) :=
  Aligned Q e v ∧ SplitAt Q e o n z u v ∧
  (∃ d, IntrinsicSum Q b d a ∧ am_mul Q e o u d a) ∧
  (∃ g, IntrinsicSum Q h g c ∧ am_mul Q e o v g c) ∧
  am_mul Q e o b h y ∧ CoefficientShift Q e o n x y z

theorem reciprocal_deletion (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (np : ¬ SameRow Q p o) (pn : NormAt Q e o p n)
    (na : ¬ SameRow Q a o) (nc : ¬ SameRow Q c o) (rc : Aligned Q e c)
    (ac : am_mul Q e o a c x) (ru : Aligned Q e u) (nu : ¬ SameRow Q u o) :
    ∃ v b h y z, SplitDeletion Q e o n a c x u v b h y z ∧
      (hs_central K (DeletionAction Q e o p a b) ↔ am_star Q e o u v) ∧
      (hs_central L (DeletionAction Q e o p c h) ↔ am_star Q e o u v) := by
  have nn := fun h => np ((norm_zero w pn).mp h)
  obtain ⟨v,vu⟩ := ap_divide w ru (norm_pair_axis w pn).1 nu
  have rv := ad_axis w vu
  have uv := aq_comm w vu ru
  have nv := fun z => nn ((am_zero w vu).mpr (.inl z))
  obtain ⟨b,d,rb,bd,ud,_⟩ := deletion_data w pin (ad_axis w ac) ru nu
  obtain ⟨h,g,rh,hg,vg,_⟩ := deletion_data w pin rc rv nv
  obtain ⟨y,bh,_⟩ := am_total w rb h
  obtain ⟨z,r,t,sp,ny,zx,rt,_,_,adj,both,_⟩ :=
    deletion_joint w pin k' l' np pn na nc rc rh bd hg ud vg ac bh uv
  exact ⟨v,b,h,y,z,⟨rv,sp,⟨d,bd,ud⟩,⟨g,hg,vg⟩,bh,r,t,ny,zx,rt⟩,adj,both.symm.trans adj⟩

#print axioms SplitDeletion
#print axioms reciprocal_deletion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
