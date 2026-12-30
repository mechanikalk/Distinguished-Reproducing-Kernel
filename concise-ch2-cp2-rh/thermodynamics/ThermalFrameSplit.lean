import ThermalBlankStage

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Work in a frame based at an arbitrary nonzero point. The
    coefficient on its perpendicular sets the excess squared radius. -/
theorem thermal_frame_offset (w : rw_marked Q e o f M D P) (ee : Q e e)
    (fr : PlaneFrame Q e o m d v) (pm : ro_positive Q e o m)
    (mp : am_mul Q e o m p e) (ab : am_star Q e o b b)
    (bb : am_mul Q e o b b a) (ma : am_mul Q e o m a g)
    (pg : IntrinsicSum Q p g t) :
    ∃ z j, Q d z ∧ ap_value Q e o z z t ∧ ap_value Q e o z v j ∧ am_mul Q e o m b j := by
  have rb := ad_axis w bb
  have inv := am_reverse w mp
  obtain ⟨j,mj,_⟩ := am_total w (ad_axis w mp) b
  obtain ⟨z,form⟩ := frame_sum_total w (ad_axis w inv) rb d v
  obtain ⟨zd,zv⟩ := frame_sum_read w fr form inv (aq_comm w mj rb)
  obtain ⟨_,_,pd,bv,add⟩ := form
  have zp := ah_right w zd (ro_self w (inverse_positive w pm mp).1) pd am_one_left
  have zg := ah_right w zv ab bv (am_compose w mj bb ma)
  exact ⟨z,j,w.1 _ _ ((thermal_contact_one w ee).mpr zd),ah_add_right w zp zg add pg,zv,mj⟩

/-- Every shell strictly above the inverse radius has two different
    contacts with d. The row d need not be scalar or self-adjoint. -/
theorem thermal_frame_split (w : rw_marked Q e o f M D P) (ee : Q e e)
    (two : IntrinsicSum Q e e r) (dd : ap_value Q e o d d m)
    (pm : ro_positive Q e o m) (mp : am_mul Q e o m p e) (pt : ro_less Q e o p t) :
    ∃ y z, Q d y ∧ Q d z ∧ ap_value Q e o y y t ∧ ap_value Q e o z z t ∧
      ¬ SameRow Q y z := by
  obtain ⟨v,fr,_⟩ := frame_complete w dd pm.2
  obtain ⟨g,pg,sum⟩ := pt
  obtain ⟨a,⟨⟨b,ab,bb⟩,na⟩,ma,_⟩ := thermal_divide w pm pg
  obtain ⟨c,bc⟩ := (an_group w).reversible.onto b o
  have neg : hs_sign Q o false b c := bc
  have ac := hs_sign_star w ab neg neg
  have cc := signed_product_cancel w (ad_axis w bb) (ad_axis w bb) bb neg neg
  obtain ⟨y,i,dy,yy,yv,mi⟩ := thermal_frame_offset w ee fr pm mp ab bb ma sum
  obtain ⟨z,j,dz,zz,zv,mj⟩ := thermal_frame_offset w ee fr pm mp ac cc ma sum
  refine ⟨y,z,dy,dz,yy,zz,?_⟩
  intro yz
  have ij := ap_unique w (ap_compat w yv yz am_refl am_refl) zv
  have eq := (am_cancel w pm.2 mi mj).mpr ij
  have bo := thermal_twice w two ((ag_rows w am_refl (am_rev eq) am_refl).mp bc)
  exact na ((am_zero w bb).mpr (.inl (((am_zero w bo).mp am_refl).resolve_left (ri_two_live w two))))

#print axioms thermal_frame_offset
#print axioms thermal_frame_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
