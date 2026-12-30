import AbcLateForce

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
variable {A B C E F H I J K L R S T U V W Y Z : X}

/-- Compare one row, determined by finitely many tests at Y,
    with a fixed power of Y. Choose the power before the scale. -/
def AbcLateSmall (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ E, rc_count Q e o E ∧ (¬ SameRow Q E o) ∧
    ∀ d K, IntrinsicSum Q e e d → rc_count Q e o K → (¬ SameRow Q K o) →
      ∃ V h Z, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧ AbcRayScale Q e o d K V h ∧
        rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
        ∀ Y z H, rc_count Q e o Y → Smaller Q e o Z Y →
          AbcLateRow Q e o d h V Y z → rpow_at Q e o Y E H → Within Q e o z H

theorem abc_late_small (w : rw_marked Q e o f M D P)
    (all : AbcUniform Q e o) : AbcLateSmall Q e o := by
  obtain ⟨E,hE,nE,test⟩ := abc_layer_small w all
  refine ⟨E,hE,nE,?_⟩
  intro d K two hK nK
  obtain ⟨V,h,Z,hh,nh,scale,hZ,nZ,check⟩ := test d K two hK nK
  obtain ⟨hV,nV,dV⟩ := abc_late_scale w two scale
  refine ⟨V,h,Z,hh,nh,scale,hZ,nZ,?_⟩
  intro Y z H hY ZY row YH
  have nY : ¬ SameRow Q Y o := by
    obtain ⟨g,hg,_,Zg⟩ := ZY
    exact abc_add_live w hZ hg nZ Zg
  have good := (abc_late_exact w two hh hV nV dV hY nY row row.1 row.2.1).mp (cd_self w row.1)
  exact check Y z H hY ZY YH row.1 row.2.1
    ((abc_late_class w hV nV row.1 row.2.1).2.mp good.1) good.2

theorem abc_late_uniform (w : rw_marked Q e o f M D P)
    (small : AbcLateSmall Q e o) : AbcUniform Q e o := by
  obtain ⟨E,hE,_,test⟩ := small
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨_,_,_,_,_,_,_,_,force⟩ := abc_late_force w d E two hE
  apply abc_tail_uniform w
  intro k hk nk
  obtain ⟨_,K,_,_,hK,nK,send⟩ := force k hk nk
  obtain ⟨V,h,Z,hh,_,scale,hZ,nZ,check⟩ := test d K two hK nK
  refine ⟨Z,hZ,nZ,?_⟩
  intro a b c n r l x y point kl ck rl yx
  have pick := (abc_common_height w).mpr ⟨a,b,n,r,l,x,y,point,kl,ck,rl,yx⟩
  obtain ⟨Y,z,H,hY,cY,row,YH,Hz⟩ := send V h hh scale c pick
  exact within_trans w cY ((abc_order w hY hZ).resolve_right
    (fun ZY => read_no_back w Hz (check Y z H hY ZY row YH)))

#print axioms AbcLateSmall
#print axioms abc_late_small
#print axioms abc_late_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
