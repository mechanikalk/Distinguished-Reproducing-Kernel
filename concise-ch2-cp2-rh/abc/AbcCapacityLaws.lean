import AbcCapacity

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

/-- Hold the label bound and radical fixed while changing only the
    compared power from the height of the point to the ceiling. -/
def AbcCapacityLaws (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ a b c n r k Y W, AbcPoint Q e o a b c n r → rc_count Q e o k →
    rc_count Q e o Y → Within Q e o c Y → rc_count Q e o W →
    ∃ U x y s z, IntrinsicSum Q W e U ∧ rpow_at Q e o c k x ∧ rpow_at Q e o r k y ∧
      rpow_at Q e o Y k s ∧ am_mul Q e o U y z ∧
      (AbcCapacity Q e o W x y ↔ Within Q e o x z) ∧
      (AbcCapacity Q e o W s y ↔ Within Q e o s z) ∧
      (AbcAtMost Q e o W (AbcMass Q e o k Y) → Within Q e o x z) ∧
      (AbcAtMost Q e o W (AbcCeilingMass Q e o k Y) → Within Q e o s z)

theorem abc_capacity_laws (w : rw_marked Q e o f M D P) : AbcCapacityLaws Q e o := by
  intro a b c n r k Y W point hk hY cY hW
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨U,wu⟩ := (an_group w).reversible.toProbeSum.total W e
  obtain ⟨x,ck,hx,_⟩ := abc_power w hc nc hk
  obtain ⟨y,rk,hy,ny,_⟩ := abc_power w hr nr hk
  obtain ⟨s,_,yk,_⟩ := rpow_total w (cd_axis w hY) hk
  obtain ⟨z,_,uy⟩ := cd_mul w (rc_succ hW wu) hy
  have first := abc_capacity_iff w hx hy ny hW wu uy
  have second := abc_capacity_iff w (abc_power_count w hY yk) hy ny hW wu uy
  refine ⟨U,x,y,s,z,wu,ck,rk,yk,uy,first,second,?_,?_⟩
  · intro cap
    exact first.mp (abc_capacity_of_total (a := a) (b := b) cap
      (fun _ _ hj nj jy lt => ⟨hj,nj,c,n,r,x,y,_,point,cY,ck,rk,jy,lt⟩))
  intro cap
  exact second.mp (abc_capacity_of_total (a := a) (b := b) cap
    (fun _ _ hj nj jy lt => ⟨hj,nj,c,n,r,s,y,_,point,cY,yk,rk,jy,lt⟩))

#print axioms AbcCapacityLaws
#print axioms abc_capacity_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
