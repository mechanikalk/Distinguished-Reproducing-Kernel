import AbcSliceLight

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

variable {G H W : X}

/-- The third row here is the actual sum. -/
def AbcSliceSum (Q : X → X → Prop) (e o k l z a b c : X) : Prop :=
  ∃ n r u v, AbcPoint Q e o a b c n r ∧ AbcRepeatLeg Q e o c z ∧
    rpow_at Q e o r l u ∧ rpow_at Q e o c k v ∧ Smaller Q e o u v

theorem abc_slice_forget (w : rw_marked Q e o f M D P)
    (kk : IntrinsicSum Q k k s) (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o)
    (rz : AbcRadical Q e o z G) (bound : AbcAtMost Q e o W (AbcSliceEntry Q e o k l z G s)) :
    AbcAtMost Q e o W (AbcSliceSum Q e o k l z) := by
  intro n T hn all sep
  refine bound n (fun i a b _ => ∃ c, T i a b c ∧ AbcSliceSum Q e o k l z a b c) hn ?_ ?_
  · intro i hi hin
    obtain ⟨a,b,c,ti,hit⟩ := all i hi hin
    refine ⟨a,b,e,⟨c,ti,hit⟩,abc_slice_unit w kk hz nz rz ?_⟩
    obtain ⟨m,r,u,v,point,cz,rl,ck,ex⟩ := hit
    exact ⟨count_one w,am_one_live w,c,m,r,r,u,v,point,cz,am_one_left,rl,ck,ex⟩
  rintro i j a b _ x y _ ⟨c,ti,_,_,_,_,point,_⟩ ⟨g,tj,_,_,_,_,other,_⟩ ax by' _
  exact sep i j a b c x y g ti tj ax by' (abc_point_unique w point other ax by').1

/-- One W works for all sums at z, for all labels through G² and,
    if the radical of z is large enough, for every label. -/
def AbcSliceBounds (Q : X → X → Prop) (e o k l h z G W : X) : Prop :=
  AbcAtMost Q e o W (AbcSliceSum Q e o k l z) ∧
  ∃ H u v, am_mul Q e o G G H ∧ rpow_at Q e o z k u ∧ rpow_at Q e o G h v ∧
    AbcAtMost Q e o W (fun a b j => AbcOutputSlice Q e o k l z a b j ∧ Within Q e o j H) ∧
    (Within Q e o u v → AbcAtMost Q e o W (AbcOutputSlice Q e o k l z))

theorem abc_slice_bounds (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (kk : IntrinsicSum Q k k s)
    (kl : IntrinsicSum Q k e l) (ll : IntrinsicSum Q l l i) (ih : IntrinsicSum Q i e h)
    (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o) (rz : AbcRadical Q e o z G)
    (bound : AbcAtMost Q e o W (AbcSliceEntry Q e o k l z G s)) :
    AbcSliceBounds Q e o k l h z G W := by
  have hl := rc_succ hk kl
  have hh := rc_succ (count_add w hl hl ll) ih
  obtain ⟨H,_,GG⟩ := cd_mul w rz.1 rz.1
  obtain ⟨u,zk,_⟩ := abc_power w hz nz hk
  obtain ⟨v,_,Gh,_⟩ := rpow_total w (cd_axis w rz.1) hh
  refine ⟨abc_slice_forget w kk hz nz rz bound,H,u,v,GG,zk,Gh,
    abc_fewer bound (fun _ _ _ hit => abc_slice_light w kk GG hit.1 hit.2),?_⟩
  intro uv
  exact abc_fewer bound fun _ _ _ hit => abc_slice_light w kk GG hit
    (abc_slice_all w kl ll ih rz GG zk Gh uv hit)

#print axioms AbcSliceSum
#print axioms abc_slice_forget
#print axioms AbcSliceBounds
#print axioms abc_slice_bounds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
