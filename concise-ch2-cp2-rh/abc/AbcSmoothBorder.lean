import AbcSmoothPairs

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

/-- For any fixed d = m+1, the linear bound already holds below
    j^d ≤ s^m. Its threshold is independent of the sum exponent k. -/
theorem abc_smooth_border (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (md : IntrinsicSum Q m e d) :
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ s k l x, rc_count Q e o s → Smaller Q e o T s →
        rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l →
        rpow_at Q e o s m x →
        AbcAtMost Q e o s (fun a b j => AbcSmoothEntry Q e o s k l a b j ∧
          ∃ v, rpow_at Q e o j d v ∧ Within Q e o v x) := by
  obtain ⟨T,hT,nT,all⟩ := abc_smooth_budget w (rc_succ hm md) (roc_live w hm md)
  refine ⟨T,hT,nT,?_⟩
  intro s k l x hs Ts hk nk kl sm
  have more := Ts
  obtain ⟨i,hi,_,Ti⟩ := more
  have ns := abc_add_live w hT hi nT Ti
  have hx := abc_power_count w hs sm
  obtain ⟨y,_,sx⟩ := cd_mul w hs hx
  obtain ⟨V,z,hV,_,Vd,zy,cap⟩ :=
    all s k l x y hs Ts hk nk kl hx (abc_power_live w hs ns sm) sx
  have vs := (abc_order w hV hs).resolve_right fun ⟨g,hg,_,sg⟩ =>
    read_no_back w zy (abc_power_mono w hs hV ⟨g,hg,sg⟩ (rpow_succ sm md sx) Vd)
  exact fun n A hn hits sep => within_trans w (cap n A hn hits sep) vs

#print axioms abc_smooth_border
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
