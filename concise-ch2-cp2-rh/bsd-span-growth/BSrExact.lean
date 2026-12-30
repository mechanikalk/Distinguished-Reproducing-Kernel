import BSrRate
import BSrRatio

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

/-- A supported reading fixes the pass index once the initial reading
    and both counts are fixed. All equalities are row equalities. -/
theorem bsr_exact (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) j G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (scan : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m)
    (lt : Smaller Q e o m t)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (rate : BGeRead Q e o (BFsInside Q e o t) (BUCoeff Q e o A B h) a b)
    (tx : rpow_at Q e o t i x) (my : rpow_at Q e o m i y)
    (xa : am_mul Q e o x a v) (yb : am_mul Q e o y b u) :
    BGeRead Q e o (BFsInside Q e o t) G v u ↔ SameRow Q i j := by
  refine ⟨?_,fun ij => bsr_rate w hA hB mask path ht nt scan ha hb rate
    (rpow_move w tx am_refl ij am_refl) (rpow_move w my am_refl ij am_refl) xa yb⟩
  intro obs
  obtain ⟨hm,nm⟩ := bge_scan w ht nt scan
  obtain ⟨hj,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  obtain ⟨z,tz,hz⟩ := bmo_pow w ht hj
  obtain ⟨c,mc,hc⟩ := bmo_pow w hm hj
  obtain ⟨r,hr,za⟩ := cd_mul w hz ha
  obtain ⟨s,hs,cb⟩ := cd_mul w hc hb
  have hx := bmo_count w ht tx
  have hy := bmo_count w hm my
  have hv := count_mul w hx ha xa
  have hu := count_mul w hy hb yb
  have actual := bsr_rate w hA hB mask path ht nt scan ha hb rate tz mc za cb
  obtain ⟨p,_,vs⟩ := cd_mul w hv hs
  obtain ⟨q,_,ur⟩ := cd_mul w hu hr
  have pq := bge_rigid w hv hu hr hs
    (bo_repeat_data w (bfs_keep w data (bfs_inside w ht))) obs actual vs ur
  obtain ⟨d,hd,ab⟩ := cd_mul w ha hb
  apply bsr_ratio w ht hm nm lt tx my tz mc
  intro l k xl yk
  have ld := bge_pair w ha hx hc hb xa (aq_comm w xl (cd_axis w hc)) cb ab vs
  have kd := bge_pair w hb hy hz ha yb (aq_comm w yk (cd_axis w hz)) za
    (aq_comm w ab (cd_axis w hb)) ur
  exact (am_cancel w (aq_live w ab na nb) (aq_comm w ld (cd_axis w hd))
    (aq_comm w kd (cd_axis w hd))).mpr pq

#print axioms bsr_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
