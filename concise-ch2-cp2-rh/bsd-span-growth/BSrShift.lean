import BSrExact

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

/-- Undo one pass using the same scan, with no new rate parameter.
    BGeRead at G takes a divisor sum after restricting the support. -/
theorem bsr_shift (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (pair : BGePair Q e o t m G) (hv : rc_count Q e o v) (hu : rc_count Q e o u)
    (mv : am_mul Q e o m v p) (tu : am_mul Q e o t u q) :
    BGeRead Q e o (BFsInside Q e o t) G p q ↔
      BGeRead Q e o (BFsInside Q e o t) (BODiv Q e o G) v u := by
  have src := bo_repeat_data w (bfs_keep w data (bfs_inside w ht))
  have out := bo_repeat_data w (bfs_keep w (bo_repeat_data w data) (bfs_inside w ht))
  have hp := count_mul w hm hv mv
  have hq := count_mul w ht hu tu
  constructor
  · intro here
    obtain ⟨d,hd,tm⟩ := cd_mul w ht hm
    obtain ⟨x,_,tp⟩ := cd_mul w ht hp
    obtain ⟨y,_,mq⟩ := cd_mul w hm hq
    exact bsr_unscale w out hv hu hd (aq_live w tm nt nm) (am_compose w tm mv tp)
      (am_compose w (aq_comm w tm (cd_axis w hm)) tu mq)
      (bsr_step w data ht hm pair hp hq here tp mq)
  intro next
  obtain ⟨a,b,r,s,ha,_,hb,nb,ta,mb,actual,after⟩ := pair
  have hr := count_mul w ht ha ta
  have hs := count_mul w hm hb mb
  obtain ⟨x,_,vs⟩ := cd_mul w hv hs
  obtain ⟨y,_,ur⟩ := cd_mul w hu hr
  have xy := bge_rigid w hv hu hr hs out next after vs ur
  have bp := am_compose w (aq_comm w mv (cd_axis w hv)) mb vs
  have aq := am_compose w (aq_comm w tu (cd_axis w hu)) ta ur
  obtain ⟨z,_,bq⟩ := cd_mul w hb hq
  have qa := am_move w aq am_refl am_refl (am_rev xy)
  exact bsr_unscale w src hp hq hb nb (aq_comm w bp (cd_axis w hb)) bq
    (bge_scale w hb hq qa (aq_comm w bq (cd_axis w hq)) actual)

/-- The first reading fixes the index. The simultaneous opposite
    reading is exactly what remains for fading at that same index. -/
theorem bsr_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (scan : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m)
    (lt : Smaller Q e o m t)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (rate : BGeRead Q e o (BFsInside Q e o t) (BUCoeff Q e o A B h) a b)
    (tx : rpow_at Q e o t i x) (my : rpow_at Q e o m i y)
    (xa : am_mul Q e o x a v) (yb : am_mul Q e o y b u)
    (mv : am_mul Q e o m v p) (tu : am_mul Q e o t u q) (pc : IntrinsicSum Q p c o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) l G) (lj : IntrinsicSum Q l e j) :
    (BGeRead Q e o (BFsInside Q e o t) G p q ↔ SameRow Q i j) ∧
    (BGeRead Q e o (BFsInside Q e o t) G p q ∧
      BGeRead Q e o (fun n => ¬ BFsInside Q e o t n) G c q ↔
        SameRow Q i j ∧ BOFades Q e o (BUCoeff Q e o A B h) j) := by
  have src := (bu_reading w hA hB mask).1
  obtain ⟨hm,nm⟩ := bge_scan w ht nt scan
  have hv := count_mul w (bmo_count w ht tx) ha xa
  have hu := count_mul w (bmo_count w hm my) hb yb
  have nu := aq_live w yb (bmo_live w nm my) nb
  have index := (bsr_shift w (bo_layer w src path).2 ht nt hm nm
    (bge_supply w hA hB mask path ht nt scan) hv hu mv tu).trans
    (bsr_exact w hA hB mask (bo_more path lj) ht nt scan lt ha na hb nb rate tx my xa yb)
  have rest := fun first => bge_layer w src path lj (bfs_inside w ht)
    (count_mul w hm hv mv) (count_mul w ht hu tu) (aq_live w tu nt nu) first pc
  exact ⟨index,fun hit => ⟨index.mp hit.1,(rest hit.1).mpr hit.2⟩,
    fun hit => ⟨index.mpr hit.1,(rest (index.mpr hit.1)).mp hit.2⟩⟩

#print axioms bsr_shift
#print axioms bsr_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
