import BAFold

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- With a unit at each positive row the first scan reads its endpoint. -/
theorem ba_triangle_scan (w : rw_marked Q e o f M D P)
    (read : BOScan Q e o (BAOnes Q e) o n u) : SameRow Q u n := by
  refine read (fun i t => SameRow Q t i)
    (fun _ _ io to' => am_trans to' (am_rev io)) ?_
  intro i j a b hi ai ij step
  obtain ⟨_,t,te,at'⟩ := step.resolve_right (fun no => no.1 (cd_zero w (rc_succ hi ij) am_refl))
  exact (an_group w).single ((ag_rows w ai te am_refl).mp at') ij

/-- At spacing d the first scan reads the quotient in the division
    of n by d. The remainder witnesses the upper bound. -/
theorem ba_triangle_stride (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hn : rc_count Q e o n)
    (read : BOScan Q e o (BKStride Q e o (BAOnes Q e) d) o n u) :
    rc_count Q e o u ∧ ∃ x, am_mul Q e o d u x ∧ Within Q e o x n := by
  have data := bk_stride w (ba_ones w) hd nd
  obtain ⟨_,atN⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
  obtain ⟨_,q,r,_,_,_,_,_,_,_,_,_,⟨hq,hr,_,x,dq,xr⟩,_,_,_,_,_,first,stride,_⟩ :=
    bk_interpolate w (ba_ones w) hd nd hn atN
  have qu := am_trans (am_rev (ba_triangle_scan w first)) (bk_same w data stride read)
  exact ⟨count_move w hq qu,x,am_move w dq am_refl qu am_refl,r,hr,xr⟩

/-- The scaled contribution at the next endpoint b is at most b.
    Meanwhile the square grows by the old endpoint and b together. -/
theorem ba_triangle (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hn : rc_count Q e o n)
    (nn : am_mul Q e o n n s) (atN : BKAt Q e o (BAOnes Q e) n d v) :
    rc_count Q e o v ∧ ∃ u, am_mul Q e o d v u ∧ Within Q e o u s := by
  refine atN (fun i t => ∀ s, rc_count Q e o i → am_mul Q e o i i s →
    rc_count Q e o t ∧ ∃ u, am_mul Q e o d t u ∧ Within Q e o u s) ?_ ?_ s hn nn
  · intro i t io to' s _ ii
    exact ⟨rc_null to',o,am_move w (am_zero_right w (cd_axis w hd)) am_refl (am_rev to') am_refl,
      o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ((am_zero w ii).mpr (.inl io)))⟩
  intro a b i j ha ih ab step s hb bb
  obtain ⟨_,t,read,it⟩ := step.resolve_right (fun no => no.1 (cd_zero w hb am_refl))
  obtain ⟨z,_,aa⟩ := cd_mul w ha ha
  obtain ⟨hi,x,di,xz⟩ := ih z ha aa
  obtain ⟨ht,y,dt,k,hk,yk⟩ := ba_triangle_stride w hd nd hb read
  obtain ⟨p,_,ap⟩ := cd_mul w ha hb
  have zp := ag_distrib w ab aa (am_one_right w (cd_axis w ha)) ap
  have pb := ad_right w (an_group w) ab ap am_one_left bb
  obtain ⟨l,hl,xl⟩ := within_trans w xz (show Within Q e o z p from ⟨a,ha,zp⟩)
  obtain ⟨r,lk⟩ := (an_group w).reversible.toProbeSum.total l k
  obtain ⟨u,dj,_⟩ := am_total w (cd_axis w hd) j
  exact ⟨count_add w hi ht it,u,dj,r,count_add w hl hk lk,
    bp_grid w xl yk pb (ag_distrib w it di dt dj) lk⟩

/-- Twice the unspaced total is the endpoint square plus the endpoint. -/
theorem ba_triangle_double (w : rw_marked Q e o f M D P)
    (nn : am_mul Q e o n n s) (total : BOTotal Q e o (BAOnes Q e) n v)
    (twice : IntrinsicSum Q v v u) : IntrinsicSum Q s n u := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  refine total (fun a b => ∀ x y, am_mul Q e o a a x → IntrinsicSum Q b b y →
    IntrinsicSum Q x a y) ?_ ?_ s u nn twice
  · intro a b ao bo x y aa by'
    have xo := (am_zero w aa).mpr (.inl ao)
    exact (rc_add_zero w ao).mpr (am_trans xo (am_trans (am_rev bo) ((rc_add_zero w bo).mp by')))
  intro a b i j ha ih ab step x y bb jj
  have hb := rc_succ ha ab
  obtain ⟨_,t,read,it⟩ := step.resolve_right (fun no => no.1 (cd_zero w hb am_refl))
  have ib := (ag_rows w am_refl (ba_triangle_scan w read) am_refl).mp it
  obtain ⟨z,_,aa⟩ := cd_mul w ha ha
  obtain ⟨k,ii⟩ := plus i i
  obtain ⟨l,bl⟩ := plus b b
  obtain ⟨p,_,ap⟩ := cd_mul w ha hb
  have kp := grp.single (ih z k aa ii) (ag_distrib w ab aa (am_one_right w (cd_axis w ha)) ap)
  have kb := (ag_rows w kp am_refl am_refl).mpr (ad_right w grp ab ap am_one_left bb)
  exact defect_assoc w kb bl (bp_grid w ib ib jj ii bl)

theorem ba_lower (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (nn : am_mul Q e o n n s) (total : BOTotal Q e o (BAOnes Q e) n v)
    (twice : IntrinsicSum Q v v u) : Within Q e o s u :=
  ⟨n,hn,ba_triangle_double w nn total twice⟩

#print axioms ba_triangle_scan
#print axioms ba_triangle_stride
#print axioms ba_triangle
#print axioms ba_triangle_double
#print axioms ba_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
