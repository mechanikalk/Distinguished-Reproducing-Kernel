import TrackInput

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- Non-strict comparison on positive rows, with no choice of representatives. -/
theorem tre_le_trans (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (xy : ¬ ro_less Q e o y x) (yz : ¬ ro_less Q e o z y) : ¬ ro_less Q e o z x := by
  intro zx
  rcases ro_total w (ro_self w px.1) (ro_self w py.1) with r|lt|gt
  · exact yz (ro_lt_rows w zx am_refl r)
  · exact yz (ro_trans w zx lt)
  exact xy gt

theorem tre_sum_le (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y) (pa : ro_positive Q e o a)
    (xa : ¬ ro_less Q e o a x) (yb : ¬ ro_less Q e o b y)
    (xy : IntrinsicSum Q x y u) (ab : IntrinsicSum Q a b v) : ¬ ro_less Q e o v u := by
  obtain ⟨t,ay⟩ := (an_group w).reversible.total a y
  exact tre_le_trans w (ro_rise w px.1 py xy) (ro_rise w pa.1 py ay)
    (fun h => xa ((ro_translate w (an_swap w ay) (an_swap w xy)).mpr h))
    (fun h => yb ((ro_translate w ab ay).mpr h))

theorem tre_mul_le (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y) (pa : ro_positive Q e o a)
    (xa : ¬ ro_less Q e o a x) (yb : ¬ ro_less Q e o b y)
    (xy : am_mul Q e o x y u) (ab : am_mul Q e o a b v) : ¬ ro_less Q e o v u := by
  obtain ⟨t,ay,_⟩ := am_total w (cq_axis w pa) y
  have ry := cq_axis w py
  exact tre_le_trans w (ro_times w px py xy) (ro_times w pa py ay)
    (fun h => xa ((ro_dilate w py (ah_reverse w ry ay) (ah_reverse w ry xy)).mpr h))
    (fun h => yb ((ro_dilate w pa ab ay).mpr h))

/-- If v=u+b, then v²=u²+(u+v)b. -/
theorem tre_square (w : rw_marked Q e o f M D P)
    (ub : IntrinsicSum Q u b v) (uv : IntrinsicSum Q u v s)
    (uu : am_mul Q e o u u x) (vv : am_mul Q e o v v y)
    (sb : am_mul Q e o s b t) : IntrinsicSum Q x t y := by
  obtain ⟨h,uh,_⟩ := am_total w (ad_axis w uu) b
  obtain ⟨j,vj,_⟩ := am_total w (ad_axis w vv) b
  obtain ⟨k,uk,_⟩ := am_total w (ad_axis w uu) v
  exact az_rotate w (ag_distrib w ub uu uh uk)
    (ad_right w (an_group w) uv uh vj sb)
    (ag_distrib w ub (ah_reverse w (ad_axis w vv) uk) vj vv)

/-- Reassociate the four factors of a step without changing its output name. -/
theorem tre_four (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (xu : trq_move Q e o d x u) (uu : am_mul Q e o u u l) :
    ∃ h, am_mul Q e o l l h ∧ am_mul Q e o d x h := by
  obtain ⟨_,_,a,h,⟨r,ur,ua⟩,uh,xh⟩ := xu
  have la := am_move w ua am_refl (am_congr w ur uu am_refl am_refl) am_refl
  exact ⟨h,am_compose w uu la uh,ah_reverse w (cq_axis w pd) xh⟩

/-- Difference of fourth powers in the direction required by the update.
    With s=u+v and t=u²+v² this gives (t s)b=d a. -/
theorem tre_factor (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (xa : IntrinsicSum Q x a y) (ub : IntrinsicSum Q u b v)
    (uu : am_mul Q e o u u l) (vv : am_mul Q e o v v k)
    (uv : IntrinsicSum Q u v s) (lk : IntrinsicSum Q l k t)
    (ts : am_mul Q e o t s m) (da : am_mul Q e o d a p) :
    am_mul Q e o m b p := by
  obtain ⟨i,li,xi⟩ := tre_four w pd xu uu
  obtain ⟨j,kj,yj⟩ := tre_four w pd yv vv
  obtain ⟨g,sg,_⟩ := am_total w (an_sum_axis w (ad_axis w uu) (ad_axis w vv) uv) b
  obtain ⟨z,tz,_⟩ := am_total w (ad_axis w ts) g
  have iz := tre_square w (tre_square w ub uv uu vv sg) lk li kj tz
  have zp := (an_group w).cancel iz (ag_distrib w xa xi da yj) am_refl
  exact am_compose w ts sg (am_move w tz am_refl am_refl zp)

/-- On the closed band [1,2] the product of the two factors lies between
    2² and 2⁵. No analytic estimate is used. -/
theorem tre_range (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e d) (bu : tr_band Q e o d u) (bv : tr_band Q e o d v)
    (uu : am_mul Q e o u u l) (vv : am_mul Q e o v v k)
    (uv : IntrinsicSum Q u v s) (lk : IntrinsicSum Q l k t)
    (ts : am_mul Q e o t s m)
    (dd : am_mul Q e o d d q) (dq : am_mul Q e o d q r) (rq : am_mul Q e o r q g) :
    (¬ ro_less Q e o m q) ∧ ¬ ro_less Q e o g m := by
  have pe := ro_unit w
  have pd := ro_rise w pe.1 pe ee
  have pq := ro_times w pd pd dd
  have pr := ro_times w pd pq dq
  have pl := ro_times w bu.1 bu.1 uu
  have pk := ro_times w bv.1 bv.1 vv
  have ps := ro_rise w bu.1.1 bv.1 uv
  have pt := ro_rise w pl.1 pk lk
  have dl := tre_mul_le w pe pe bu.1 bu.2.1 bu.2.1 am_one_left uu
  have dk := tre_mul_le w pe pe bv.1 bv.2.1 bv.2.1 am_one_left vv
  have lq := tre_mul_le w bu.1 bu.1 pd bu.2.2 bu.2.2 uu dd
  have kq := tre_mul_le w bv.1 bv.1 pd bv.2.2 bv.2.2 vv dd
  have ds := tre_sum_le w pe pe bu.1 bu.2.1 bv.2.1 ee uv
  have dt := tre_sum_le w pe pe pl dl dk ee lk
  have sq := tre_sum_le w bu.1 bv.1 pd bu.2.2 bv.2.2 uv
    (ad_right w (an_group w) ee am_one_left am_one_left dd)
  have tr := tre_sum_le w pl pk pq lq kq lk
    (ad_right w (an_group w) ee am_one_left am_one_left dq)
  exact ⟨tre_mul_le w pd pd pt dt ds dd ts,tre_mul_le w pt ps pr tr sq ts rq⟩

/-- The output difference b satisfies 2b ≤ a ≤ 16b. The upper
    multiplier is written using the recovered product alone. -/
theorem tre_ratio (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (bu : tr_band Q e o d u) (bv : tr_band Q e o d v)
    (b1 : ro_positive Q e o b) (xa : IntrinsicSum Q x a y) (ub : IntrinsicSum Q u b v)
    (dd : am_mul Q e o d d q) (qq : am_mul Q e o q q n)
    (db : am_mul Q e o d b i) (nb : am_mul Q e o n b j) :
    (¬ ro_less Q e o a i) ∧ ¬ ro_less Q e o j a := by
  have pd := ro_rise w (ro_unit w).1 (ro_unit w) ee
  have rd := cq_axis w pd
  have rb := cq_axis w b1
  obtain ⟨l,uu,_⟩ := am_total w (cq_axis w bu.1) u
  obtain ⟨k,vv,_⟩ := am_total w (cq_axis w bv.1) v
  obtain ⟨s,uv⟩ := (an_group w).reversible.total u v
  obtain ⟨t,lk⟩ := (an_group w).reversible.total l k
  have pt := ro_rise w (ro_times w bu.1 bu.1 uu).1 (ro_times w bv.1 bv.1 vv) lk
  obtain ⟨m,ts,_⟩ := am_total w (cq_axis w pt) s
  obtain ⟨r,dq,_⟩ := am_total w rd q
  obtain ⟨g,dn,_⟩ := am_total w rd n
  have rq := am_compose w dq qq dn
  obtain ⟨lo,hi⟩ := tre_range w ee bu bv uu vv uv lk ts dd dq rq
  obtain ⟨p,da,_⟩ := am_total w rd a
  have bp := ah_reverse w rb (tre_factor w pd xu yv xa ub uu vv uv lk ts da)
  obtain ⟨h,di,_⟩ := am_total w rd i
  obtain ⟨z,dj,_⟩ := am_total w rd j
  have bh := ah_reverse w rb (am_compose w dd db di)
  have bz := ah_reverse w rb (am_compose w dn nb dj)
  exact ⟨fun ai => lo ((ro_dilate w b1 bp bh).mpr ((ro_dilate w pd da di).mp ai)),
    fun ja => hi ((ro_dilate w b1 bz bp).mpr ((ro_dilate w pd dj da).mp ja))⟩

theorem tre_half (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (bu : tr_band Q e o d u) (bv : tr_band Q e o d v)
    (_a1 : ro_positive Q e o a) (b1 : ro_positive Q e o b)
    (xa : IntrinsicSum Q x a y) (ub : IntrinsicSum Q u b v) :
    (∀ r, IntrinsicSum Q b b r → ¬ ro_less Q e o a r) ∧
      ∃ n t, rc_count Q e o n ∧ am_mul Q e o n b t ∧ ¬ ro_less Q e o t a := by
  have cd := rc_succ (rc_one w) ee
  obtain ⟨q,dd,_⟩ := am_total w (rc_axis w cd) d
  have cq := rc_mul w cd cd dd
  obtain ⟨n,qq,_⟩ := am_total w (rc_axis w cq) q
  have cn := rc_mul w cq cq qq
  obtain ⟨i,db,_⟩ := am_total w (rc_axis w cd) b
  obtain ⟨j,nb,_⟩ := am_total w (rc_axis w cn) b
  obtain ⟨lo,hi⟩ := tre_ratio w ee xu yv bu bv b1 xa ub dd qq db nb
  have bbi := ad_right w (an_group w) ee am_one_left am_one_left db
  exact ⟨fun _ bbr ar => lo (ro_lt_rows w ar am_refl ((an_group w).single bbr bbi)),
    n,j,cn,nb,hi⟩

theorem tre_bound (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (bu : tr_band Q e o d u) (bv : tr_band Q e o d v)
    (a1 : ro_positive Q e o a) (b1 : ro_positive Q e o b)
    (xa : IntrinsicSum Q x a y) (ub : IntrinsicSum Q u b v) :
    (¬ ro_less Q e o a b) ∧
      ∃ n t, rc_count Q e o n ∧ am_mul Q e o n b t ∧ ¬ ro_less Q e o t a := by
  obtain ⟨lo,hi⟩ := tre_half w ee xu yv bu bv a1 b1 xa ub
  obtain ⟨r,br⟩ := (an_group w).reversible.total b b
  exact ⟨fun ab => lo _ br (ro_trans w ab ⟨b,b1,br⟩),hi⟩

#print axioms tre_le_trans
#print axioms tre_sum_le
#print axioms tre_mul_le
#print axioms tre_square
#print axioms tre_four
#print axioms tre_factor
#print axioms tre_range
#print axioms tre_ratio
#print axioms tre_half
#print axioms tre_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
