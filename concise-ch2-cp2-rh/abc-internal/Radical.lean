import Multiplicity

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.InternalAbc
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

theorem abc_power_count (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a)
    (ax : rpow_at Q e o a k x) : rc_count Q e o x :=
  ax.2 (fun _ t => rc_count Q e o t)
    (fun _ _ _ te => count_move w (count_one w) (am_rev te))
    (fun _ _ _ _ ih _ mul => count_mul w ha ih mul)

/-- Every power of a positive count is a positive count, uniquely up to
    agreement of rows. This includes the zero exponent. -/
theorem abc_power (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (hk : rc_count Q e o k) :
    ∃ x, rpow_at Q e o a k x ∧ rc_count Q e o x ∧ (¬ SameRow Q x o) ∧
      ∀ y, rpow_at Q e o a k y → SameRow Q x y := by
  obtain ⟨x,_,ax,_⟩ := rpow_total w (cd_axis w ha) hk
  refine ⟨x,ax,abc_power_count w ha ax,?_,fun _ => rpow_unique w ax⟩
  exact ax.2 (fun _ t => ¬ SameRow Q t o)
    (fun _ _ _ te to' => am_one_live w (am_trans (am_rev te) to'))
    (fun _ _ _ _ live _ mul => aq_live w mul na live)

/-- For a+r=b and x+s=y, the gap from ax to by splits as as+ry.
    Both summands are counts. -/
theorem abc_mul_mono (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hy : rc_count Q e o y)
    (ab : Within Q e o a b) (xy : Within Q e o x y)
    (ax : am_mul Q e o a x u) (by' : am_mul Q e o b y v) :
    Within Q e o u v := by
  obtain ⟨r,hr,ar⟩ := ab
  obtain ⟨s,hs,xs⟩ := xy
  obtain ⟨t,_,ay⟩ := cd_mul w ha hy
  obtain ⟨p,hp,as'⟩ := cd_mul w ha hs
  obtain ⟨q,hq,ry⟩ := cd_mul w hr hy
  exact within_trans w (show Within Q e o u t from ⟨p,hp,ag_distrib w xs ax as' ay⟩)
    ⟨q,hq,ad_right w (an_group w) ar ay ry by'⟩

/-- Compare the two power graphs along the same exponent steps. -/
theorem abc_power_mono (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : Within Q e o a b)
    (ax : rpow_at Q e o a k x) (by' : rpow_at Q e o b k y) :
    Within Q e o x y := by
  refine rpow_induct ax (fun j u => ∀ v, rpow_at Q e o b j v → Within Q e o u v)
    ?_ ?_ y by'
  · intro j u jo ue v bv
    have ve := (rpow_zero_iff w (cd_axis w hb) jo).mp bv
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans ue (am_rev ve))⟩
  intro j l u t au ih jl at' v bv
  obtain ⟨s,_,bs,_⟩ := rpow_total w (cd_axis w hb) (rpow_count au)
  exact abc_mul_mono w ha (abc_power_count w hb bs) ab (ih s bs) at' ((rpow_step w bs jl).mp bv)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The intersection of all proper immediate images containing n.
    Restrict the ambient rows to counts, including for an empty family. -/
def AbcRadical (Q : X → X → Prop) (e o n r : X) : Prop :=
  rc_count Q e o r ∧ ∀ t, rc_count Q e o t →
    (CountDvd Q e o r t ↔ ∀ p, rc_count Q e o p → (¬ SameRow Q p o) →
      CountCover Q e o p → CountDvd Q e o p n → CountDvd Q e o p t)

/-- An independent measurement. Each prime is counted just once
    when its image contains n. -/
def AbcIndicator (Q : X → X → Prop) (e o n r : X) : Prop :=
  rc_count Q e o r ∧ (¬ SameRow Q r o) ∧ ∀ p, CountPrime Q e o p →
    (CountDvd Q e o p n → CountMultiplicity Q e o p r e) ∧
    ((¬ CountDvd Q e o p n) → CountMultiplicity Q e o p r o)

theorem abc_prime_equal (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hq : CountPrime Q e o q) (dp : CountDvd Q e o q p) : SameRow Q p q := by
  obtain ⟨a,ha,qa⟩ := dp
  have ae := (hp.2.2.2 q a hq.1 ha qa).resolve_left hq.2.2.1
  exact am_congr w qa (am_one_right w (cd_axis w hq.1)) am_refl ae

theorem abc_indicator_exists (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    ∃ r, AbcIndicator Q e o n r := by
  refine count_prime_induction w hn nn (fun a => ∃ r, AbcIndicator Q e o a r) ?_ ?_
  · intro a ae
    refine ⟨e,count_one w,am_one_live w,?_⟩
    intro p hp
    refine ⟨?_,fun _ => tally_start am_refl am_refl⟩
    rintro ⟨k,hk,pk⟩
    exact (hp.2.2.1 (factor_one w hp.1 hk (am_move w pk am_refl am_refl ae)).1).elim
  rintro p a b hp ha _ ⟨r,hr,nr,old⟩ pa
  have ab : CountDvd Q e o a b := ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩
  rcases cd_decide w hp.1 ha with seen|fresh
  · refine ⟨r,hr,nr,?_⟩
    intro q hq
    refine ⟨fun hit => (old q hq).1 ?_,fun miss => (old q hq).2
      (fun qa => miss (cd_trans w qa ab))⟩
    rcases count_euclid w hq hp.1 ha pa hit with qp|qa
    · exact cd_trans w qp seen
    exact qa
  obtain ⟨s,hs,pr⟩ := cd_mul w hp.1 hr
  refine ⟨s,hs,aq_live w pr hp.2.1 nr,?_⟩
  intro q hq
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  rcases hs_row_cases w p q with pq|different
  · have miss : ¬ CountDvd Q e o q a := fun h => fresh (cd_move w h (am_rev pq) am_refl)
    have hit : PrimeHit Q e o q p e := .inl ⟨pq,am_refl⟩
    exact ⟨fun _ => tally_push w hp hit ((old q hq).2 miss) pr (zero e).1,
      fun no => (no ⟨a,ha,am_move w pa pq am_refl am_refl⟩).elim⟩
  have hit : PrimeHit Q e o q p o := .inr ⟨different,am_refl⟩
  refine ⟨?_,fun no => tally_push w hp hit ((old q hq).2
    (fun qa => no (cd_trans w qa ab))) pr (zero o).2⟩
  intro qb
  have qa := (count_euclid w hq hp.1 ha pa qb).resolve_left
    (fun qp => different (abc_prime_equal w hp hq qp))
  exact tally_push w hp hit ((old q hq).1 qa) pr (zero e).2

theorem abc_indicator_radical (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hit : AbcIndicator Q e o n r) :
    AbcRadical Q e o n r := by
  refine ⟨hit.1,?_⟩
  intro t ht
  constructor
  · intro rt p hp np cover pn
    have prime := (count_image_prime w hp np).mpr cover
    exact cd_trans w ((multiplicity_support w prime
      ((hit.2.2 p prime).1 pn)).mpr (am_one_live w)) rt
  intro all
  rcases hs_row_cases w t o with to'|nt
  · exact cd_zero w hit.1 to'
  refine (multiplicity_order w hit.1 hit.2.1 ht nt).mpr ?_
  intro p j k hp tj tk
  have hk := tally_output w (hit_weight w p) tk
  rcases cd_decide w hp.1 hn with pn|no
  · have je := tally_unique w (hit_weight w p) tj ((hit.2.2 p hp).1 pn)
    have nk := (multiplicity_support w hp tk).mp
      (all p hp.1 hp.2.1 ((count_image_prime w hp.1 hp.2.1).mp hp) pn)
    obtain ⟨a,ha,ak⟩ := (rc_cases hk).resolve_left nk
    exact ⟨a,ha,(ag_rows w je am_refl am_refl).mpr (an_swap w ak)⟩
  have jo := tally_unique w (hit_weight w p) tj ((hit.2.2 p hp).2 no)
  exact ⟨k,hk,(ag_rows w jo am_refl am_refl).mpr
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) k).1⟩

theorem abc_radical_unique (w : rw_marked Q e o f M D P)
    (left : AbcRadical Q e o n r) (right : AbcRadical Q e o m s)
    (nm : SameRow Q n m) : SameRow Q r s := by
  apply cd_antisymm w
  · exact (left.2 s right.1).mpr (fun p hp np cover pn =>
      (right.2 s right.1).mp (cd_self w right.1) p hp np cover (cd_move w pn am_refl nm))
  exact (right.2 r left.1).mpr (fun p hp np cover pm =>
    (left.2 r left.1).mp (cd_self w left.1) p hp np cover (cd_move w pm am_refl (am_rev nm)))

theorem abc_radical_exists (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    ∃ r, AbcRadical Q e o n r := by
  obtain ⟨r,h⟩ := abc_indicator_exists w hn nn
  exact ⟨r,abc_indicator_radical w hn h⟩

theorem abc_radical_iff (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    AbcRadical Q e o n r ↔ AbcIndicator Q e o n r := by
  refine ⟨?_,abc_indicator_radical w hn⟩
  intro rad
  obtain ⟨s,hs⟩ := abc_indicator_exists w hn nn
  have sr := abc_radical_unique w (abc_indicator_radical w hn hs) rad am_refl
  exact ⟨rad.1,fun ro => hs.2.1 (am_trans sr ro),fun p hp =>
    ⟨fun pn => tally_move w ((hs.2.2 p hp).1 pn) sr am_refl,
      fun no => tally_move w ((hs.2.2 p hp).2 no) sr am_refl⟩⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Multiplicity restriction to be tested, kept out of the abc statement. -/
def AbcCap (Q : X → X → Prop) (e o n k : X) : Prop :=
  ∀ p j, CountPrime Q e o p → CountMultiplicity Q e o p n j → Within Q e o j k

/-- A prime present in the input occurs k times in the kth power
    of its radical. This follows by adding the same indicator at each step. -/
theorem abc_radical_power (w : rw_marked Q e o f M D P)
    (hr : AbcIndicator Q e o n r) (hp : CountPrime Q e o p)
    (pn : CountDvd Q e o p n) (rk : rpow_at Q e o r k x) :
    CountMultiplicity Q e o p x k := by
  refine rk.2 (fun j b => CountMultiplicity Q e o p b j) (fun _ _ jo be => tally_start be jo) ?_
  intro j l a b prev jl ra
  exact tally_product w ((hr.2.2 p hp).1 pn) prev ra (an_swap w jl)

theorem abc_cap_iff (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (rad : AbcRadical Q e o n r) (rk : rpow_at Q e o r k x) :
    AbcCap Q e o n k ↔ CountDvd Q e o n x := by
  have hr := (abc_radical_iff w hn nn).mp rad
  have hk := rpow_count rk
  obtain ⟨z,_,_,nz,uniq⟩ := abc_power w hr.1 hr.2.1 hk
  have nx : ¬ SameRow Q x o := fun xo => nz (am_trans (uniq _ rk) xo)
  have zero : ∀ a b, SameRow Q a o → rc_count Q e o b → Within Q e o a b :=
    fun a b ao hb => ⟨b,hb,an_swap w ((rc_add_zero w ao).mpr am_refl)⟩
  constructor
  · intro cap
    refine (multiplicity_order w hn nn (abc_power_count w hr.1 rk) nx).mpr ?_
    intro p j m hp tj tm
    rcases hs_row_cases w j o with jo|nj
    · exact zero j m jo (tally_output w (hit_weight w p) tm)
    have tk := abc_radical_power w hr hp ((multiplicity_support w hp tj).mpr nj) rk
    have km := tally_unique w (hit_weight w p) tk tm
    obtain ⟨d,hd,jd⟩ := cap p j hp tj
    exact ⟨d,hd,(ag_rows w am_refl am_refl km).mp jd⟩
  intro div p j hp tj
  rcases hs_row_cases w j o with jo|nj
  · exact zero j k jo hk
  exact multiplicity_forward w div p j k hp tj
    (abc_radical_power w hr hp ((multiplicity_support w hp tj).mpr nj) rk)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- One additive triple and the generator of the joint intersection.
    The unit, origin and contact relation are shared by all three legs. -/
def AbcPoint (Q : X → X → Prop) (e o a b c n r : X) : Prop :=
  rc_count Q e o a ∧ rc_count Q e o b ∧ (¬ SameRow Q a o) ∧ (¬ SameRow Q b o) ∧
  CountCoprime Q e o a b ∧ IntrinsicSum Q a b c ∧
  (∃ t, am_mul Q e o a b t ∧ am_mul Q e o t c n) ∧ AbcRadical Q e o n r

/-- Every positive coprime pair is tested. -/
theorem abc_point_exists (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) (cop : CountCoprime Q e o a b) :
    ∃ c n r, AbcPoint Q e o a b c n r := by
  obtain ⟨c,sum⟩ := (an_group w).reversible.toProbeSum.total a b
  have nc := fun co => na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
    ((ag_rows w am_refl am_refl co).mp sum)).1
  obtain ⟨t,ht,ab⟩ := cd_mul w ha hb
  obtain ⟨n,hn,tc⟩ := cd_mul w ht (count_add w ha hb sum)
  obtain ⟨r,rad⟩ := abc_radical_exists w hn (aq_live w tc (aq_live w ab na nb) nc)
  exact ⟨c,n,r,ha,hb,na,nb,cop,sum,⟨t,ab,tc⟩,rad⟩

theorem abc_positive (w : rw_marked Q e o f M D P) (point : AbcPoint Q e o a b c n r) :
    rc_count Q e o c ∧ (¬ SameRow Q c o) ∧ rc_count Q e o n ∧ (¬ SameRow Q n o) ∧
    AbcIndicator Q e o n r := by
  obtain ⟨ha,hb,na,nb,_,sum,⟨t,ab,tc⟩,rad⟩ := point
  have hc := count_add w ha hb sum
  have nc : ¬ SameRow Q c o := fun co => na
    (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
      ((ag_rows w am_refl am_refl co).mp sum)).1
  have hn := count_mul w (count_mul w ha hb ab) hc tc
  have nn := aq_live w tc (aq_live w ab na nb) nc
  exact ⟨hc,nc,hn,nn,(abc_radical_iff w hn nn).mp rad⟩

theorem abc_point_unique (w : rw_marked Q e o f M D P)
    (left : AbcPoint Q e o a b c n r) (right : AbcPoint Q e o x y d m s)
    (ax : SameRow Q a x) (by' : SameRow Q b y) :
    SameRow Q c d ∧ SameRow Q n m ∧ SameRow Q r s := by
  obtain ⟨_,_,_,_,_,sum,⟨t,ab,tc⟩,rad⟩ := left
  obtain ⟨_,_,_,_,_,sum',⟨u,xy,ud⟩,rad'⟩ := right
  have cd := (an_group w).single ((ag_rows w ax by' am_refl).mp sum) sum'
  have nm := am_congr w tc ud (am_congr w ab xy ax by') cd
  exact ⟨cd,nm,abc_radical_unique w rad rad' nm⟩

/-- The three output rows are the two powers and the scaled second power. -/
def AbcReading (Q : X → X → Prop) (e o c r k d x y z : X) : Prop :=
  rpow_at Q e o c k x ∧ (∃ l, IntrinsicSum Q k e l ∧ rpow_at Q e o r l y) ∧ am_mul Q e o d y z

theorem abc_reading_exists (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hk : rc_count Q e o k)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ x y z, AbcReading Q e o c r k d x y z ∧ rc_count Q e o x ∧ rc_count Q e o y ∧
      rc_count Q e o z ∧ (¬ SameRow Q x o) ∧ (¬ SameRow Q y o) ∧ (¬ SameRow Q z o) ∧
      ∀ i j h, AbcReading Q e o c r k d i j h → SameRow Q x i ∧ SameRow Q y j ∧ SameRow Q z h := by
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨x,ck,hx,nx,sx⟩ := abc_power w hc nc hk
  obtain ⟨y,rl,hy,ny,_⟩ := abc_power w hr nr (rc_succ hk kl)
  obtain ⟨z,hz,dy⟩ := cd_mul w hd hy
  refine ⟨x,y,z,⟨ck,⟨l,kl,rl⟩,dy⟩,hx,hy,hz,nx,ny,aq_live w dy nd ny,?_⟩
  rintro i j h ⟨ci,⟨m,km,rj⟩,dj⟩
  have yj := rpow_congr w rl rj am_refl ((an_group w).single kl km)
  exact ⟨sx _ ci,yj,am_congr w dy dj am_refl yj⟩

/-- The multiplier precedes the triple. No multiplicity restriction. -/
def AbcUniform (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ d, rc_count Q e o d ∧ (¬ SameRow Q d o) ∧
      ∀ a b c n r x y z, AbcPoint Q e o a b c n r →
        AbcReading Q e o c r k d x y z → Within Q e o x z

/-- Test whether the exceptional heights are bounded, for each exponent. -/
def AbcTail (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      ∀ a b c n r l x y, AbcPoint Q e o a b c n r → IntrinsicSum Q k e l →
        rpow_at Q e o c k x → rpow_at Q e o r l y → Smaller Q e o y x → Within Q e o c h

end

#print axioms abc_power_count
#print axioms abc_power
#print axioms abc_mul_mono
#print axioms abc_power_mono
#print axioms AbcRadical
#print axioms AbcIndicator
#print axioms abc_prime_equal
#print axioms abc_indicator_exists
#print axioms abc_indicator_radical
#print axioms abc_radical_unique
#print axioms abc_radical_exists
#print axioms abc_radical_iff
#print axioms AbcCap
#print axioms abc_radical_power
#print axioms abc_cap_iff
#print axioms AbcPoint
#print axioms abc_point_exists
#print axioms abc_positive
#print axioms abc_point_unique
#print axioms AbcReading
#print axioms abc_reading_exists
#print axioms AbcUniform
#print axioms AbcTail

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.InternalAbc
