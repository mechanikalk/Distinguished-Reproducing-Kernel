import UnitGap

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

theorem abc_order (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) :
    Within Q e o a b ∨ Smaller Q e o b a := by
  rcases rc_distance w ha hb with ⟨g,hg,ag|bg⟩
  · exact .inl ⟨g,hg,ag⟩
  rcases hs_row_cases w g o with go|ng
  · exact .inl ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ((rc_add_zero w go).mp bg))⟩
  exact .inr ⟨g,hg,ng,bg⟩

theorem abc_power_live (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (ax : rpow_at Q e o a k x) :
    ¬ SameRow Q x o := by
  obtain ⟨_,_,_,nz,uniq⟩ := abc_power w ha na (rpow_count ax)
  exact fun xo => nz (am_trans (uniq x ax) xo)

/-- Both c and x are larger than their respective competitors.
    Then c times x² exceeds d times y². -/
theorem abc_square_excludes (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (dc : Smaller Q e o d c) (yx : Smaller Q e o y x)
    (xx : am_mul Q e o x x u) (yy : am_mul Q e o y y v)
    (cu : am_mul Q e o c u s) (dv : am_mul Q e o d v t)
    (hy : rc_count Q e o y) (st : Within Q e o s t) : False := by
  obtain ⟨i,hi,_,yi⟩ := yx
  have le : Within Q e o y x := ⟨i,hi,yi⟩
  have vu := abc_mul_mono w hy hx le le yy xx
  have hu := count_mul w hx hx xx
  obtain ⟨z,_,du⟩ := cd_mul w hd hu
  have tz := abc_mul_mono w hd hu (abc_within_self w d) vu dv du
  obtain ⟨j,hj,nj,dj⟩ := dc
  obtain ⟨m,hm,ju⟩ := cd_mul w hj hu
  have zs : Smaller Q e o z s :=
    ⟨m,hm,aq_live w ju nj (aq_live w xx nx nx),ad_right w (an_group w) dj du ju cu⟩
  exact read_no_back w zs (within_trans w st tz)

/-- At exponent k, every exception has height bounded by the
    multiplier for exponent 2k+1. All operations are on count rows. -/
theorem abc_uniform_tail (w : rw_marked Q e o f M D P) (bound : AbcUniform Q e o) :
    AbcTail Q e o := by
  intro k hk _
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,kk⟩ := plus k k
  obtain ⟨j,ij⟩ := plus i e
  obtain ⟨d,hd,nd,all⟩ := bound j (rc_succ (count_add w hk hk kk) ij)
    (roc_live w (count_add w hk hk kk) ij)
  refine ⟨d,hd,nd,?_⟩
  intro a b c n r l x y point kl ck rl yx
  obtain ⟨hc,nc,_,_,hr,_,_⟩ := abc_positive w point
  rcases abc_order w hc hd with cd|dc
  · exact cd
  have hx := abc_power_count w hc ck
  have hy := abc_power_count w hr rl
  obtain ⟨u,hu,xx⟩ := cd_mul w hx hx
  obtain ⟨v,hv,yy⟩ := cd_mul w hy hy
  obtain ⟨s,_,cu⟩ := cd_mul w hc hu
  obtain ⟨t,_,dv⟩ := cd_mul w hd hv
  obtain ⟨m,ll⟩ := plus l l
  have lk := an_swap w ((rc_add_step w kl kk).mpr ij)
  have jm := (rc_add_step w kl lk).mp ll
  have cs := rpow_succ (rpow_add w ck ck kk xx) ij cu
  have rv := rpow_add w rl rl ll yy
  have st := all a b c n r s v t point ⟨cs,⟨m,jm,rv⟩,dv⟩
  exact (abc_square_excludes w hd hx (abc_power_live w hc nc ck) dc yx xx yy cu dv hy st).elim

/-- Conversely, a threshold h for this exponent supplies the
    multiplier h^k, including the heights at or below h. -/
theorem abc_tail_uniform (w : rw_marked Q e o f M D P) (tail : AbcTail Q e o) :
    AbcUniform Q e o := by
  intro k hk nk
  obtain ⟨h,hh,nh,test⟩ := tail k hk nk
  obtain ⟨d,hdp,hd,nd,_⟩ := abc_power w hh nh hk
  refine ⟨d,hd,nd,?_⟩
  rintro a b c n r x y z point ⟨ck,⟨l,kl,rl⟩,dy⟩
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  have hx := abc_power_count w hc ck
  have hy := abc_power_count w hr rl
  have nz := aq_live w dy nd (abc_power_live w hr nr rl)
  rcases abc_order w hx hy with xy|yx
  · exact within_trans w xy (divisor_within w hy nz ⟨d,hd,aq_comm w dy (cd_axis w hy)⟩)
  have ch := test a b c n r l x y point kl ck rl yx
  exact within_trans w (abc_power_mono w hc hh ch ck hdp)
    (divisor_within w hd nz ⟨y,hy,dy⟩)

theorem abc_tail_iff (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcTail Q e o :=
  ⟨abc_uniform_tail w,abc_tail_uniform w⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {T : X → Prop}

/-- Test the unit image and each selected count image at the same
    column of Q. The incident name may depend on the image. -/
def AbcCommonColumn (Q : X → X → Prop) (e o : X) (T : X → Prop) (v : X) : Prop :=
  (∃ u, rc_count Q e o u ∧ Q u v) ∧
    ∀ c, rc_count Q e o c → (¬ SameRow Q c o) → T c →
      ∀ C, AbcImage Q e o c C → ∃ x, C x ∧ Q x v

/-- Pin every hit to the count at the unit image. The paired motion
    and the name of its output may change without changing this row. -/
theorem abc_common_column_read (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (uv : Q u v) :
    AbcCommonColumn Q e o T v ↔
      ∀ c, rc_count Q e o c → (¬ SameRow Q c o) → T c → CountDvd Q e o c u := by
  constructor
  · intro col c hc nc pick
    obtain ⟨C,ic⟩ := abc_image_exists w hc nc
    obtain ⟨x,cx,xv⟩ := col.2 c hc nc pick C ic
    have dvd := (abc_image_read w ic x).mp cx
    have hx := count_image_inside w hc dvd
    have xu := (ac_level w (cd_axis w hx) (cd_axis w hu) uv).mpr xv
    exact cd_move w dvd am_refl xu
  intro all
  exact ⟨⟨u,hu,uv⟩,fun c hc nc pick _ ic =>
    ⟨u,(abc_image_read w ic u).mpr (all c hc nc pick),uv⟩⟩

/-- Every bounded family has a common column, even if its selection
    test has no decision procedure. -/
theorem abc_common_column_prefix (w : rw_marked Q e o f M D P) (T : X → Prop)
    (hh : rc_count Q e o h) :
    ∃ v, AbcCommonColumn Q e o (fun c => T c ∧ Within Q e o c h) v := by
  obtain ⟨u,hu,nu,all⟩ := count_common_multiple w hh
  obtain ⟨v,uv⟩ := (ag_classify w u).resolve_left (fun blank => nu ((am_is_zero w).mp blank))
  exact ⟨v,(abc_common_column_read w hu uv).mpr (fun c hc nc pick => all c hc nc pick.2)⟩

/-- One column meets every selected image exactly when the selected
    heights have a common ceiling. The forward witness is the row
    already incident at the unit image. -/
theorem abc_common_column_iff (w : rw_marked Q e o f M D P) (T : X → Prop) :
    (∃ v, AbcCommonColumn Q e o T v) ↔
      ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
        ∀ c, rc_count Q e o c → (¬ SameRow Q c o) → T c → Within Q e o c h := by
  constructor
  · rintro ⟨v,col⟩
    obtain ⟨u,hu,uv⟩ := col.1
    have nu : ¬ SameRow Q u o := fun uo => (am_is_zero w).mpr uo v uv
    exact ⟨u,hu,nu,fun c hc nc pick =>
      divisor_within w hc nu ((abc_common_column_read w hu uv).mp col c hc nc pick)⟩
  rintro ⟨h,hh,_,all⟩
  obtain ⟨v,col⟩ := abc_common_column_prefix w T hh
  exact ⟨v,col.1,fun c hc nc pick => col.2 c hc nc ⟨pick,all c hc nc pick⟩⟩

/-- Beyond one cutoff every column surviving that prefix must
    survive the full family exactly when a global column exists. -/
theorem abc_common_column_stable (w : rw_marked Q e o f M D P) (T : X → Prop) :
    (∃ v, AbcCommonColumn Q e o T v) ↔
      ∃ h, rc_count Q e o h ∧ ∀ v,
        AbcCommonColumn Q e o (fun c => T c ∧ Within Q e o c h) v → AbcCommonColumn Q e o T v := by
  constructor
  · intro hit
    obtain ⟨h,hh,_,all⟩ := (abc_common_column_iff w T).mp hit
    exact ⟨h,hh,fun _ col => ⟨col.1,fun c hc nc pick =>
      col.2 c hc nc ⟨pick,all c hc nc pick⟩⟩⟩
  rintro ⟨h,hh,keep⟩
  obtain ⟨v,col⟩ := abc_common_column_prefix w T hh
  exact ⟨v,keep v col⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k n p r t u v x y z : X}

/-- Read the partner at the unit and return its input through the
    motion sending the unit to the sum of x and the turn. -/
def AbcColumnMotion (Q : X → X → Prop) (e i x n : X) : Prop :=
  ∃ A B z t v, IntrinsicSum Q x i z ∧ pmv_pair Q A B ∧ A e z ∧ B t e ∧
    A t v ∧ SameRow Q v n

/-- Every quarter-turn gives an output. Its gap from the unit is the
    same square for all choices, including all names of the output. -/
theorem abc_column_motion (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) :
    (∃ n, AbcColumnMotion Q e i x n) ∧
      ∀ p, AbcColumnMotion Q e i x p ↔ IntrinsicSum Q a e p := by
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have norm : ∀ z, IntrinsicSum Q x i z → NormAt Q e o z n :=
    fun _ xi => (norm_squares w hi (.inl hx) (.inl (count_one w))
      (am_one_right w (turn_axis w hi)) xi xx am_one_left ae).1
  obtain ⟨z,xi⟩ := (an_group w).reversible.toProbeSum.total x i
  have zn := norm z xi
  have nz : ¬ SameRow Q z o := fun zo =>
    roc_live w (count_mul w hx hx xx) ae ((norm_zero w zn).mpr zo)
  obtain ⟨t,zt,_⟩ := id zn
  obtain ⟨A,B,pair,ez,te⟩ := zt.resolve_left (fun both => nz both.1)
  obtain ⟨v,tv⟩ := pair.1.1 t
  have read : ∀ u p, IntrinsicSum Q x i u → NormAt Q e o u p → SameRow Q n p :=
    fun _ _ xu up => norm_unique w (norm _ xu) up
  have nv := read z v xi ⟨t,.inr ⟨A,B,pair,ez,te⟩,am_of (am_exact w pair) ez tv⟩
  refine ⟨⟨v,A,B,z,t,v,xi,pair,ez,te,tv,am_refl⟩,?_⟩
  intro p
  constructor
  · rintro ⟨F,G,y,s,u,xy,fg,ey,se,su,up⟩
    have nu := read y u xy ⟨s,.inr ⟨F,G,fg,ey,se⟩,am_of (am_exact w fg) ey su⟩
    exact (ag_rows w am_refl am_refl (am_trans nu up)).mp ae
  intro ap
  exact ⟨A,B,z,t,v,xi,pair,ez,te,tv,am_trans (am_rev nv) ((an_group w).single ae ap)⟩

end

#print axioms abc_order
#print axioms abc_power_live
#print axioms abc_square_excludes
#print axioms abc_uniform_tail
#print axioms abc_tail_uniform
#print axioms abc_tail_iff
#print axioms AbcCommonColumn
#print axioms abc_common_column_read
#print axioms abc_common_column_prefix
#print axioms abc_common_column_iff
#print axioms abc_common_column_stable
#print axioms AbcColumnMotion
#print axioms abc_column_motion

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.InternalAbc
