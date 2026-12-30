import BNReturn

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- The first observation retains the starting abscissa as well
    as the squared slope and difference of ordinates. -/
def BWFirst (Q : X → X → Prop) (e o n c u x U V B : X) : Prop :=
  ∃ a b Y r s m, am_mul Q e o u a x ∧ BYChord Q e o n c u a U r m ∧
    BYChord Q e o n c u b Y s m ∧ ¬ SameRow Q a b ∧
    am_mul Q e o m m V ∧ IntrinsicSum Q Y B U

theorem bw_start (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j N)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u)
    (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n d)
    (pt : BJPoint Q e o c x U) (xr : IntrinsicSum Q x d R)
    (nr : ¬ SameRow Q R o) :
    ∃ V B, BWFirst Q e o n c u x U V B := by
  obtain ⟨a,r,_,ua,ar,ur,_,all⟩ := by_coord (c:=c) w hu nu un pt.1 xr
  obtain ⟨m,mr⟩ := ap_divide w (am_closed w ur
    (an_sum_axis w (zr_axis w (bp_div w hu pt.1 nu ua)) (ad_axis w nn)
      ar)) (zr_axis w pt.2.1) nr
  have left := (all U m).mpr ⟨pt,nr,mr⟩
  obtain ⟨b,Y,s,V,_,right,ne,_,mm,_⟩ := by_turn w kc lc hi hp pn two en nn qj cube hu nu un left
  obtain ⟨B,yb⟩ := (an_group w).reversible.onto Y U
  exact ⟨V,B,a,b,Y,r,s,m,ua,left,right,ne,mm,yb⟩

/-- Keep the actual input distance in the two-root calculation.
    The second root and intercept are read from this very pair. -/
theorem bw_track (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j N) (qq : IntrinsicSum Q q q l)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u)
    (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n d)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (xr : IntrinsicSum Q x d R) (first : BWFirst Q e o n c u x U V B) :
    ¬ SameRow Q V o ∧ BZDual Q e o A J V B ∧
    ∃ m S H b, am_mul Q e o R S J ∧ IntrinsicSum Q R S H ∧
      IntrinsicSum Q V A H ∧ am_mul Q e o m m V ∧ am_mul Q e o m R U ∧
      IntrinsicSum Q S b R ∧ am_mul Q e o m b B ∧
      ∃ z Y, BJPoint Q e o c z Y ∧ IntrinsicSum Q z d S := by
  obtain ⟨a,y,Y,r,t,m,ua,left,right,ne,mm,yb⟩ := first
  have pair : BZPair Q e o n c u V B := ⟨m,a,y,U,Y,r,t,left,right,ne,mm,yb⟩
  obtain ⟨nv,lift⟩ := bz_forward w kc lc hi hp pn two en nn qj qq cube hu nu un qd Ad pair
  have hn := zr_whole w (.inl (rc_succ (count_one w) two))
  have hd := zr_mul w hu hn un
  have ha := zr_mul w (zr_add w (zr_whole w (.inl (count_one w))) hn en) hd qd
  obtain ⟨ra,ar,nr,_,P',_,_,up,mp⟩ := id left
  obtain ⟨ry,yt,_,z,S,uy,pt,ut,mt⟩ := id right
  have grp := an_group w
  have eq := grp.single (ag_distrib w ar ua un up) xr
  have mr := am_move w mp am_refl eq am_refl
  have ur := am_move w up am_refl am_refl eq
  obtain ⟨v,uv⟩ := by_div w (zr_axis w hu) nu V
  have hV := ((bz_lift w two ha nv).mp lift).1
  have axis := zr_axis w (bp_div w hu hV.1 nu uv)
  obtain ⟨T,read,_⟩ := bp_read w kc lc hi hp pn two en ra
  obtain ⟨G,other,_⟩ := bp_read w kc lc hi hp pn two en ry
  have rv := by_slope w kc lc hi hp pn two en cube hu nu un left mm uv read
  have tv := by_slope w kc lc hi hp pn two en cube hu nu un right mm uv other
  have rt := bz_product w kc lc hi hp pn two en nn qj ra ry ar yt ne axis read other rv tv
  obtain ⟨s,rs⟩ := grp.reversible.toProbeSum.total r t
  obtain ⟨H,RS⟩ := grp.reversible.toProbeSum.total R S
  obtain ⟨b,sb⟩ := grp.reversible.onto S R
  obtain ⟨_,mb,_⟩ := am_total w (ad_axis w mm) b
  obtain ⟨ul,sq⟩ := bz_units w two en nn qj qq un qd Ad
  obtain ⟨g,uu,_⟩ := am_total w (zr_axis w hu) u
  obtain ⟨prod,sum⟩ := bz_transfer w nu ul uu (sq g uu) ur ut uv rs RS
  have vl := (bz_trace w kc lc hi hp pn two en nn qj qq ra ar nr axis rv rt rs).mp read
  exact ⟨nv,hV,m,S,H,b,prod.mp rt,RS,sum.mp vl,mm,mr,sb,
    am_move w mb am_refl am_refl (grp.cancel (ag_distrib w sb mt mb mr) yb am_refl),z,Y,pt,
    ag_distrib w yt uy un ut⟩

#print axioms BWFirst
#print axioms bw_start
#print axioms bw_track
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
