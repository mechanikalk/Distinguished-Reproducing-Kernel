import BLjPrime
import BEColumnPair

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
variable {A B h : X}

/-- For three consecutive entries x, y, z the column gives z + px = ay.
    The preceding comparison gives 4px ≤ a²x ≤ 2ay. The gap between
    2px and ay is exactly the gap between ay and 2z. -/
theorem bxq_positive (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (ha : rc_count Q e o a)
    (two : IntrinsicSum Q e e n) (four : IntrinsicSum Q n n q)
    (aa : am_mul Q e o a a b) (qp : am_mul Q e o q p t)
    (large : Within Q e o t b)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (ax : am_mul Q e o a x r) (yy : IntrinsicSum Q y y s) (rs : Within Q e o r s)
    (px : am_mul Q e o p x u) (ay : am_mul Q e o a y v)
    (step : IntrinsicSum Q z u v) :
    rc_count Q e o z ∧ ∃ l, IntrinsicSum Q z z l ∧ Within Q e o v l := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hn := rc_succ (count_one w) two
  have hu := count_mul w hp hx px
  obtain ⟨i,uu⟩ := plus u u
  obtain ⟨j,_,tx⟩ := cd_mul w (count_mul w (count_add w hn hn four) hp qp) hx
  obtain ⟨k,_,bx⟩ := cd_mul w (count_mul w ha ha aa) hx
  obtain ⟨m,_,as'⟩ := cd_mul w ha (count_add w hy hy yy)
  have jk := be_mono w hx large (aq_comm w tx (cd_axis w hx)) (aq_comm w bx (cd_axis w hx))
  have km := be_mono w ha rs (bhc_assoc w aa ax bx) as'
  have ni := bhc_assoc w ((ri_double w two).mpr four)
    ((ri_double w two).mpr uu) (bhc_assoc w qp px tx)
  have nv := (ri_double w two).mpr (ag_distrib w yy ay ay as')
  obtain ⟨d,hd,id'⟩ := be_order w hn (ri_two_live w two) (count_add w hu hu uu)
    (count_mul w ha hy ay) ni nv (within_trans w jk km)
  obtain ⟨c,ud⟩ := plus u d
  have cz := grp.cancel (az_rotate w uu ud id') (an_swap w step) am_refl
  have uz := (ag_rows w am_refl am_refl cz).mp ud
  obtain ⟨l,zz⟩ := plus z z
  exact ⟨count_add w hu hd uz,l,zz,d,hd,defect_assoc w step uz zz⟩

/-- A nonnegative prime entry with square at least four times the
    prime keeps every power nonnegative on the original column. -/
theorem bxq_large (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h)) (hp : CountPrime Q e o p)
    (keep : ¬ CountDvd Q e o p h) (fp : BUCoeff Q e o A B h p a)
    (ha : rc_count Q e o a) (two : IntrinsicSum Q e e n) (four : IntrinsicSum Q n n q)
    (aa : am_mul Q e o a a b) (qp : am_mul Q e o q p t)
    (large : Within Q e o t b) : ¬ BSpRed Q e o (BUCoeff Q e o A B h) p := by
  have data := bu_data w law
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  rintro ⟨k,d,x,pow,_,dx,neg⟩
  suffices all : ∀ x, BUCoeff Q e o A B h d x → rc_count Q e o x ∧
      ∀ m y, am_mul Q e o p d m → BUCoeff Q e o A B h m y →
        rc_count Q e o y ∧ ∃ r s, am_mul Q e o a x r ∧ IntrinsicSum Q y y s ∧
          Within Q e o r s from blj_conflict w (all x dx).1 neg
  refine rpow_induct pow (fun _ d => ∀ x, BUCoeff Q e o A B h d x → rc_count Q e o x ∧
    ∀ m y, am_mul Q e o p d m → BUCoeff Q e o A B h m y →
      rc_count Q e o y ∧ ∃ r s, am_mul Q e o a x r ∧ IntrinsicSum Q y y s ∧
        Within Q e o r s) ?_ ?_
  · intro _ d _ de x dx
    have ex := data.2.2 e d e x (count_one w) (am_one_live w) (am_rev de) one dx
    refine ⟨count_move w (count_one w) ex,?_⟩
    intro m y pm my
    have mp := am_congr w pm (am_one_right w (cd_axis w hp.1)) am_refl de
    have ay := data.2.2 p m a y hp.1 hp.2.1 (am_rev mp) fp my
    have hy := count_move w ha ay
    obtain ⟨s,yy⟩ := (an_group w).reversible.toProbeSum.total y y
    exact ⟨hy,y,s,am_move w (am_one_right w (cd_axis w ha)) am_refl ex ay,yy,
      y,hy,yy⟩
  intro i j d m pd ih _ pm y my
  have hd := bmo_count w hp.1 pd
  obtain ⟨x,dx⟩ := data.1 d hd (bmo_live w hp.2.1 pd)
  obtain ⟨hx,prev⟩ := ih x dx
  obtain ⟨hy,r,s,ax,yy,rs⟩ := prev m y pm my
  refine ⟨hy,?_⟩
  intro l z pl lz
  obtain ⟨u,v,px,ay,step⟩ := be_column_pair w law hp keep fp hd pm pl dx my lz
  obtain ⟨hz,c,zz,vc⟩ :=
    bxq_positive w hp.1 ha two four aa qp large hx hy ax yy rs px ay step
  exact ⟨hz,v,c,ay,zz,vc⟩

#print axioms bxq_positive
#print axioms bxq_large
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
