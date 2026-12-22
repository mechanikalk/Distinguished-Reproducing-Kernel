import AbcTriLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j m n r s x y z C X' : X}

/-- For odd a < b the common divisor two of the sum and the gap
    gives the half gap x and the half sum y. Their gap is a. -/
theorem abc_mirror_odd (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d)
    (oa : ¬ CountDvd Q e o d a) (ob : ¬ CountDvd Q e o d b)
    (lt : Smaller Q e o a b) :
    ∃ x y m s, AbcPoint Q e o x a y m s ∧ IntrinsicSum Q x y b ∧
      am_mul Q e o d y c ∧ (∃ h, am_mul Q e o d x h ∧ IntrinsicSum Q a h b) := by
  have pd := abc_leg_two_prime w two
  have ha := point.1
  have hb := point.2.1
  have sum := point.2.2.2.2.2.1
  obtain ⟨t,ab,tc⟩ := point.2.2.2.2.2.2.1
  have dc := (count_euclid w pd (count_mul w ha hb ab) (count_add w ha hb sum)
    tc (abc_two_hits w point two)).resolve_left
      (fun dt => (count_euclid w pd ha hb ab dt).elim oa ob)
  obtain ⟨h,hh,nh,ah⟩ := lt
  obtain ⟨u,_,da⟩ := cd_mul w pd.1 ha
  have hu := az_rotate w (an_swap w ah) ((ri_double w two).mp da) (an_swap w sum)
  obtain ⟨x,hx,dx⟩ := cd_diff w pd.1 hh ⟨a,ha,da⟩ dc (an_swap w hu)
  have nx : ¬ SameRow Q x o := fun xo => nh ((am_zero w dx).mpr (.inr xo))
  have cop : CountCoprime Q e o x a := by
    intro g hg gx ga
    have gh := cd_trans w gx ⟨d,pd.1,aq_comm w dx (cd_axis w hx)⟩
    exact point.2.2.2.2.1 g hg ga (cd_add w ga gh ah)
  obtain ⟨y,m,s,half⟩ := abc_point_exists w hx ha nx point.2.2.1 cop
  have xa := half.2.2.2.2.2.1
  have xy := az_rotate w ((ri_double w two).mp dx) xa (an_swap w ah)
  have yy := az_rotate w (an_swap w xy) xa (an_swap w sum)
  exact ⟨x,y,m,s,half,xy,(ri_double w two).mpr yy,h,dx,ah⟩

/-- The exact gap from cx to z is a squared. For the upper bound
    insert yb between the sum of squares and the square of c. -/
theorem abc_mirror_odd_size (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d)
    (half : AbcPoint Q e o x a y m s) (xy : IntrinsicSum Q x y b)
    (dy : am_mul Q e o d y c) (xx : am_mul Q e o x x i) (yy : am_mul Q e o y y j)
    (ij : IntrinsicSum Q i j z) (cc : am_mul Q e o c c C) (cx : am_mul Q e o c x X') :
    Smaller Q e o X' z ∧ Within Q e o z C ∧ Within Q e o y z := by
  have ha := point.1
  have hc := (abc_positive w point).1
  have hx := half.1
  have hy := (abc_positive w half).1
  have xa := half.2.2.2.2.2.1
  have dbl := (ri_double w two).mp dy
  obtain ⟨t,_,xt⟩ := cd_mul w hx hy
  obtain ⟨u,hu,xu⟩ := cd_mul w hx ha
  obtain ⟨v,_,av⟩ := cd_mul w ha hy
  obtain ⟨A,hA,aa⟩ := cd_mul w ha ha
  have iu := ag_distrib w xa xx xu xt
  have uA := ad_right w (an_group w) xa xu aa (aq_comm w av (cd_axis w hy))
  have tv := ad_right w (an_group w) xa xt av yy
  have yx := aq_comm w xt (cd_axis w hy)
  have tt := ad_right w (an_group w) dbl yx yx cx
  obtain ⟨p,tA⟩ := (an_group w).reversible.toProbeSum.total t A
  have iv := az_rotate w iu uA tA
  have tp := az_rotate w tv (an_swap w iv) (an_swap w ij)
  have AX := az_rotate w (an_swap w tA) tt (an_swap w tp)
  obtain ⟨B,_,yb⟩ := cd_mul w hy point.2.1
  have tj := ag_distrib w xy yx yy yb
  have uz := az_rotate w (an_swap w iu) ij tj
  have yc : Within Q e o y c := ⟨y,hy,dbl⟩
  have bc : Within Q e o b c := ⟨a,ha,an_swap w point.2.2.2.2.2.1⟩
  have zB : Within Q e o z B := ⟨u,hu,an_swap w uz⟩
  exact ⟨⟨A,hA,aq_live w aa point.2.2.1 point.2.2.1,an_swap w AX⟩,
    within_trans w zB (abc_mul_mono w hy hc yc bc yb cc),
    within_trans w (count_square_bound w hy yy) ⟨i,count_mul w hx hx xx,an_swap w ij⟩⟩

#print axioms abc_mirror_odd
#print axioms abc_mirror_odd_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
