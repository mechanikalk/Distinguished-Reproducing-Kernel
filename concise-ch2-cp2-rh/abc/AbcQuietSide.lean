import AbcCommonLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c k l s u v z Y : X}

/-- The height and the pair of summands have complementary radical
    factors. If both exceeded s, their product would already meet the
    power threshold. Either side alone determines the height. -/
theorem abc_quiet_side (w : rw_marked Q e o f M D P)
    (kl : IntrinsicSum Q k e l) (pick : AbcEarlyHeight Q e o k c)
    (cY : Within Q e o c Y) (hY : rc_count Q e o Y) (hs : rc_count Q e o s)
    (ss : am_mul Q e o s s z) (zl : rpow_at Q e o z l u)
    (Yk : rpow_at Q e o Y k v) (vu : Within Q e o v u) :
    ∃ a, rc_count Q e o a ∧ (¬ SameRow Q a o) ∧ Within Q e o a s ∧
      (AbcSmooth Q e o a c ∨
        ∃ i j, AbcSmooth Q e o a i ∧ AbcSmooth Q e o a j ∧ IntrinsicSum Q i j c) := by
  obtain ⟨i,j,n,r,L,x,y,point,kL,ck,rL,yx⟩ := (abc_common_height w).mp pick
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨A,ia⟩ := abc_radical_exists w point.1 point.2.2.1
  obtain ⟨B,jb⟩ := abc_radical_exists w point.2.1 point.2.2.2.1
  obtain ⟨C,cc⟩ := abc_radical_exists w hc nc
  obtain ⟨T,AB,TC⟩ := abc_split_radical w point ia jb cc
  have hT := count_mul w ia.1 jb.1 AB
  have cover {a b p : X} (rad : AbcRadical Q e o a b) (hp : CountPrime Q e o p)
      (pa : CountDvd Q e o p a) : CountDvd Q e o p b :=
    (rad.2 b rad.1).mp (cd_self w rad.1) p hp.1 hp.2.1
      ((count_image_prime w hp.1 hp.2.1).mp hp) pa
  rcases abc_order w cc.1 hs with Cs|⟨g,hg,_,sg⟩
  · exact ⟨C,cc.1,fun co => nr ((am_zero w TC).mpr (.inr co)),Cs,
      .inl ⟨hc,nc,fun _ hp pc => cover cc hp pc⟩⟩
  rcases abc_order w hT hs with Ts|⟨h,hh,_,sh⟩
  · have AT : CountDvd Q e o A T := ⟨B,jb.1,AB⟩
    have BT : CountDvd Q e o B T := ⟨A,ia.1,aq_comm w AB (cd_axis w jb.1)⟩
    exact ⟨T,hT,fun t => nr ((am_zero w TC).mpr (.inl t)),Ts,.inr ⟨i,j,
      ⟨point.1,point.2.2.1,fun _ hp pi => cd_trans w (cover ia hp pi) AT⟩,
      ⟨point.2.1,point.2.2.2.1,fun _ hp pj => cd_trans w (cover jb hp pj) BT⟩,
      point.2.2.2.2.2.1⟩⟩
  have zr := abc_mul_mono w hs cc.1 ⟨h,hh,sh⟩ ⟨g,hg,sg⟩ ss TC
  have rl := rpow_move w rL am_refl ((an_group w).single kL kl) am_refl
  have uy := abc_power_mono w (count_mul w hs hs ss) hr zr zl rl
  have xv := abc_power_mono w hc hY cY ck Yk
  exact (read_no_back w yx (within_trans w xv (within_trans w vu uy))).elim

#print axioms abc_quiet_side
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
