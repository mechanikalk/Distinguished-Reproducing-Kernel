import BTAction
import BTRoot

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

/-- Off the fixed column every hit is in a triple. The fixed column
    contributes two hits or none. Include the unit for infinity. -/
theorem bt_tally (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n) (spin : BTSpin Q e o p h)
    (hd : rc_count Q e o d) (pd : ¬ CountDvd Q e o p d)
    (cube : hs_cube Q e o d c) (total : BQCount Q e o p c N) :
    (CountDvd Q e o q N ∧ BTRoot Q e o p d) ∨
    (∃ b, CountDvd Q e o q b ∧ IntrinsicSum Q b e N ∧ ¬ BTRoot Q e o p d) := by
  obtain ⟨m,a,s,pp,read,ae⟩ := total
  obtain ⟨r,dd,dr⟩ := id cube
  have hr := count_mul w hd hd dd
  have hc := count_mul w hd hr dr
  have pc := fun h => pd ((count_euclid w hp hd hr dr h).elim
    (fun k => k) (bhc_square w hp hd dd).mp)
  have grid := bq_grid w hp.1 hp.2.1 pp
  have test : ∀ t, BQSeen Q e o (BQHit Q e o p c) m t →
      BTZero Q e o p t ∨ ¬ BTZero Q e o p t := by
    rintro t ⟨_,_,_,x,y,cell,_⟩
    rcases hs_row_cases w x o with xo|nx
    · exact .inl ⟨x,y,cell,xo⟩
    refine .inr ?_
    rintro ⟨_,_,other,bo⟩
    exact nx (am_trans (bq_cell_unique w hp.1 cell other am_refl).1 bo)
  obtain ⟨j,_,b,_,onZero,off,jb⟩ := bqp_partition w test read
  have qb := bt_off w two en hp spin hc grid off
  have root := bt_root w hp hd pd cube
  rcases bt_zero w two hp pn hc pc pp onZero with ⟨jo,none⟩|⟨jn,some'⟩
  · have ba := (rc_add_zero w jo).mp (an_swap w jb)
    exact .inr ⟨b,qb,(ag_rows w ba am_refl am_refl).mpr ae,fun r => none (root.mpr r)⟩
  have bn := (ag_rows w am_refl jn am_refl).mp (an_swap w jb)
  have bq := az_rotate w bn (an_swap w en) ae
  exact .inl ⟨cd_add w qb (cd_self w (rc_succ (rc_succ (count_one w) two) (an_swap w en))) bq,
    root.mp some'⟩

theorem bt_decide (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n) (spin : BTSpin Q e o p h)
    (hd : rc_count Q e o d) (pd : ¬ CountDvd Q e o p d)
    (cube : hs_cube Q e o d c) (total : BQCount Q e o p c N) :
    CountDvd Q e o q N ↔ BTRoot Q e o p d := by
  have prime := count_prime_three w two (an_swap w en)
  rcases bt_tally w two en hp pn spin hd pd cube total with ⟨hit,root⟩|⟨_,qb,be,no⟩
  · exact ⟨fun _ => root,fun _ => hit⟩
  refine ⟨fun yes => ?_,fun root => (no root).elim⟩
  obtain ⟨k,hk,qk⟩ := cd_diff w prime.1 (count_one w) qb yes be
  exact (prime.2.2.1 (factor_one w prime.1 hk qk).1).elim

#print axioms bt_tally
#print axioms bt_decide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
