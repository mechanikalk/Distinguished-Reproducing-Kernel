import OddSwap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {g h U H V G A B C D I J K L R T W Y Z : X}

/-- Both transported columns for both four-step orders. -/
def FourReadings (Q : X → X → Prop) (e o z a b c d U H V G A B C D : X) : Prop :=
  ∃ x j, NormStep Q e o z a e e x j ∧ NormStep Q e o z a o e e e ∧
    SwapLeg Q e o z b c d x j U H A B ∧ SwapLeg Q e o z b c d e e V G C D

/-- Append the same mark to both histories. -/
def PairAdvance (Q : X → X → Prop) (e o z n U H V G A B C D I J K L R T W Y : X) : Prop :=
  NormStep Q e o z n U H I J ∧ NormStep Q e o z n V G K L ∧
  NormStep Q e o z n A B R T ∧ NormStep Q e o z n C D W Y

/-- This definition refers only to the original columns. Start at length
    five and close under adding two copies of n at a time. -/
def OddReadings (Q : X → X → Prop) (e o z a b c d n U H V G A B C D : X) : Prop :=
  ∀ F : X → X → X → X → X → X → X → X → Prop,
    (∀ u h v g p q r s i j k l t x y m, FourReadings Q e o z a b c d u h v g p q r s →
      PairAdvance Q e o z n u h v g p q r s i j k l t x y m → F i j k l t x y m) →
    (∀ u h v g p q r s i j k l t x y m I J K L R T W Y, F u h v g p q r s →
      PairAdvance Q e o z n u h v g p q r s i j k l t x y m →
      PairAdvance Q e o z n i j k l t x y m I J K L R T W Y → F I J K L R T W Y) →
    F U H V G A B C D

def EveryOddTrace (Q : X → X → Prop) (e o z a b c d n : X) : Prop :=
  ∀ U H V G A B C D t r, OddReadings Q e o z a b c d n U H V G A B C D →
    Diagonal Q U V G t → Diagonal Q A C D r → SameRow Q t r

theorem odd_advance (w : rw_marked Q e o f M D₀ P)
    (rz : Aligned Q e z) (rn : Aligned Q e n) (U H V G A B C D : X) :
    ∃ I J K L R T W Y, PairAdvance Q e o z n U H V G A B C D I J K L R T W Y := by
  obtain ⟨_,_,one⟩ := norm_step_total w rz rn U H
  obtain ⟨_,_,two⟩ := norm_step_total w rz rn V G
  obtain ⟨_,_,three⟩ := norm_step_total w rz rn A B
  obtain ⟨_,_,four⟩ := norm_step_total w rz rn C D
  exact ⟨_,_,_,_,_,_,_,_,one,two,three,four⟩

theorem odd_transport (w : rw_marked Q e o f M D₀ P)
    (move : PairAdvance Q e o z n U H V G A B C D I J K L R T W Y)
    (du : IntrinsicSum Q A u U) (dh : IntrinsicSum Q B h H)
    (dv : IntrinsicSum Q C v V) (dg : IntrinsicSum Q D g G) :
    ∃ x j y k, NormStep Q e o z n u h x j ∧ NormStep Q e o z n v g y k ∧
      IntrinsicSum Q R x I ∧ IntrinsicSum Q T j J ∧ IntrinsicSum Q W y K ∧ IntrinsicSum Q Y k L := by
  obtain ⟨one,two,three,four⟩ := move
  obtain ⟨_,_,zu,_,nu,_⟩ := id one
  obtain ⟨_,_,first⟩ := norm_step_total w (ad_axis w zu) (ad_axis w nu) u h
  obtain ⟨_,_,second⟩ := norm_step_total w (ad_axis w zu) (ad_axis w nu) v g
  obtain ⟨dx,dj⟩ := gap_transport w one three du dh first
  exact ⟨_,_,_,_,first,second,dx,dj,gap_transport w two four dv dg second⟩

theorem odd_read_gap (w : rw_marked Q e o f M D₀ P)
    (rz : Aligned Q e z) (rd : Aligned Q e d)
    (path : OddReadings Q e o z a b c d n U H V G A B C D) :
    ∃ u h v p q r s, SwapStart Q e o z a b c d u h v ∧ OddRun Q e o z n u h v p q r s ∧
      IntrinsicSum Q A p U ∧ IntrinsicSum Q B q H ∧ IntrinsicSum Q C r V ∧ IntrinsicSum Q D s G := by
  refine path (fun I J K L R T W Y => ∃ u h v p q r s,
    SwapStart Q e o z a b c d u h v ∧ OddRun Q e o z n u h v p q r s ∧
    IntrinsicSum Q R p I ∧ IntrinsicSum Q T q J ∧ IntrinsicSum Q W r K ∧ IntrinsicSum Q Y s L) ?_ ?_
  · intro U H V G A B C D I J K L R T W Y start move
    obtain ⟨_,_,one,second,left,right⟩ := start
    have group := an_group w
    obtain ⟨_,du⟩ := group.reversible.onto A U
    obtain ⟨_,dh⟩ := group.reversible.onto B H
    obtain ⟨m,bm⟩ := group.reversible.onto b c
    obtain ⟨_,dm,_⟩ := am_total w rd m
    obtain ⟨_,zm,_⟩ := am_total w rz m
    obtain ⟨dv,dg⟩ := odd_second w right bm dm zm
    obtain ⟨_,_,_,_,first,last,rest⟩ := odd_transport w move du dh dv dg
    exact ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,_,_,_,one,second,left,right,du,dh,dv,dg⟩,
      fun _ seed _ => seed _ _ _ _ first last,rest⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ prev step next
    obtain ⟨_,_,_,_,_,_,_,start,run,du,dh,dv,dg⟩ := prev
    obtain ⟨_,_,_,_,one,two,dx,dj,dy,dk⟩ := odd_transport w step du dh dv dg
    obtain ⟨_,_,_,_,three,four,rest⟩ := odd_transport w next dx dj dy dk
    exact ⟨_,_,_,_,_,_,_,start,fun F seed add =>
      add _ _ _ _ _ _ _ _ _ _ _ _ (run F seed add) one two three four,rest⟩

/-- Actual diagonal tests and the comparison of difference columns give
    the same unbounded condition, with the same parameter throughout. -/
theorem odd_read_iff (w : rw_marked Q e o f M D₀ P)
    (rz : Aligned Q e z) (nz : ¬ SameRow Q z o)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (ad : ¬ SameRow Q a d) (bc : ¬ SameRow Q b c) (rn : Aligned Q e n) :
    EveryOddTrace Q e o z a b c d n ↔ OddComparison Q e o z a b c d n := by
  constructor
  · intro tests
    have group := an_group w
    obtain ⟨l,ez⟩ := group.reversible.toProbeSum.total e z
    obtain ⟨_,nb⟩ := group.reversible.toProbeSum.total n l
    obtain ⟨_,_,_,_,start,shape,live⟩ := odd_start w rz nz ra rb rc rd ad bc
    obtain ⟨_,_,U,H,A,B,V,G,C,D,one,second,left,right,du,dh,dv,dg⟩ := start
    obtain ⟨I,J,K,L,R,T,W,Y,move⟩ := odd_advance w rz rn U H V G A B C D
    obtain ⟨_,_,_,_,first,last,dx,_,dy,dk⟩ := odd_transport w move du dh dv dg
    obtain ⟨_,lft⟩ := diagonal_total w I K L
    obtain ⟨_,rgt⟩ := diagonal_total w R W Y
    have beginAt : FourReadings Q e o z a b c d U H V G A B C D := ⟨_,_,one,second,left,right⟩
    have same := tests I J K L R T W Y _ _ (fun _ seed _ =>
      seed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ beginAt move) lft rgt
    have tie := (gap_trace w lft rgt dx dy dk).mp same
    have bo := ((odd_first w ez nb shape first last).mp tie).resolve_right live
    exact (odd_comparison w rz nz ra rb rc rd ad bc rn ez).mpr
      ((ag_rows w am_refl am_refl bo).mp nb)
  · intro every U H V G A B C D t r path lft rgt
    obtain ⟨_,_,_,_,_,_,_,start,run,du,_,dv,dg⟩ := odd_read_gap w rz rd path
    exact (gap_trace w lft rgt du dv dg).mpr (every _ _ _ start _ _ _ _ run)

#print axioms FourReadings
#print axioms PairAdvance
#print axioms OddReadings
#print axioms EveryOddTrace
#print axioms odd_advance
#print axioms odd_transport
#print axioms odd_read_gap
#print axioms odd_read_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
