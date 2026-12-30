import RHPrimeOrder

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
variable {g h : X}

/-- Eliminate the intermediate second coordinate from two consecutive
    scaled steps. The coefficient of the initial value is the first
    norm. The middle coefficient uses the next norm. -/
theorem continuant_step (w : rw_marked Q e o f M D P)
    (mz : IntrinsicSum Q m z a) (ae : IntrinsicSum Q a e b)
    (first : IntrinsicSum Q d j v) (two : NormStep Q e o z m v j y k)
    (bv : am_mul Q e o b v c) :
    IntrinsicSum Q y d c := by
  obtain ⟨r,_,zv,jr,mv,mk⟩ := two
  obtain ⟨_,av,_⟩ := am_total w (an_sum_axis w (ad_axis w mv) (ad_axis w zv) mz) v
  have split := ad_right w (an_group w) mz mv zv av
  have next := ad_right w (an_group w) ae av am_one_left bv
  obtain ⟨_,vr⟩ := (an_group w).reversible.toProbeSum.total v r
  have dk := az_rotate w first jr vr
  have sum := az_rotate w split (an_swap w vr) next
  exact an_swap w (az_rotate w dk (an_swap w mk) (an_swap w sum))

theorem continuant (w : rw_marked Q e o f M D P)
    (mz : IntrinsicSum Q m z a) (ae : IntrinsicSum Q a e b)
    (one : NormStep Q e o z n u h v j) (two : NormStep Q e o z m v j y k)
    (nu : am_mul Q e o n u d) (bv : am_mul Q e o b v c) :
    IntrinsicSum Q y d c := by
  obtain ⟨_,_,_,_,nu',dj⟩ := one
  exact continuant_step w mz ae
    ((ag_rows w (am_congr w nu' nu am_refl am_refl) am_refl am_refl).mp dj) two bv

/-- Starting both coordinates at the unit gives the first coefficient. -/
theorem continuant_first (w : rw_marked Q e o f M D P)
    (one : NormStep Q e o z n e e v j)
    (nz : IntrinsicSum Q n z a) (ae : IntrinsicSum Q a e b) : SameRow Q v b := by
  obtain ⟨_,_,ze,ej,ne,nj⟩ := one
  have zv := am_congr w ze (am_one_right w (ad_axis w ze)) am_refl am_refl
  have nv := am_congr w ne (am_one_right w (ad_axis w ne)) am_refl am_refl
  have zj := (ag_rows w zv am_refl am_refl).mp (an_swap w ej)
  exact (an_group w).single ((ag_rows w nv am_refl am_refl).mp nj)
    (az_rotate w nz zj ae)

/-- For three consecutive steps write p = n + z + 1, q = m + z + 1
    and r = l + z + 1. Then the first coordinate x satisfies
    x + (n*r + m*p) = r*(q*p). All operations are on the recovered axis. -/
theorem continuant_three (w : rw_marked Q e o f M D P)
    (one : NormStep Q e o z n e e v j) (two : NormStep Q e o z m v j y k)
    (three : NormStep Q e o z l y k x h)
    (nz : IntrinsicSum Q n z a) (ae : IntrinsicSum Q a e p)
    (mz : IntrinsicSum Q m z b) (be : IntrinsicSum Q b e q)
    (lz : IntrinsicSum Q l z c) (ce : IntrinsicSum Q c e r)
    (nr : am_mul Q e o n r d) (mp : am_mul Q e o m p s)
    (ds : IntrinsicSum Q d s t) (qp : am_mul Q e o q p u)
    (ru : am_mul Q e o r u g) : IntrinsicSum Q x t g := by
  have pv := am_rev (continuant_first w one nz ae)
  have yn := continuant w mz be one two (am_one_right w (ad_axis w nr))
    (am_move w qp am_refl pv am_refl)
  obtain ⟨_,ry,_⟩ := am_total w (ad_axis w ru) y
  have xs := continuant w lz ce two three (am_move w mp am_refl pv am_refl) ry
  have last := ag_distrib w yn ry (aq_comm w nr (ad_axis w ru)) ru
  exact az_rotate w xs (an_swap w ds) last

#print axioms continuant_step
#print axioms continuant
#print axioms continuant_first
#print axioms continuant_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
