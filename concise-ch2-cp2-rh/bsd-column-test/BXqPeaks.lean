import BXqLive
import BNgCut
import BMdExtract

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
variable {A B h : X} {F G : X → X → Prop}

/-- Zero loss together with the positive unit rules out every negative
    entry through this endpoint. The signed total is the magnitude sum. -/
theorem bxq_total (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (loss : BClLoss Q e o G m a x c) (co : SameRow Q c o) : BOTotal Q e o G m a := by
  have test := bng_cut w data one hm nm loss
  obtain ⟨cost,⟨_,s,read,_⟩,_⟩ := loss
  have size := bmag_size_data w data
  have ho : rc_count Q e o o := rc_null am_refl
  have same : SameRow Q s a := by
    refine bo_prefix w am_refl ?_ read cost am_refl
    intro i j u v _ _ im ij iu jv
    refine bo_prefix w am_refl ?_ iu jv ij
    intro d r y z hd nd di dr dy rz
    rcases bsp_compare w ho (data.2.1 d y hd nd dy) with ⟨u,hu,ou⟩|neg
    · exact size.2.2 d r y z hd nd dr ⟨count_add w ho hu ou,y,dy,.inl am_refl⟩ rz
    exact (test.mpr ⟨d,y,hd,nd,within_trans w di im,dy,neg⟩ co).elim
  exact ba_fold_move w read same

/-- For the requested scale and cutoff, first inspect just the primes
    of one period. Then inspect the loss at one magnitude peak.
    Positive loss supplies an actual negative prime power outside b. -/
theorem bxq_either (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (k : X) (hk : rc_count Q e o k) (a : X) (ha : rc_count Q e o a) :
    (∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p b ∧
      ((∃ x, BUCoeff Q e o A B h p x ∧ SameRow Q x o) ∨
        BSpRed Q e o (BUCoeff Q e o A B h) p)) ∨
    ∃ m x r y z, rc_count Q e o m ∧ ¬ SameRow Q m o ∧ Within Q e o a m ∧
      BOTotal Q e o (BSpRough Q e o b (BUCoeff Q e o A B h)) m x ∧
      am_mul Q e o m m r ∧ am_mul Q e o k r y ∧ IntrinsicSum Q y r z ∧
      Within Q e o z x := by
  rcases bxq_live w hA hB mask nh hb nb hk with ⟨p,x,hp,pb,px,xo⟩|joint
  · exact .inl ⟨p,hp,pb,.inl ⟨x,px,xo⟩⟩
  obtain ⟨m,x,_,c,r,y,z,hm,nm,am',loss,mm,kr,yr,zx,_⟩ :=
    joint.2 b hb nb (cd_self w hb) a ha
  rcases hs_row_cases w c o with co|nc
  · have out := bsp_rough_data w (bu_reading w hA hB mask).1 hb nb
    have unit : BSpRough Q e o b (BUCoeff Q e o A B h) e e :=
      bsp_rough_one w hb nb (bu_start am_refl am_refl)
    exact .inr ⟨m,x,r,y,z,hm,nm,am',bxq_total w out unit hm nm loss co,mm,kr,yr,zx⟩
  have path : BORepeat Q e o (BUCoeff Q e o A B h) o (BUCoeff Q e o A B h) :=
    bo_begin am_refl
  obtain ⟨p,l,d,v,hp,pb,pow,nl,_,dv,neg⟩ :=
    bmd_extract_bound w hA hB mask path hb nb hm nm loss nc
  exact .inl ⟨p,hp,pb,.inr ⟨l,d,v,pow,nl,dv,neg⟩⟩

#print axioms bxq_total
#print axioms bxq_either
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
