import AbcRaisedCompare
import AbcRaisedData

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {A B V H D' I S R T Y Z U F : X}

/-- Any smaller coefficient and any smaller radical reading also fail.
    In particular one can take I = H and S = s. -/
theorem abc_raised_transfer (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (ht : rc_count Q e o t) (td : IntrinsicSum Q t e d)
    (data : AbcRaisedData Q e o a b c r t d x y z m s q h u g A B v V)
    (hp : am_mul Q e o k d p) (pt : IntrinsicSum Q p t j)
    (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o) (HD : rpow_at Q e o H d D')
    (hI : rc_count Q e o I) (ID : Within Q e o I D')
    (hS : rc_count Q e o S) (Sh : Within Q e o S h)
    (old : AbcReading Q e o c r k H R T Y) (ex : Smaller Q e o Y R)
    (newRead : AbcReading Q e o z S j I Z U F) : Smaller Q e o F Z := by
  have parts := data
  obtain ⟨_,_,newPoint,hq,nq,cq,rq,_,_,_,_,_,_,_,_,ct,_,_,_,qv⟩ := parts
  obtain ⟨zj,⟨L,jL,SL⟩,IU⟩ := newRead
  obtain ⟨_,_,_,_,hr,nr,_⟩ := abc_positive w point
  have hh := count_mul w hr hq rq
  obtain ⟨b',hL,hb',_⟩ := abc_power w hh (aq_live w rq nr nq) (rpow_count SL)
  obtain ⟨c',_,Db⟩ := cd_mul w (abc_power_count w hH HD) hb'
  have lt := abc_raised_compare w point ht td hq nq cq rq ct qv hH nH HD hp pt old ex
    ⟨zj,⟨L,jL,hL⟩,Db⟩
  have le := abc_mul_mono w hI hb' ID (abc_power_mono w hS hh Sh SL hL) IU Db
  exact (abc_order w (abc_power_count w (abc_positive w newPoint).1 zj)
    (count_mul w hI (abc_power_count w hS SL) IU)).resolve_left
    (fun back => read_no_back w lt (within_trans w back le))

/-- No increase of the common coefficient is needed in descent. -/
theorem abc_raised_same (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (ht : rc_count Q e o t) (td : IntrinsicSum Q t e d)
    (data : AbcRaisedData Q e o a b c r t d x y z m s q h u g A B v V)
    (hp : am_mul Q e o k d p) (pt : IntrinsicSum Q p t j)
    (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o)
    (old : AbcReading Q e o c r k H R T Y) (ex : Smaller Q e o Y R)
    (newRead : AbcReading Q e o z s j H Z U F) : Smaller Q e o F Z := by
  obtain ⟨D',HD,_⟩ := abc_power w hH nH (rc_succ ht td)
  have parts := data
  obtain ⟨_,_,newPoint,_,nq,_,rq,_,_,hg,_,sg,_⟩ := parts
  obtain ⟨_,_,_,_,hs,_⟩ := abc_positive w newPoint
  have nh := aq_live w rq (abc_positive w point).2.2.2.2.2.1 nq
  exact abc_raised_transfer w point ht td data hp pt hH nH HD hH
    (abc_radix_bound w (roc_live w ht td) hH nH HD) hs
    (divisor_within w hs nh ⟨g,hg,sg⟩) old ex newRead

#print axioms abc_raised_transfer
#print axioms abc_raised_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
