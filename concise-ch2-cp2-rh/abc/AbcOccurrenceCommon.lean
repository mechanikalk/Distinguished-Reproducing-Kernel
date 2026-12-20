import AbcOccurrenceFactor
import AbcOccurrencePrime

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n r h s : X}

/-- A common divisor of the multiplicities divides every product
    j(r/p) and hence their common factor h. -/
theorem abc_occurrence_common (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (rad : AbcRadical Q e o n r) (factor : AbcOccurrenceFactor Q e o n r h)
    (hs : rc_count Q e o s) (all : AbcOccurrenceCommon Q e o n s) :
    CountDvd Q e o s h := by
  obtain ⟨u,hu,_,ru,_⟩ := abc_repeat w hn nn rad
  refine (factor.2 s hs).mpr ?_
  intro p j x y hp pj hx px jx
  have pn := cd_trans w (show CountDvd Q e o p r from ⟨x,hx,px⟩) ⟨u,hu,ru⟩
  exact cd_trans w (all p j hp pn pj) ⟨x,hx,jx⟩

/-- Coprimality with r passes to every cofactor x = r/p.
    The product test s ∣ jx then reduces to s ∣ j. -/
theorem abc_occurrence_coprime (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (rad : AbcRadical Q e o n r) (factor : AbcOccurrenceFactor Q e o n r h)
    (hs : rc_count Q e o s) (cop : CountCoprime Q e o s r) :
    CountDvd Q e o s h ↔ AbcOccurrenceCommon Q e o n s := by
  refine ⟨?_,abc_occurrence_common w hn nn rad factor hs⟩
  intro sh p j hp pn pj
  obtain ⟨x,hx,px⟩ := (rad.2 r rad.1).mp (cd_self w rad.1) p hp.1 hp.2.1
    ((count_image_prime w hp.1 hp.2.1).mp hp) pn
  have nr := ((abc_radical_iff w hn nn).mp rad).2.1
  have nx : ¬ SameRow Q x o := fun xo => nr ((am_zero w px).mpr (.inr xo))
  have xr : CountDvd Q e o x r := ⟨p,hp.1,aq_comm w px (cd_axis w hx)⟩
  have xs : CountCoprime Q e o x s := fun d hd dx ds => cop d hd ds (cd_trans w dx xr)
  have hj := tally_output w (hit_weight w p) pj
  obtain ⟨y,_,jx⟩ := cd_mul w hj hx
  have sy := (factor.2 s hs).mp sh p j x y hp pj hx px jx
  obtain ⟨t,_,xt⟩ := cd_mul w hx hs
  have xj := aq_comm w jx (cd_axis w hx)
  exact abc_dvd_cancel w nx xt xj (crt_product_dvd w hx hs xt xs ⟨j,hj,xj⟩ sy) hs

#print axioms abc_occurrence_common
#print axioms abc_occurrence_coprime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
