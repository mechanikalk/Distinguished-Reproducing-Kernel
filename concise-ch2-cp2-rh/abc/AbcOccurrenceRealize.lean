import AbcOccurrenceCollect
import AbcOccurrenceMotion
import AbcOccurrenceCover

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n r u t v : X}

/-- For each p with pq = r, the factor qu is n/p. Its product
    with t is a multiple of the step j(n/p), since j divides t.
    Collect these products qv over the squarefree radical. -/
theorem abc_occurrence_realize (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (ne : ¬ SameRow Q n e)
    (rad : AbcRadical Q e o n r) (hu : rc_count Q e o u)
    (ru : am_mul Q e o r u n) (ht : rc_count Q e o t)
    (cover : AbcOccurrenceCover Q e o n t) (ut : am_mul Q e o u t v) :
    AbcOccurrenceMotion Q e o n v := by
  have indicator := (abc_radical_iff w hn nn).mp rad
  have re : ¬ SameRow Q r e := by
    intro unit
    obtain ⟨p,hp,pn⟩ := count_prime_factor w hn nn ne
    obtain ⟨q,hq,pq⟩ := (multiplicity_support w hp ((indicator.2.2 p hp).1 pn)).mpr
      (am_one_live w)
    exact hp.2.2.1 (factor_one w hp.1 hq (am_move w pq am_refl am_refl unit)).1
  have hv := count_mul w hu ht ut
  refine ⟨hv,?_⟩
  intro G _ step diff mul
  refine abc_occurrence_collect w rad.1 indicator.2.1 re (abc_radical_single w hn nn rad)
    hv G diff mul ?_
  intro p q z hp hq pq qv
  obtain ⟨x,hx,qu⟩ := cd_mul w hq hu
  obtain ⟨m,_,pm⟩ := cd_mul w hp.1 hx
  have px := am_move w pm am_refl am_refl (am_rev (am_assoc w pq qu ru pm))
  obtain ⟨j,tj⟩ := tally_exists w (hit_weight w p) hn nn
  obtain ⟨k,hk,jk⟩ := cover p j hp ⟨x,hx,px⟩ tj
  obtain ⟨d,_,jx⟩ := cd_mul w (tally_output w (hit_weight w p) tj) hx
  have xt := am_compose w qu ut qv
  have dk := am_compose w (aq_comm w jx (cd_axis w hx)) jk xt
  exact mul d k z (step d ⟨p,j,x,hp,tj,hx,px,jx⟩) hk dk

#print axioms abc_occurrence_realize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
