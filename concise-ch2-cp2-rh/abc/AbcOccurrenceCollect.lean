import AbcOccurrenceJoin

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f r v : X}

/-- At r = ps the test for p supplies G(sv). The tests for the
    primes of s supply G(pv) by induction. Squarefreeness makes p
    coprime to s, so the two products recover G(v). -/
theorem abc_occurrence_collect (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (ne : ¬ SameRow Q r e)
    (one : AbcCap Q e o r e) (hv : rc_count Q e o v) (G : X → Prop)
    (diff : ∀ i j h, G i → G h → rc_count Q e o j → IntrinsicSum Q i j h → G j)
    (mul : ∀ i j h, G i → rc_count Q e o j → am_mul Q e o i j h → G h)
    (all : ∀ p q z, CountPrime Q e o p → rc_count Q e o q →
      am_mul Q e o p q r → am_mul Q e o q v z → G z) : G v := by
  refine count_prime_induction w hr nr (fun t => (¬ SameRow Q t e) → AbcCap Q e o t e →
    ∀ x, rc_count Q e o x → (∀ p q z, CountPrime Q e o p → rc_count Q e o q →
      am_mul Q e o p q t → am_mul Q e o q x z → G z) → G x) ?_ ?_ ne one v hv all
  · exact fun _ te nt => (nt te).elim
  intro p s t hp hs ns ih ps _ cap x hx test
  rcases hs_row_cases w s e with se|ue
  · exact test p e x hp (count_one w) (am_move w ps am_refl se am_refl) am_one_left
  obtain ⟨old,fresh⟩ := abc_single_strip w hp hs ns ps cap
  obtain ⟨a,_,sx⟩ := cd_mul w hs hx
  obtain ⟨b,hb,px⟩ := cd_mul w hp.1 hx
  refine abc_occurrence_join w hp hs ns fresh hx sx px G diff mul (test p s a hp hs ps sx) ?_
  refine ih ue old b hb ?_
  intro q d z hq hd qd db
  obtain ⟨i,hi,dp⟩ := cd_mul w hd hp.1
  have iq := am_compose w (aq_comm w dp (cd_axis w hp.1)) (aq_comm w qd (cd_axis w hd)) ps
  exact test q i z hq hi (aq_comm w iq (cd_axis w hq.1)) (am_compose w dp px db)

#print axioms abc_occurrence_collect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
