import BFDivisor
import BFPartner
import BFCount
import BFNorm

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


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- The same count calculation applies to the two distance tests. -/
theorem bf_candidates (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (pn : CountPrime Q e o n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qn : am_mul Q e o q n h) (qj : am_mul Q e o q j k)
    (rr : ZRational Q e o r) (nr : ¬ SameRow Q r o) (pos : ro_real_square Q e o r)
    (prod : am_mul Q e o r t k) (sq : BPSquare Q e o u) (test : BFTest Q h k r t u) :
    BFCandidates Q e o n q h r := by
  have pq := count_prime_three w two (an_swap w en)
  have hh := count_mul w pq.1 pn.1 qn
  have hk := count_mul w pq.1 (count_mul w pn.1 pn.1 nn) qj
  obtain ⟨g,hg,div,byG⟩ := bf_count w hh nr pos prod hk rr sq test
  exact bf_twelve w pn pq nn qn qj hg div byG

/-- On the line to the anchor one of the two distances is a square.
    A proposed factor six on one side would leave two on the other. -/
theorem bf_first (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (pn : CountPrime Q e o n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qn : am_mul Q e o q n h) (qj : am_mul Q e o q j k)
    (rr : ZRational Q e o r) (nr : ¬ SameRow Q r o) (pos : ro_real_square Q e o r)
    (rt : ZRational Q e o t) (prod : am_mul Q e o r t k) (sq : BPSquare Q e o u)
    (add : IntrinsicSum Q r t v) (gap : IntrinsicSum Q u h v) :
    BPSquare Q e o r ∨ BPSquare Q e o t := by
  have test : BFTest Q h k r t u := .inl ⟨v,add,gap⟩
  rcases bf_candidates w two pn en nn qn qj rr nr pos prod sq test with yes|byN|byQ|byH
  · exact .inl yes
  · exact (bf_norm_first w two en nn qn qj nr prod sq add gap byN).elim
  · obtain ⟨_,⟨a,ra,aa⟩,jz⟩ := bf_partner w prod nr rt qj byQ
    have rn := zr_whole w (.inl pn.1)
    obtain ⟨p,na,_⟩ := am_total w (ad_axis w nn) a
    exact .inr ⟨p,zr_mul w rn ra na,rr_square_product w nn aa na jz⟩
  have hn := am_compose w qn nn qj
  have nt : ¬ SameRow Q t o := fun eq =>
    aq_live w qj (count_prime_three w two (an_swap w en)).2.1 (aq_live w nn pn.2.1 pn.2.1)
      ((am_zero w prod).mpr (.inr eq))
  exact (bf_norm_first w two en nn qn qj nt (aq_comm w prod (zr_axis w rt)) sq
    (an_swap w add) gap (bf_partner w prod nr rt hn byH)).elim

/-- On the second reading only a square and six times a square remain. -/
theorem bf_second (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (pn : CountPrime Q e o n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qn : am_mul Q e o q n h) (qj : am_mul Q e o q j k)
    (rr : ZRational Q e o r) (nr : ¬ SameRow Q r o) (pos : ro_real_square Q e o r)
    (prod : am_mul Q e o r t k) (sq : BPSquare Q e o u)
    (add : IntrinsicSum Q r k v) (gap : IntrinsicSum Q u t v) :
    BPSquare Q e o r ∨ BFBy Q e o h r := by
  have test : BFTest Q h k r t u := .inr ⟨v,add,gap⟩
  rcases bf_candidates w two pn en nn qn qj rr nr pos prod sq test with yes|byN|byQ|byH
  · exact .inl yes
  · exact (bf_norm_second w two en nn qn qj nr prod sq add gap (.inl byN)).elim
  · exact (bf_norm_second w two en nn qn qj nr prod sq add gap (.inr byQ)).elim
  exact .inr byH

#print axioms bf_candidates
#print axioms bf_first
#print axioms bf_second
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
