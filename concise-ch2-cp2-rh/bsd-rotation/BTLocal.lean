import BTSample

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

/-- Every prime tested gives exactly one of the two possible
    remainders, never that of one plus the index. -/
def BTLocal (Q : X → X → Prop) (e o n q d c : X) : Prop :=
  (∃ p, BTSample Q e o n q d p ∧ BTMark Q e o q p q) ∧
  ∀ p, BTSample Q e o n q d p →
    (∃ b, rc_count Q e o b ∧ CountDvd Q e o q b ∧ IntrinsicSum Q b e p) ∧
    (BTMark Q e o q p d ↔ BTRoot Q e o p d) ∧
    (∀ N, BQCount Q e o p c N →
      (CountDvd Q e o q N ↔ BTMark Q e o q p d) ∧
      (CountDvd Q e o q N ∨ ∃ b, CountDvd Q e o q b ∧ IntrinsicSum Q b e N) ∧
      ∀ r, IntrinsicSum Q e p r →
        ¬ SameRow Q N r ∧ ∀ t, (BXProduct Q e o c p t ↔ IntrinsicSum Q N t r) ∧
          (BXProduct Q e o c p t → ¬ SameRow Q t o)) ∧
    ∀ g, rc_count Q e o g → ¬ CountDvd Q e o p g →
      (BTShift Q e o q p d g ↔ BTRoot Q e o p g) ∧
      ∀ l z, rc_count Q e o l → ¬ CountDvd Q e o p l → am_mul Q e o g l z →
        (BTShift Q e o q p d z ↔ (BTShift Q e o q p d g ↔ BTShift Q e o q p d l))

theorem bt_local (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (prime : CountPrime Q e o n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (cube : hs_cube Q e o d c) (counts : BYCounts Q e o i n q d c) :
    BTLocal Q e o n q d c := by
  refine ⟨bt_sample w hi prime two en nn hd nd,?_⟩
  rintro p ⟨hp,pn,pq,pd,h,spin⟩
  have test := bt_mark w hi prime two en nn hp pn pq spin hd pd
  refine ⟨bt_length w two en hp spin,test,?_,?_⟩
  · intro N total
    have eq := (bt_decide w two en hp pn spin hd pd cube total).trans test.symm
    refine ⟨eq,?_,?_⟩
    · rcases bt_tally w two en hp pn spin hd pd cube total with ⟨qn,_⟩|⟨b,qb,be,_⟩
      · exact .inl qn
      exact .inr ⟨b,qb,be⟩
    intro r ep
    have live := bt_live w two en hp pn spin hd pd cube total ep
    have atP := bt_at w hp pn pq pd counts total ep
    exact ⟨live,fun t => ⟨atP t,fun coeff to' =>
      live ((rc_add_zero w to').mp ((atP t).mp coeff))⟩⟩
  intro g hg pg
  exact ⟨(bt_shift w hi prime two en nn hp pn pq spin hd pd hg pg).trans
    (bt_mark w hi prime two en nn hp pn pq spin hg pg),
    fun _ _ => bt_pair w hi prime two en nn hp pn pq spin hd pd hg pg⟩

#print axioms BTLocal
#print axioms bt_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
