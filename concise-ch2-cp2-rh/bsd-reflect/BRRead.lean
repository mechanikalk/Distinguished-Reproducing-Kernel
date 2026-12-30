import BZReturn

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

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Two area differences at the original rows. Ask if the common
    quotient, when multiplied by the horizontal scale, is the square
    of this proposed rational slope. No point or order test enters. -/
def BRRead (Q : X → X → Prop) (e o n q j h : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (s a b r : X) : Prop :=
  ZRational Q e o r ∧ ∃ v R, BMFit Q e o C s a b n e j q v ∧
    am_mul Q e o h v R ∧ am_mul Q e o r r R

/-- Agreement of the two measurements forces the unit quotient,
    independently of the later change of scale. -/
theorem br_fit (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (prime : CountPrime Q e o n)
    (old : hs_cube Q e o n c) (seed : BJPoint Q e o c n j) (first : BJPoint Q e o c e q)
    (seq : HVSequence Q e o i p C)
    (rs : Aligned Q e s) (ra : Aligned Q e a) (na : ¬ SameRow Q a o)
    (rb : Aligned Q e b) (nb : ¬ SameRow Q b o) :
    BMFit Q e o C s a b n e j q v ↔ BSDOrderOne Q o C s ∧ am_mul Q e o e v e := by
  have re := zr_whole w (.inl (count_one w))
  have nj := aq_live w nn prime.2.1 prime.2.1
  have nq := (count_prime_three w two (an_swap w en)).2.1
  have left : BYChord Q e o n c e n j j e :=
    ⟨seed.1,(ri_double w two).mp nn,nj,n,j,am_one_left,seed,am_one_left,am_one_left⟩
  have right : BYChord Q e o n c e e q q e :=
    ⟨re,en,nq,e,q,am_one_left,first,am_one_left,am_one_left⟩
  exact by_fit (v:=v) (R:=e) w kc lc hi hp pn two en seq old re (am_one_live w)
    am_one_left left right prime.2.2.1 am_one_left rs ra na rb nb

theorem br_read (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (prime : CountPrime Q e o n)
    (old : hs_cube Q e o n c) (seed : BJPoint Q e o c n j) (first : BJPoint Q e o c e q)
    (ah : Aligned Q e h) (seq : HVSequence Q e o i p C)
    (rs : Aligned Q e s) (ra : Aligned Q e a) (na : ¬ SameRow Q a o)
    (rb : Aligned Q e b) (nb : ¬ SameRow Q b o) :
    BRRead Q e o n q j h C s a b r ↔
      BSDOrderOne Q o C s ∧ ZRational Q e o r ∧ am_mul Q e o r r h := by
  have fit := fun v => br_fit (v:=v) w kc lc hi hp pn two en nn prime old seed first
    seq rs ra na rb nb
  constructor
  · rintro ⟨hr,v,R,yes,hv,rr⟩
    obtain ⟨order,ev⟩ := (fit v).mp yes
    have ve := am_congr w (show am_mul Q e o e v v from am_one_left) ev am_refl am_refl
    exact ⟨order,hr,am_move w rr am_refl am_refl
      (am_congr w hv (am_one_right w ah) am_refl ve)⟩
  rintro ⟨order,hr,rr⟩
  exact ⟨hr,e,h,(fit e).mpr ⟨order,am_one_left⟩,am_one_right w ah,rr⟩

#print axioms BRRead
#print axioms br_fit
#print axioms br_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
