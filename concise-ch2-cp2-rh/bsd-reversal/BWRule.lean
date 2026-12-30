import BWCount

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

/-- Apply the existing one-prime update, now reading only the
    remainders of the second discriminant and the omitted primes. -/
def BWRule (Q : X → X → Prop) (e o n q d j k E F : X) (I : X → X → Prop) : Prop :=
  (∀ x y, SameRow Q x e → SameRow Q y e → I x y) ∧
  ∀ p, CountPrime Q e o p →
    ((SameRow Q p n ∨ SameRow Q p q ∨ CountDvd Q e o p d) →
      ∀ x u b t, I x u → am_mul Q e o p x b → SameRow Q t o → I b t) ∧
    (¬ (SameRow Q p n ∨ SameRow Q p q ∨ CountDvd Q e o p d) →
      ∀ N R T, BWCount Q e o p d j k E F N →
      IntrinsicSum Q e p R → IntrinsicSum Q N T R →
      (∀ x u b t, I x u → am_mul Q e o p x b → ¬ CountDvd Q e o p x →
        am_mul Q e o T u t → I b t) ∧
      ∀ x u b v a r s t, I x u → I b v → am_mul Q e o p x b → am_mul Q e o p b a →
        am_mul Q e o p u r → am_mul Q e o T v s → IntrinsicSum Q t r s → I a t)

theorem bw_rule (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jn : am_mul Q e o j n k)
    (hd : rc_count Q e o d) (cube : hs_cube Q e o d c)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o) (I : X → X → Prop) :
    BWRule Q e o n q d j k E F I ↔ BXRule Q e o c I := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro p hp
    have crit := by_critical w two en hd cube hp
    refine ⟨fun bad => (h.2 p hp).1 (crit.mp bad),?_⟩
    intro good N R T point
    have miss := fun bad => good (crit.mpr bad)
    have pn := fun pn => miss (.inl pn)
    exact (h.2 p hp).2 miss N R T ((bw_count w two en nn jn hd cube qd Ad aa he jf hp pn).mpr point)
  intro h
  refine ⟨h.1,?_⟩
  intro p hp
  have crit := by_critical w two en hd cube hp
  refine ⟨fun bad => (h.2 p hp).1 (crit.mpr bad),?_⟩
  intro good N R T point
  have pn := fun pn => good (.inl pn)
  exact (h.2 p hp).2 (fun bad => good (crit.mp bad)) N R T
    ((bw_count w two en nn jn hd cube qd Ad aa he jf hp pn).mp point)

/-- Every coefficient can be read from the second measurement
    alone. The index is arbitrary, including repeated primes. -/
theorem bw_coefficient (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jn : am_mul Q e o j n k)
    (hd : rc_count Q e o d) (cube : hs_cube Q e o d c)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o) (counts : BYCounts Q e o i n q d c) :
    BXProduct Q e o c x y ↔ ∀ I, BWRule Q e o n q d j k E F I → I x y := by
  have old := counts.2.1.2.1 x y
  have law := bw_rule w two en nn jn hd cube qd Ad aa he jf
  exact old.trans ⟨fun h I test => h I ((law I).mp test),
    fun h I test => h I ((law I).mpr test)⟩

#print axioms BWRule
#print axioms bw_rule
#print axioms bw_coefficient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
