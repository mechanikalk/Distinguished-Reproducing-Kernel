import BYtSeparate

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Both rows are literal grid readings. The same primes separate the
    positions and are admissible for the given divisor row. -/
def BYtPair (Q : X → X → Prop) (e o A B t d r : X) (F : X → X → Prop)
    (x y z a b c : X) : Prop :=
  rc_count Q e o r ∧ ¬ SameRow Q r o ∧
  (∀ p, BPgPrime Q e o r p → BPgPrime Q e o t p ∧
    ∀ u v, BYtMark Q e o A B r F x y z p u → BYtMark Q e o A B r F a b c p v →
      BYtCell Q e o A B p F x y z u ∧ BYtCell Q e o A B p F a b c v ∧ ¬ SameRow Q u v) ∧
  (BOData Q e o (BYtMark Q e o A B r F x y z) ∧
    BYtWeight Q e o t d (BYtMark Q e o A B r F x y z)) ∧
  (BOData Q e o (BYtMark Q e o A B r F a b c) ∧
    BYtWeight Q e o t d (BYtMark Q e o A B r F a b c))

theorem byt_pair (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (list : BVList Q e o A B k F)
    (pt : BUPoint Q e o A B x y) (fresh : BVFresh Q F x)
    (ny : ¬ SameRow Q y o) (neg : IntrinsicSum Q y z o)
    (other : BUPoint Q e o A B a b) (away : BVFresh Q F a)
    (nb : ¬ SameRow Q b o) (rev : IntrinsicSum Q b c o) (ne : ¬ SameRow Q x a)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (two : IntrinsicSum Q e e j) (four : IntrinsicSum Q j j d) :
    ∃ r, BYtPair Q e o A B t d r F x y z a b c := by
  have left := byt_cells w hA hB list pt fresh ny neg
  have right := byt_cells w hA hB list other away nb rev
  have apart := byt_separate (F := F) (z := z) (c := c) w pt other ne
  obtain ⟨r,hr,nr,common⟩ := bv_join w (bv_keep ht nt) (bv_join w (bv_join w left right) apart)
  have pass : ∀ p, BPgPrime Q e o r p → BPgPrime Q e o t p :=
    fun p hp => ⟨hp.1,(common p hp.1 hp.2).1⟩
  refine ⟨r,hr,nr,?_,byt_position w hr (fun p hp =>
    ⟨pass p hp,(common p hp.1 hp.2).2.1.1⟩) two four,
    byt_position w hr (fun p hp => ⟨pass p hp,(common p hp.1 hp.2).2.1.2⟩) two four⟩
  intro p hp
  refine ⟨pass p hp,?_⟩
  intro u v first second
  have hit := (first.resolve_right (fun miss => miss.1 hp)).2
  have next := (second.resolve_right (fun miss => miss.1 hp)).2
  exact ⟨hit,next,(common p hp.1 hp.2).2.2 u v hit next⟩

#print axioms BYtPair
#print axioms byt_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
