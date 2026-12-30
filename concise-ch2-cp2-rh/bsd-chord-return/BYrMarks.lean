import BYrMirror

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

/-- Each signed output can itself occur as an actual selected point
    without changing the family obtained at the end of the chain. -/
theorem byr_members (w : rw_marked Q e o f M D P)
    (pick : BVPick Q e o A B s C I) (st : IntrinsicSum Q s e t)
    (pt : BUPoint Q e o A B x b) (free : BUFree Q e o A B C x)
    (yb : IntrinsicSum Q y b o) (inside : ∀ a c, F a c → C a)
    (old : ∀ a c, F a c → BCuMember Q e o A B s C a c)
    (rule : BYrTriple Q e o A B x y b F G) :
    ∀ a c, G a c → BCuMember Q e o A B t (BUSpan Q e o A B C x) a c := by
  have closed := (bu_closed w (bv_forget w pick).1).2
  intro a c hit
  have anchor : ∀ u, BUPoint Q e o A B x u → SameRow Q a x ∧ SameRow Q c u →
      BCuMember Q e o A B t (BUSpan Q e o A B C x) a c := fun u p same =>
    ⟨_,_,fun R start more => more s t C I x u (pick R start more) st p free,
      fun _ => Iff.rfl,.inr same⟩
  have side : ∀ u, BCuSide Q e o A B x u F a c →
      BCuMember Q e o A B t (BUSpan Q e o A B C x) a c := by
    rintro _ ⟨i,j,z,l,_,_,ij,chord,az,cl⟩
    obtain ⟨other,same⟩ := bcu_exchange w closed free (inside i j ij) chord
    exact ⟨_,_,fun R start more => more s t C I z l (pick R start more) st chord.2.2.1 other,
      same,.inr ⟨az,cl⟩⟩
  rcases (rule a c).mp hit with (((prior|mark)|left)|opp)|right
  · exact bcu_extend st pt free (old a c prior)
  · exact anchor b pt mark
  · exact side y left
  · exact anchor y (bcu_reverse w pt (an_swap w yb)) opp
  exact side b right

/-- Unfold the actual ordered choice. Each adjoining uses all the
    previous signed marks in both of its chords. -/
def BYrMarks (Q : X → X → Prop) (e o A B s : X)
    (C : X → Prop) (F G : X → X → Prop) : Prop :=
  ∀ R : X → (X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop,
    (∀ i, SameRow Q i o → R i (fun _ => False) (fun _ _ => False) (fun _ _ => False)) →
    (∀ i j H I T U x b y, R i H I T → IntrinsicSum Q i e j → BUPoint Q e o A B x b →
      BUFree Q e o A B H x → IntrinsicSum Q y b o → BYrTriple Q e o A B x y b T U →
      R j (BUSpan Q e o A B H x) (BVInsert Q I x b) U) → R s C F G

theorem byr_pick (marks : BYrMarks Q e o A B s C F G) : BVPick Q e o A B s C F :=
  fun R start more => marks (fun i H I _ => R i H I) start
    (fun _ _ _ _ _ _ _ _ _ prev ij pt free _ _ => more _ _ _ _ _ _ prev ij pt free)

theorem byr_marks (w : rw_marked Q e o f M D P)
    (marks : BYrMarks Q e o A B s C F G) :
    (∀ a c, F a c → G a c) ∧ (∀ a c, G a c → C a) ∧
    (∀ a c n, G a c → IntrinsicSum Q c n o → G a n) ∧
    (∀ a c, G a c → BCuMember Q e o A B s C a c) := by
  refine (marks (fun s C F G => BVPick Q e o A B s C F ∧
    (∀ a c, F a c → G a c) ∧ (∀ a c, G a c → C a) ∧
    (∀ a c n, G a c → IntrinsicSum Q c n o → G a n) ∧
    (∀ a c, G a c → BCuMember Q e o A B s C a c)) ?_ ?_).2
  · exact fun _ io => ⟨fun _ start _ => start _ io,fun _ _ h => h,fun _ _ h => h,
      fun _ _ _ h _ => h,fun _ _ h => h.elim⟩
  rintro i j H I T U x b y ⟨pick,sub,inside,pair,old⟩ ij pt free yb rule
  refine ⟨fun R start more => more i j H I x b (pick R start more) ij pt free,?_,
    byr_inside w inside rule,byr_pair w pair yb rule,byr_members w pick ij pt free yb inside old rule⟩
  intro a c hit
  refine (rule a c).mpr (.inl (.inl (.inl ?_)))
  rcases hit with prior|last
  · exact .inl (sub a c prior)
  exact .inr last

#print axioms byr_members
#print axioms BYrMarks
#print axioms byr_pick
#print axioms byr_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
