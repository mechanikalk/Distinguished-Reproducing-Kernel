import BCuSpan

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ u₁ v₁ t₁ p₁ q₁ s₁ : X}

/-- Start with the old points and the actual marked point (x,b).
    Use (x,y) with y+b=0 as the centre for the new intersections. -/
def BCuDouble (Q : X → X → Prop) (e o A B x y b : X) (F G : X → X → Prop) : Prop :=
  ∀ a c, G a c ↔ BVInsert Q F x b a c ∨ BCuSide Q e o A B x y F a c

theorem bcu_double (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (pt : BUPoint Q e o A B x b) (cx : ¬ C x)
    (yb : IntrinsicSum Q y b o) (path : BCuList Q e o A B i F)
    (inside : ∀ a c, F a c → C a)
    (ie : IntrinsicSum Q i e j) (ji : IntrinsicSum Q j i k) :
    ∃ G, BCuList Q e o A B k G ∧ BCuDouble Q e o A B x y b F G := by
  have fresh : BVFresh Q F x :=
    fun a c hit xa => cx (closed.2.1 a x (inside a c hit) (am_rev xa))
  have next := bcu_insert path ie pt (fun a c hit xa _ => fresh a c hit xa)
  refine bcu_lift w hA hB mask nh (bcu_reverse w pt (an_swap w yb)) path next ji fresh ?_
  intro u v z t m d hit chord
  rintro a c (old|⟨ax,cb⟩) za tc
  · exact bcu_outside w closed cx (inside u v hit) chord
      (closed.2.1 a z (inside a c old) (am_rev za))
  exact bcu_anchor w hA hB mask nh chord (fresh u v hit) yb (am_trans za ax) (am_trans tc cb)

/-- Follow the prescribed ordered free choices. No size assertion is
    part of the rule generating the rational corners. -/
def BCuCorners (Q : X → X → Prop) (e o A B s : X)
    (C : X → Prop) (F G : X → X → Prop) : Prop :=
  ∀ R : X → (X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop,
    (∀ i, SameRow Q i o → R i (fun _ => False) (fun _ _ => False) (fun _ _ => False)) →
    (∀ i j H I T U x b y, R i H I T → IntrinsicSum Q i e j → BUPoint Q e o A B x b →
      BUFree Q e o A B H x → IntrinsicSum Q y b o → BCuDouble Q e o A B x y b T U →
      R j (BUSpan Q e o A B H x) (BVInsert Q I x b) U) →
    R s C F G

theorem bcu_pick (corners : BCuCorners Q e o A B s C F G) : BVPick Q e o A B s C F :=
  fun R start more => corners (fun i H I _ => R i H I) start
    (fun _ _ _ _ _ _ _ _ _ prev ij pt free _ _ => more _ _ _ _ _ _ prev ij pt free)

/-- Each corner lies in the final span. Every selected point is a corner. -/
theorem bcu_inside (w : rw_marked Q e o f M D P) (corners : BCuCorners Q e o A B s C F G) :
    (∀ a c, F a c → G a c) ∧ (∀ a c, G a c → C a) := by
  refine corners (fun _ H I T => (∀ a c, I a c → T a c) ∧ (∀ a c, T a c → H a))
    (fun _ _ => ⟨fun _ _ h => h,fun _ _ h => h⟩) ?_
  rintro i j H I T U x b y ⟨sub,old⟩ _ _ _ _ rule
  constructor
  · rintro a c (hit|last)
    · exact (rule a c).mpr (.inl (.inl (sub a c hit)))
    exact (rule a c).mpr (.inl (.inr last))
  intro a c hit
  rcases (rule a c).mp hit with (prior|⟨ax,_⟩)|⟨u,v,z,t,_,_,uv,chord,az,_⟩
  · exact bu_old (old a c prior)
  · exact fun _ closed _ hx => closed.2.1 x a hx (am_rev ax)
  exact fun _ closed incl hx => closed.2.1 z a
    ((bcu_span w (old u v uv) chord).1 _ closed incl hx) (am_rev az)

#print axioms BCuDouble
#print axioms bcu_double
#print axioms BCuCorners
#print axioms bcu_pick
#print axioms bcu_inside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
