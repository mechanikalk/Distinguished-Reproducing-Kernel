import BYrCollision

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

/-- Retain the old marks, the two opposite ordinates at x, and the
    third intersections through each of those ordinates with each old mark. -/
def BYrTriple (Q : X → X → Prop) (e o A B x y b : X) (F G : X → X → Prop) : Prop :=
  ∀ a c, G a c ↔ ((BVInsert Q F x b a c ∨ BCuSide Q e o A B x y F a c) ∨
    (SameRow Q a x ∧ SameRow Q c y)) ∨ BCuSide Q e o A B x b F a c

/-- Starting with i marks in the old family, adjoining a free
    abscissa gives 3i + 2 marks. The two lifts of the same old
    list use opposite ordinates at the new abscissa. -/
theorem byr_triple (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (pt : BUPoint Q e o A B x b)
    (free : BUFree Q e o A B C x) (yb : IntrinsicSum Q y b o)
    (path : BCuList Q e o A B i F) (inside : ∀ a c, F a c → C a)
    (ia : IntrinsicSum Q i e j) (ji : IntrinsicSum Q j i k)
    (ke : IntrinsicSum Q k e l) (li : IntrinsicSum Q l i n) :
    ∃ G, BCuList Q e o A B n G ∧ BYrTriple Q e o A B x y b F G := by
  obtain ⟨H,twice,rule⟩ := bcu_double w hA hB mask nh closed pt free.1 yb path inside ia ji
  have apart : BVFresh Q F x :=
    fun a c hit xa => free.1 (closed.2.1 a x (inside a c hit) (am_rev xa))
  have fresh : BCuFresh Q H x y := by
    intro a c hit xa yc
    rcases (rule a c).mp hit with (old|⟨_,cb⟩)|⟨u,v,z,t,_,_,uv,chord,az,_⟩
    · exact apart a c old xa
    · have bb := (ag_rows w (am_trans yc cb) am_refl am_refl).mp yb
      exact byr_live w hA hB mask nh closed free pt (ri_half_unique w bb
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1 am_refl)
    exact byr_miss w hA hB mask nh closed free (inside u v uv) chord (am_trans xa az)
  have base := bcu_insert twice ke (bcu_reverse w pt (an_swap w yb)) fresh
  have avoid : ∀ u v z t m d, F u v → BCuChord Q e o A B x b u v z t m d →
      BCuFresh Q (BVInsert Q H x y) z t := by
    intro u v z t m d hit chord
    have cu := inside u v hit
    have miss := byr_miss w hA hB mask nh closed free cu chord
    rintro a c (earlier|⟨ax,_⟩) za tc
    · rcases (rule a c).mp earlier with (old|⟨ax,_⟩)|⟨r,s,p,q,_,_,rs,other,ap,cq⟩
      · exact bcu_outside w closed free.1 cu chord
          (closed.2.1 a z (inside a c old) (am_rev za))
      · exact miss (am_rev (am_trans za ax))
      exact byr_separate w hA hB mask nh closed free cu (inside r s rs) chord other
        (an_swap w yb) (am_trans za ap) (am_trans tc cq)
    exact miss (am_rev (am_trans za ax))
  obtain ⟨G,list,join⟩ := bcu_lift w hA hB mask nh pt path base li apart avoid
  refine ⟨G,list,?_⟩
  intro a c
  constructor
  · intro hit
    rcases (join a c).mp hit with (old|anchor)|side
    · exact .inl (.inl ((rule a c).mp old))
    · exact .inl (.inr anchor)
    exact .inr side
  intro hit
  refine (join a c).mpr ?_
  rcases hit with (old|anchor)|side
  · exact .inl (.inl ((rule a c).mpr old))
  · exact .inl (.inr anchor)
  exact .inr side

/-- Each of the two sides lies in the same enlarged span. -/
theorem byr_inside (w : rw_marked Q e o f M D P) (inside : ∀ a c, F a c → C a)
    (rule : BYrTriple Q e o A B x y b F G) :
    ∀ a c, G a c → BUSpan Q e o A B C x a := by
  intro a c hit
  have anchor : SameRow Q a x → BUSpan Q e o A B C x a :=
    fun ax _ closed _ hx => closed.2.1 x a hx (am_rev ax)
  have side : ∀ d, BCuSide Q e o A B x d F a c → BUSpan Q e o A B C x a := by
    rintro _ ⟨u,v,z,t,_,_,uv,chord,az,_⟩ H closed incl hx
    exact closed.2.1 z a ((bcu_span w (inside u v uv) chord).1 H closed incl hx) (am_rev az)
  rcases (rule a c).mp hit with (((old|⟨ax,_⟩)|first)|⟨ax,_⟩)|second
  · exact bu_old (inside a c old)
  · exact anchor ax
  · exact side y first
  · exact anchor ax
  exact side b second

#print axioms BYrTriple
#print axioms byr_triple
#print axioms byr_inside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
