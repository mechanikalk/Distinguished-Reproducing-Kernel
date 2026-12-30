import BInPoles

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P T U : X → X → Prop}
variable {e o f n q A B h j x z b y : X} {C : X → Prop}

/-- Keep C fixed throughout the strict inclusions of spans. Each
    doubling separates its new side from the entire preceding span.
    The freedom tests are all taken over the same C. -/
def BInNested (Q : X → X → Prop) (e o A B n q j : X)
    (C : X → Prop) (x : X) (L V : X → X → Prop) : Prop :=
  ∀ R : X → X → (X → X → Prop) → (X → X → Prop) → Prop,
    (∀ i z, SameRow Q i o → BPoFamily Q e o A B n q z → BUFree Q e o A B C z →
      R i z (fun _ _ => False) (fun _ _ => False)) →
    (∀ i k z u I T U b y, R i z I T → IntrinsicSum Q i e k →
      BUSpan Q e o A B C u z → ¬ BUSpan Q e o A B C z u →
      BUPoint Q e o A B u b → BPoAt Q e o n q u → BUFree Q e o A B C u →
      IntrinsicSum Q y b o → BCuDouble Q e o A B u y b T U →
      (∀ a c, U a c → T a c ∨ ¬ BUSpan Q e o A B C z a) →
      R k u (BVInsert Q I u b) U) → R j x L V

/-- If a new intersection belonged to the inner span, the same line
    would put x in that span. This uses only the strict inclusion. -/
theorem bin_nested_side (w : rw_marked Q e o f M D P)
    (inner : BUClosed Q e o A B (BUSpan Q e o A B C z))
    (outer : BUClosed Q e o A B (BUSpan Q e o A B C x))
    (poles : BUClosed Q e o A B (BPoFamily Q e o A B n q))
    (xz : BUSpan Q e o A B C x z) (no : ¬ BUSpan Q e o A B C z x)
    (pole : BPoFamily Q e o A B n q x)
    (inside : ∀ a c, T a c → BUSpan Q e o A B C z a ∧ BPoFamily Q e o A B n q a)
    (rule : BCuDouble Q e o A B x y b T U) :
    ∀ a c, U a c → BUSpan Q e o A B C x a ∧ BPoFamily Q e o A B n q a ∧
      (T a c ∨ ¬ BUSpan Q e o A B C z a) := by
  intro a c hit
  rcases (rule a c).mp hit with (prior|⟨ax,_⟩)|⟨u,v,r,t,_,_,uv,chord,ar,_⟩
  · obtain ⟨za,pa⟩ := inside a c prior
    exact ⟨bu_nested xz za,pa,.inl prior⟩
  · exact ⟨outer.2.1 x a bu_seed (am_rev ax),poles.2.1 x a pole (am_rev ax),
      .inr (fun za => no (inner.2.1 a x za ax))⟩
  obtain ⟨zu,pu⟩ := inside u v uv
  have line := (bcu_lines w chord).1
  have xr := outer.2.2 x u r bu_seed (bu_nested xz zu) line
  have pr := poles.2.2 x u r pole pu line
  exact ⟨outer.2.1 r a xr (am_rev ar),poles.2.1 r a pr (am_rev ar),
    .inr (fun za => bcu_outside w inner no zu chord (inner.2.1 a r za ar))⟩

/-- A single free pole supplies ordered cubes of arbitrary finite
    dimension. Their marks are distinct by abscissa and the corners
    are counted with both coordinates. Every corner is free over C. -/
theorem bin_nested (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hq : Whole Q e o q) (eq : BPEven Q e o n q) (reach : BInReach Q e o A B n q)
    (old : BUClosed Q e o A B C) (pole : BPoFamily Q e o A B n q x)
    (free : BUFree Q e o A B C x) (hj : rc_count Q e o j) :
    ∃ L V s t, BInNested Q e o A B n q j C x L V ∧ BVList Q e o A B j L ∧
      BCuList Q e o A B s V ∧ IntrinsicSum Q s e t ∧ rpow_at Q e o n j t ∧
      (∀ a b, L a b → V a b) ∧ (∀ a b, V a b → BUSpan Q e o A B C x a ∧
        BPoFamily Q e o A B n q a ∧ BUFree Q e o A B C a) := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have poles : BUClosed Q e o A B (BPoFamily Q e o A B n q) :=
    bpo_closed w two prime hA hB hq eq
  refine rc_induct hj (fun i => ∀ u, BPoFamily Q e o A B n q u → BUFree Q e o A B C u →
    ∃ L V s t, BInNested Q e o A B n q i C u L V ∧ BVList Q e o A B i L ∧
      BCuList Q e o A B s V ∧ IntrinsicSum Q s e t ∧ rpow_at Q e o n i t ∧
      (∀ a b, L a b → V a b) ∧ (∀ a b, V a b → BUSpan Q e o A B C u a ∧
        BPoFamily Q e o A B n q a ∧ BUFree Q e o A B C a)) ?_ ?_ x pole free
  · intro i io u mark fresh
    exact ⟨fun _ _ => False,fun _ _ => False,o,e,fun _ start _ => start i u io mark fresh,
      bv_empty io,bcu_empty am_refl,(grp.reversible.toProbeSum.zero (ra_origin w) e).1,
      (rpow_zero_iff w (cd_axis w prime.1) io).mpr am_refl,
      fun _ _ bad => bad,fun _ _ bad => bad.elim⟩
  intro i k _ ih ik u mark fresh
  have outer := bu_span w old mark.1
  obtain ⟨d,ud,away,drop⟩ := fresh.2 u bu_seed fresh.1
  obtain ⟨z,pz,dz,fz⟩ := reach.2 C d old (outer.1 d ud) (bu_replace fresh ud away)
  have uz := bu_nested ud dz
  have no : ¬ BUSpan Q e o A B C z u := fun zu => drop (bu_nested dz zu)
  have live := outer.1 z uz
  have inner := bu_span w old live
  obtain ⟨I,T,s,t,steps,marks,vertices,st,pow,sub,inside⟩ :=
    ih z pz fz
  have apart : BVFresh Q I u :=
    fun a c hit ua => no (inner.2.1 a u (inside a c (sub a c hit)).1 (am_rev ua))
  obtain ⟨b,pt⟩ := mark.1
  obtain ⟨y,by'⟩ := grp.reversible.onto b o
  have yb := an_swap w by'
  obtain ⟨r,ts⟩ := plus t s
  obtain ⟨v,tt⟩ := plus t t
  obtain ⟨U,list,rule⟩ := bcu_double w hA hB mask nh inner pt no yb vertices
    (fun a c hit => (inside a c hit).1) st ts
  have side := bin_nested_side w inner outer poles uz no mark
    (fun a c hit => ⟨(inside a c hit).1,(inside a c hit).2.1⟩) rule
  refine ⟨BVInsert Q I u b,U,r,v,fun R start more =>
    more i k z u I T U b y (steps R start more) ik uz no pt mark.2 fresh yb rule
      (fun a c hit => (side a c hit).2.2),
    bv_insert marks ik pt apart,list,(rc_add_step w st ts).mp tt,
    rpow_succ pow ik ((ri_double w two).mpr tt),?_,?_⟩
  · rintro a c (hit|last)
    · exact (rule a c).mpr (.inl (.inl (sub a c hit)))
    exact (rule a c).mpr (.inl (.inr last))
  intro a c hit
  obtain ⟨ua,pa,prior|outside⟩ := side a c hit
  · exact ⟨ua,pa,(inside a c prior).2.2⟩
  exact ⟨ua,pa,bu_replace fresh ua (fun ca => outside (bu_old ca))⟩

#print axioms BInNested
#print axioms bin_nested_side
#print axioms bin_nested
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
