import BCeReturn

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

/-- The final span of a trial is exactly what every closed family
    containing all its recorded positions must contain. -/
theorem bhs_span (trial : BCeTrial Q e o A B i C F) :
    ∀ z, C z ↔ ∀ H, BUClosed Q e o A B H → (∀ x y, F x y → H x) → H z := by
  refine trial (fun _ V U => ∀ z, V z ↔ ∀ H, BUClosed Q e o A B H →
    (∀ x y, U x y → H x) → H z) ?_ ?_
  · intro _ _ z
    have empty : BUClosed Q e o A B (fun _ => False) :=
      ⟨fun _ h => h.elim,fun _ _ h _ => h,fun _ _ _ h _ _ => h⟩
    exact ⟨fun bad => bad.elim,fun all => all _ empty (fun _ _ h => h)⟩
  intro _ _ V U x y prev _ _ z
  constructor
  · intro hit H closed sub
    exact hit H closed (fun a old => (prev a).mp old H closed
      (fun c d cd => sub c d (.inl cd))) (sub x y (.inr ⟨am_refl,am_refl⟩))
  intro all H closed incl seed
  refine all H closed ?_
  rintro a b (old|⟨ax,_⟩)
  · exact incl a ((prev a).mpr (fun _ _ sub => sub a b old))
  exact closed.2.1 x a seed (am_rev ax)

/-- For this trial the live positions of the final family already
    suffice to recover the chain with its original depth and span. -/
theorem bhs_chain (w : rw_marked Q e o f M D P)
    (trial : BCeTrial Q e o A B i C F) :
    (BUChain Q e o A B i C ↔ BUClosed Q e o A B C) ∧
    (BUClosed Q e o A B C ↔ ∀ x, C x → BULive Q e o A B x) := by
  have restore : (∀ x, C x → BULive Q e o A B x) → BUChain Q e o A B i C := by
    refine trial (fun j V _ => (∀ a, V a → BULive Q e o A B a) → BUChain Q e o A B j V)
      (fun _ jo _ => bu_begin jo) ?_
    intro _ _ H _ x _ prev jk free live
    exact bu_more (prev (fun a old => live a (bu_old old))) jk (live x bu_seed) free
  exact ⟨⟨fun chain => (bu_closed w chain).2,fun closed => restore closed.1⟩,
    ⟨fun closed => closed.1,fun live => (bu_closed w (restore live)).2⟩⟩

/-- The trial can never repeat a position. Remove one common position
    from both readings at a time, even if it was inserted at different
    stages or with a different ordinate. No bound on the marks is used. -/
theorem bhs_positions (w : rw_marked Q e o f M D P)
    (first : BCeTrial Q e o A B i C F) (second : BCeTrial Q e o A B j H' G)
    (same : ∀ a, (∃ b, F a b) ↔ ∃ b, G a b) : SameRow Q i j := by
  -- Retain just the fresh insertions and the original unit steps.
  let read : X → (X → X → Prop) → Prop := fun n U =>
    ∀ R : X → (X → X → Prop) → Prop,
      (∀ k, SameRow Q k o → R k (fun _ _ => False)) →
      (∀ k l V x y, R k V → IntrinsicSum Q k e l → BVFresh Q V x →
        R l (BVInsert Q V x y)) → R n U
  have count : ∀ n H U, BCeTrial Q e o A B n H U → read n U := by
    intro n H U trial
    refine (trial (fun k V W =>
      (∀ a b z, W a b → SameRow Q a z → V z) ∧ read k W) ?_ ?_).2
    · exact fun _ ko => ⟨fun _ _ _ bad => bad.elim,fun _ base _ => base _ ko⟩
    rintro k l V W x y ⟨sub,prev⟩ kl free
    refine ⟨?_,fun R base step => step k l W x y (prev R base step) kl
      (fun a b old xa => free.1 (sub a b x old (am_rev xa)))⟩
    rintro a b z (old|⟨ax,_⟩) az
    · exact bu_old (sub a b z old az)
    exact fun _ closed _ seed => closed.2.1 x z seed (am_trans (am_rev ax) az)
  have cut : ∀ n U, read n U → ∀ a b, U a b → ∃ l V, read l V ∧
      IntrinsicSum Q l e n ∧ ∀ c, (∃ d, V c d) ↔ (∃ d, U c d) ∧ ¬ SameRow Q c a := by
    intro n U scanned
    refine (scanned (fun k W => read k W ∧ ∀ a b, W a b → ∃ l V, read l V ∧
      IntrinsicSum Q l e k ∧ ∀ c, (∃ d, V c d) ↔ (∃ d, W c d) ∧ ¬ SameRow Q c a)
      ?_ ?_).2
    · exact fun _ ko => ⟨fun _ base _ => base _ ko,fun _ _ bad => bad.elim⟩
    rintro k l W x y ⟨prev,remove⟩ kl fresh
    refine ⟨fun R base step => step k l W x y (prev R base step) kl fresh,?_⟩
    rintro a b (old|⟨ax,_⟩)
    · obtain ⟨r,V,prior,rk,rest⟩ := remove a b old
      have new : BVFresh Q V x := by
        intro c d hit
        obtain ⟨⟨t,was⟩,_⟩ := (rest c).mp ⟨d,hit⟩
        exact fresh c t was
      refine ⟨k,BVInsert Q V x y,fun R base step =>
        step r k V x y (prior R base step) rk new,kl,?_⟩
      intro c
      constructor
      · rintro ⟨d,hit|⟨cx,dy⟩⟩
        · obtain ⟨⟨t,was⟩,ca⟩ := (rest c).mp ⟨d,hit⟩
          exact ⟨⟨t,.inl was⟩,ca⟩
        exact ⟨⟨d,.inr ⟨cx,dy⟩⟩,fun ca => fresh a b old (am_trans (am_rev cx) ca)⟩
      rintro ⟨⟨d,was|pair⟩,ca⟩
      · obtain ⟨t,hit⟩ := (rest c).mpr ⟨⟨d,was⟩,ca⟩
        exact ⟨t,.inl hit⟩
      exact ⟨d,.inr pair⟩
    refine ⟨k,W,prev,kl,?_⟩
    intro c
    constructor
    · rintro ⟨d,old⟩
      exact ⟨⟨d,.inl old⟩,fun ca => fresh c d old (am_rev (am_trans ca ax))⟩
    rintro ⟨⟨d,old|⟨cx,_⟩⟩,ca⟩
    · exact ⟨d,old⟩
    exact (ca (am_trans cx (am_rev ax))).elim
  refine count i C F first (fun n U => ∀ k V, read k V →
    (∀ a, (∃ b, U a b) ↔ ∃ b, V a b) → SameRow Q n k) ?_ ?_ j G
      (count j H' G second) same
  · intro n no k V scanned matchRows
    have empty : ∀ a b, ¬ V a b := by
      intro a b hit
      obtain ⟨_,bad⟩ := (matchRows a).mpr ⟨b,hit⟩
      exact bad
    refine scanned (fun l W => (∀ a b, ¬ W a b) → SameRow Q n l)
      (fun _ lo _ => am_trans no (am_rev lo)) ?_ empty
    exact fun _ _ _ x y _ _ _ absent => (absent x y (.inr ⟨am_refl,am_refl⟩)).elim
  intro n m U x y prev nm fresh k V scanned matchRows
  obtain ⟨b,hit⟩ := (matchRows x).mp ⟨y,.inr ⟨am_refl,am_refl⟩⟩
  obtain ⟨l,W,prior,lk,rest⟩ := cut k V scanned x b hit
  have nl : SameRow Q n l := by
    refine prev l W prior ?_
    intro a
    constructor
    · rintro ⟨d,old⟩
      exact (rest a).mpr ⟨(matchRows a).mp ⟨d,.inl old⟩,fun ax => fresh a d old (am_rev ax)⟩
    intro mark
    obtain ⟨seen,ax⟩ := (rest a).mp mark
    obtain ⟨d,old|⟨eq,_⟩⟩ := (matchRows a).mpr seen
    · exact ⟨d,old⟩
    exact (ax eq).elim
  exact (an_group w).single ((ag_rows w nl am_refl am_refl).mp nm) lk

/-- With the abscissae fixed, both the depth and membership in the final
    family are forced, even for trials that fail the equation test. -/
theorem bhs_forced_depth (w : rw_marked Q e o f M D P)
    (first : BCeTrial Q e o A B i C F) (second : BCeTrial Q e o A B j H' G)
    (same : ∀ a, (∃ b, F a b) ↔ ∃ b, G a b) :
    SameRow Q i j ∧ ∀ z, C z ↔ H' z := by
  refine ⟨bhs_positions w first second same,?_⟩
  intro z
  constructor
  · intro hit
    refine (bhs_span second z).mpr (fun H closed incl =>
      (bhs_span first z).mp hit H closed ?_)
    intro x y mark
    obtain ⟨b,gb⟩ := (same x).mp ⟨y,mark⟩
    exact incl x b gb
  intro hit
  refine (bhs_span first z).mpr (fun H closed incl =>
    (bhs_span second z).mp hit H closed ?_)
  intro x y mark
  obtain ⟨b,fb⟩ := (same x).mpr ⟨y,mark⟩
  exact incl x b fb

#print axioms bhs_span
#print axioms bhs_chain
#print axioms bhs_positions
#print axioms bhs_forced_depth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
