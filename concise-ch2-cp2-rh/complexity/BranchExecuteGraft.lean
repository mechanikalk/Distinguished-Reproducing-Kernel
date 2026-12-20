import BranchExecuteMono

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Graft the second path at each leaf of the first. Both allowances
    add, and the leaf value can depend on both readings by any map
    preserving agreement separately in the two arguments. -/
theorem branch_execute_graft (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
    let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, C F → B F ∨ ¬ B F) ∧
      ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
    let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
    let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      (∀ F, C F → named (W F)) ∧
      ∀ F, C F → ∀ i j, ∃ M, S M ∧
        ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
    let flexible := fun k h C L W =>
      ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
        (∀ i a D S V U, fresh D S V → P i a D (enlarge D S V) U → P i a D S U) →
        (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
        (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e b →
          S M → probe D M B →
          P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
          routes D B Y Z V → P j b D S V) → P k h C L W
    ∀ k h C L Y, flexible k h C L Y →
      ∀ l j W, flexible l j C L W →
      ∀ get : (X → X → Prop) → (X → X → Prop) → X → X → Prop,
        (∀ A B U V, equal A B → equal U V → equal (get A U) (get B V)) →
        ∀ x y, IntrinsicSum Q k l x → IntrinsicSum Q h j y →
          flexible x y C L (fun F => get (Y F) (W F)) := by
  intro equal blank named enlarge mix probe routes fresh flexible
  intro k h C L Y startPath l r W nextPath get keep
  have counts : rc_count Q e o l ∧ rc_count Q e o r := by
    refine nextPath (fun i a _ _ _ => rc_count Q e o i ∧ rc_count Q e o a) ?_ ?_ ?_ ?_
    · exact fun _ _ _ _ _ hi ha => ⟨hi,ha⟩
    · exact fun _ _ _ _ _ _ _ ih => ih
    · exact fun _ _ _ _ _ _ _ _ _ hi step _ _ _ ih => ⟨rc_succ hi step,ih.2⟩
    exact fun _ _ _ _ _ _ _ _ _ _ _ hi step ha up _ _ _ _ _ =>
      ⟨rc_succ hi step,rc_succ ha up⟩
  refine startPath (fun i a D S U => flexible l r D S W →
    ∀ x y, IntrinsicSum Q i l x → IntrinsicSum Q a r y →
      flexible x y D S (fun F => get (U F) (W F))) ?_ ?_ ?_ ?_ nextPath
  · intro i a D S T hi ha run x y ix ay
    have rest := branch_fiber_post Q e o l r D S W run (get T)
      (fun U V eq => keep T T U V (fun _ _ => Iff.rfl) eq)
    exact branch_slot_pad w l r D S _ rest x y
      (branch_add w hi counts.1 ix) (branch_add w ha counts.2 ay)
      (branch_lower w counts.1 hi (an_swap w ix)) (branch_lower w counts.2 ha (an_swap w ay))
  · intro i a D S V U live ih run x y ix ay P base add join ask
    have morePath := branch_execute_mono Q e o l r D S W run D (enlarge D S V)
      (fun _ f => f) (fun _ z => .inl z)
    exact add x y D S V _ live (ih morePath x y ix ay P base add join ask)
  · intro i j a D S A B V U hi step u v law ih run x y jx ay P base add join ask
    have morePath := branch_execute_mono Q e o l r D S W run D (enlarge D S V)
      (fun _ f => f) (fun _ z => .inl z)
    obtain ⟨p,lp⟩ := (an_group w).reversible.toProbeSum.total l i
    have px := (rc_add_step w step lp).mp (an_swap w jx)
    exact join p x y D S A B V _ (branch_add w counts.1 hi lp) px u v law
      (ih morePath p y (an_swap w lp) ay P base add join ask)
  intro i j a b D S M B A Z V hi step ha up mem bit left right law run x y jx bySum
  intro P base add join ask
  obtain ⟨p,lp⟩ := (an_group w).reversible.toProbeSum.total l i
  obtain ⟨q,rq⟩ := (an_group w).reversible.toProbeSum.total r a
  have px := (rc_add_step w step lp).mp (an_swap w jx)
  have qy := (rc_add_step w up rq).mp (an_swap w bySum)
  have yes := branch_execute_mono Q e o l r D S W run (fun F => D F ∧ B F) S
    (fun _ f => f.1) (fun _ z => z)
  have no := branch_execute_mono Q e o l r D S W run (fun F => D F ∧ ¬ B F) S
    (fun _ f => f.1) (fun _ z => z)
  refine ask p x q y D S M B (fun F => get (A F) (W F)) (fun F => get (Z F) (W F))
    (fun F => get (V F) (W F)) (branch_add w counts.1 hi lp) px
    (branch_add w counts.2 ha rq) qy mem bit
    (left yes p q (an_swap w lp) (an_swap w rq) P base add join ask)
    (right no p q (an_swap w lp) (an_swap w rq) P base add join ask) ?_
  exact fun F f => ⟨fun pos => keep _ _ (W F) (W F) ((law F f).1 pos) (fun _ _ => Iff.rfl),
    fun neg => keep _ _ (W F) (W F) ((law F f).2 neg) (fun _ _ => Iff.rfl)⟩

#print axioms branch_execute_graft
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
