import BranchResidualOutcome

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

/-- Across one paired return the least additional depth
    either stays fixed or increases by one, even when the starting
    reading did not yet supply an answer. -/
theorem branch_residual_step (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let together := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ U, level m S U ∧ ∀ G, binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → finds m S (V G) → V G U
    let after := fun d R m S V Y c =>
      ∃ Z, fits d R c Z ∧ visible d R Z ∧ together d R m S V Y Z
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let loss := fun t d R m S V Y j =>
      ∀ k u, rpow_at Q e o t k u →
        (after d R m S V Y u ↔ ¬ ro_less Q e o k j)
    let squareOf := fun (Y : ((X → X → Prop) → Prop) → X → X → Prop) F =>
      ReadThrough Q (Y F) (Y F)
    let remaining := fun t d R m S V Y j =>
      rc_count Q e o j ∧ loss t d R m S V Y j
    ∀ t b c, IntrinsicSum Q e e t → rc_count Q e o b → IntrinsicSum Q b b c →
      ∀ d R Y, fits d R c Y → visible d R Y → ∀ m S V i j,
        remaining t d R m S V Y i → remaining t d R m S V (squareOf Y) j →
          remaining t d R m S V (across Y) j ∧
            (SameRow Q i j ∨ IntrinsicSum Q i e j) := by
  intro equal move stage level stable binary sameOn finds fits visible
  intro together after opposite cross paired across loss squareOf remaining
  intro t b c two hb twice d R Y fit see m S V i j before later
  obtain ⟨_,_,repair,use⟩ := branch_residual_pair w ee back face sq miss turn t b c
    two hb twice d R Y fit see
  refine ⟨⟨later.1,fun k u pk => ((use m S V u).1).trans (later.2 k u pk)⟩,?_⟩
  have ht := an_sum_axis w am_unit am_unit two
  obtain ⟨v,_,pj,_⟩ := rpow_total w ht later.1
  have lower := (before.2 j v pj).mp ((use m S V v).2
    ((later.2 j v pj).mpr (fun low => ro_strict w low am_refl)))
  obtain ⟨h,next⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨u,_,pi,_⟩ := rpow_total w ht before.1
  obtain ⟨a,_,ph,_⟩ := rpow_total w ht (rc_succ before.1 next)
  obtain ⟨_,pack,left,right,pair,_⟩ := branch_span_product w ee back face sq miss turn
    t e t i u h a two (rpow_one w ht) pi (an_swap w next) ph
  have extra := branch_residual_compose Q e o t u a pack left right pair
    d R m S V c (squareOf Y) Y fit repair
    ((before.2 i u pi).mpr (fun low => ro_strict w low am_refl))
  have upper := (later.2 h a ph).mp extra
  rcases ro_total w (rc_self w (rc_succ before.1 next)) (rc_self w later.1) with eq|lt|gt
  · exact .inr ((ag_rows w am_refl am_refl eq).mp next)
  · exact (upper lt).elim
  rcases branch_cut_successor w before.1 next later.1 gt with low|same
  · exact (lower low).elim
  exact .inl (am_rev same)

#print axioms branch_residual_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
