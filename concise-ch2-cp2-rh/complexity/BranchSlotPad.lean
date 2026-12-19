import BranchSlotApply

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

/-- Either allowance can be increased while keeping the same
    output, context and initial tables. Unused steps are absorbed
    at the leaves. -/
theorem branch_slot_pad (w : rw_marked Q e o f M D P) :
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
    ∀ i a C L W, flexible i a C L W →
      ∀ k h, rc_count Q e o k → rc_count Q e o h →
        ¬ ro_less Q e o k i → ¬ ro_less Q e o h a → flexible k h C L W := by
  intro equal blank named enlarge mix probe routes fresh flexible
  intro i a C L W run
  have prev {i j k : X} (hi : rc_count Q e o i) (step : IntrinsicSum Q i e j)
      (hk : rc_count Q e o k) (le : ¬ ro_less Q e o k j) :
      ∃ p, rc_count Q e o p ∧ IntrinsicSum Q p e k ∧ ¬ ro_less Q e o p i := by
    have ik := ((branch_bounds w k hk).2.2 i j hi step ⟨rc_succ hi step,le⟩).2
    rcases rc_cases hk with ko|⟨p,hp,pk⟩
    · exact ((branch_bounds w i hi).1.2 (ro_lt_rows w ik am_refl ko)).elim
    refine ⟨p,hp,pk,?_⟩
    intro lt
    rcases branch_cut_successor w hp pk hi ik with low|same
    · exact ro_strict w (ro_trans w low lt) am_refl
    exact ro_strict w lt (am_rev same)
  refine run (fun i a D S U => ∀ k h, rc_count Q e o k → rc_count Q e o h →
    ¬ ro_less Q e o k i → ¬ ro_less Q e o h a → flexible k h D S U) ?_ ?_ ?_ ?_
  · intro i a D S T _ _ k h hk hh _ _ P base _ _ _
    exact base k h D S T hk hh
  · intro i a D S V U live ih k h hk hh ki ha P base add join ask
    exact add k h D S V U live (ih k h hk hh ki ha P base add join ask)
  · intro i j a D S Y Z V U hi step y z pair ih k h hk hh kj ha P base add join ask
    obtain ⟨p,hp,pk,pi⟩ := prev hi step hk kj
    exact join p k h D S Y Z V U hp pk y z pair
      (ih p h hp hh pi ha P base add join ask)
  intro i j a b D S M B Y Z V hi step ha next m test left right law k h hk hh kj hb
  intro P base add join ask
  obtain ⟨p,hp,pk,pi⟩ := prev hi step hk kj
  obtain ⟨q,hq,qh,qa⟩ := prev ha next hh hb
  exact ask p k q h D S M B Y Z V hp pk hq qh m test
    (left p q hp hq pi qa P base add join ask)
    (right p q hp hq pi qa P base add join ask) law

#print axioms branch_slot_pad
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
