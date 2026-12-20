import BranchTraceWalk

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

/-- Every product expression has a recovered height. A common
    successor of the sum of the two heights leaves room to pad
    both subexpressions before composing their outputs. -/
theorem branch_trace_height (w : rw_marked Q e o f M D P) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let flip := fun (A : X → X → Prop) i j => A j i
    let products := fun d R C W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ Z, takes d R C Z → P Z) →
        (∀ Z, P Z → P (fun F => flip (Z F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let productLayers := fun d R C h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i Z, SameRow Q i o → takes d R C Z → P i Z) →
        (∀ i Z, P i Z → P i (fun F => flip (Z F))) →
        (∀ i j Z, rc_count Q e o i → IntrinsicSum Q i e j → P i Z → P j Z) →
        (∀ i j U V, rc_count Q e o i → IntrinsicSum Q i e j → P i U → P i V →
          P j (fun F => ReadThrough Q (U F) (V F))) → P h W
    ∀ d R C W, products d R C W ↔ ∃ h, rc_count Q e o h ∧ productLayers d R C h W := by
  intro move stage level blank named localCells takes flip products productLayers
  intro d R C W
  have extend (i : X) (hi : rc_count Q e o i)
      (Z : ((X → X → Prop) → Prop) → X → X → Prop) (path : productLayers d R C i Z)
      (j : X) (hj : rc_count Q e o j) :
      ∀ x y, IntrinsicSum Q i j x → IntrinsicSum Q x e y → productLayers d R C y Z := by
    refine rc_induct hj (fun a => ∀ x y, IntrinsicSum Q i a x → IntrinsicSum Q x e y →
      productLayers d R C y Z) ?_ ?_
    · intro a zero x y sum step P base turn pad join
      have ix := (rc_add_zero w zero).mp sum
      exact pad i y Z hi ((ag_rows w ix am_refl am_refl).mpr step) (path P base turn pad join)
    intro a b ha ih up x y sum step P base turn pad join
    obtain ⟨u,iu⟩ := (an_group w).reversible.toProbeSum.total i a
    have ux := (rc_add_step w up iu).mp sum
    exact pad x y Z (rc_succ (branch_add w hi ha iu) ux) step
      (ih u x iu ux P base turn pad join)
  constructor
  · intro tree
    refine tree (fun Z => ∃ h, rc_count Q e o h ∧ productLayers d R C h Z) ?_ ?_ ?_
    · intro Z ok
      exact ⟨o,rc_null am_refl,fun P base _ _ _ => base o Z am_refl ok⟩
    · rintro Z ⟨i,hi,path⟩
      exact ⟨i,hi,fun P base turn pad join => turn i Z (path P base turn pad join)⟩
    rintro U V ⟨i,hi,left⟩ ⟨j,hj,right⟩
    obtain ⟨x,sum⟩ := (an_group w).reversible.toProbeSum.total i j
    obtain ⟨y,step⟩ := (an_group w).reversible.toProbeSum.total x e
    obtain ⟨z,next⟩ := (an_group w).reversible.toProbeSum.total y e
    have hy := rc_succ (branch_add w hi hj sum) step
    refine ⟨z,rc_succ hy next,?_⟩
    intro P base turn pad join
    exact join y z U V hy next
      (extend i hi U left j hj x y sum step P base turn pad join)
      (extend j hj V right i hi x y (an_swap w sum) step P base turn pad join)
  rintro ⟨h,_,path⟩
  intro P base turn join
  exact path (fun _ Z => P Z) (fun _ Z _ ok => base Z ok)
    (fun _ Z prev => turn Z prev) (fun _ _ _ _ _ prev => prev)
    (fun _ _ U V _ _ left right => join U V left right)

#print axioms branch_trace_height
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
