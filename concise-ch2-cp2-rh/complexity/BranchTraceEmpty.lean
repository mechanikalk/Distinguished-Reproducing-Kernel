import BranchTraceShadow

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

/-- A live table on the empty input that differs from every
    singleton requires the original branching depth. Transposes
    can occur between any two products. -/
theorem branch_trace_empty (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let seesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ A, level d R A → ¬ equal (W off) (W (point A))
    let flip := fun (A : X → X → Prop) i j => A j i
    let productLayers := fun d R C h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i Z, SameRow Q i o → takes d R C Z → P i Z) →
        (∀ i Z, P i Z → P i (fun F => flip (Z F))) →
        (∀ i j Z, rc_count Q e o i → IntrinsicSum Q i e j → P i Z → P j Z) →
        (∀ i j U V, rc_count Q e o i → IntrinsicSum Q i e j → P i U → P i V →
          P j (fun F => ReadThrough Q (U F) (V F))) → P h W
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ C, basic d R C →
        ∀ h W, productLayers d R C h W → SameViews Q (W off) → seesPoints d R W →
          ¬ ro_less Q e o h n := by
  intro equal move stage level blank named off point basic localCells
  intro takes seesPoints flip productLayers
  intro t n d two power R r C base h W path live sees low
  obtain ⟨V,tree,hit,read⟩ := (branch_trace_shadow w ee d R C base h W path).2 live
  obtain ⟨hh,expand⟩ := branch_expand_layers w t two d R h V tree
  obtain ⟨m,_,size,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hh
  obtain ⟨k,_,step,run⟩ := expand m size
  obtain ⟨H,test,_,keep,l,hl,le,count⟩ := (branch_join_support w ee d R k V run).2 m step
  have all (A : X → X → Prop) (a : level d R A) : H A := by
    refine (test.2 A a).resolve_right ?_
    intro no
    have p := branch_table_test w ee d R A a
    have same := keep off (point A) ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩ p
      (fun B _ x => ⟨fun bad => (bad ee).elim,fun ab => (no ((test.1 A B ab).mpr x)).elim⟩)
    have eq := read _ p ((same e e).mp hit) A a (fun _ _ => Iff.rfl)
    exact sees A a eq
  have hd := (branch_power_cancel w two power).1
  have hm := (branch_power_cancel w two size).1
  have bound := branch_size_mono w d l hd hl _ _ (branch_index_level w ee t n d two power R r)
    count all
  have short := (branch_depth_order w t h m n d two size power).mp low
  rcases ro_total w (rc_self w hl) (rc_self w hm) with eq|lt|gt
  · exact bound (ro_lt_rows w short (am_rev eq) am_refl)
  · exact bound (ro_trans w lt short)
  exact le gt

#print axioms branch_trace_empty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
