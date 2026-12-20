import BranchTraceDecision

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

/-- Independently variable markings force the whole depth.
    A fixed positive cell can report existence on them only when
    there is at most one parent. The opposite sign works throughout. -/
theorem branch_trace_full (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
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
    let reportsAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (Z : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (Z F i j ↔ finds d R F)
    let throughTree := fun d R C => ∃ Z i j, products d R C Z ∧ reportsAt d R C Z i j
    let productLayers := fun d R C h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i Z, SameRow Q i o → takes d R C Z → P i Z) →
        (∀ i Z, P i Z → P i (fun F => flip (Z F))) →
        (∀ i j Z, rc_count Q e o i → IntrinsicSum Q i e j → P i Z → P j Z) →
        (∀ i j U V, rc_count Q e o i → IntrinsicSum Q i e j → P i U → P i V →
          P j (fun F => ReadThrough Q (U F) (V F))) → P h W
    let readsExistence := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (Z : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F G, C F → C G → (Z F i j ↔ Z G i j) → (finds d R F ↔ finds d R G)
    let decidesBy := fun d R C h =>
      ∃ k W i j, ¬ ro_less Q e o h k ∧ productLayers d R C k W ∧ readsExistence d R C W i j
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        (throughTree d R (binary d R) ↔ ¬ ro_less Q e o e d) ∧
        ∀ h, rc_count Q e o h →
          (decidesBy d R (binary d R) h ↔ ¬ ro_less Q e o h n) := by
  intro equal move stage level stable binary finds blank named localCells
  intro takes flip products reportsAt throughTree productLayers readsExistence decidesBy
  intro t n d two power R r
  obtain ⟨base,_,_,pairs,_⟩ := branch_sparse_domain w ee back face sq miss turn t n d two power R r
  have idx := branch_index_level w ee t n d two power R r
  have small := branch_sparse_index w d (level d R) (branch_power_cancel w two power).1 idx
  have noDepth (le : ¬ ro_less Q e o e d) (h : X) (hh : rc_count Q e o h) :
      ¬ ro_less Q e o h n := by
    intro low
    rcases ro_total w (rc_self w (rc_null am_refl)) (rc_self w hh) with eq|lt|gt
    · exact le ((branch_depth_order w t o e n d two
        (rpow_zero (an_sum_axis w am_unit am_unit two)) power).mp (ro_lt_rows w low (am_rev eq) am_refl))
    · exact le ((branch_depth_order w t o e n d two
        (rpow_zero (an_sum_axis w am_unit am_unit two)) power).mp (ro_trans w lt low))
    exact branch_lower w (rc_null am_refl) hh
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) h).1 gt
  constructor
  · constructor
    · intro test
      refine small.mp ?_
      intro A B a b
      exact branch_trace_obstruction w ee d R _ base (fun _ h => h) test A B a b
        ((pairs A a).2.2 B b).1
    intro le
    obtain ⟨W,i,j,ok,read⟩ := (branch_trace_zero w ee t n d two power R r _ base (fun _ h => h)).mpr le
    exact ⟨W,i,j,fun _ leaf _ _ => leaf _ ok,read⟩
  intro h hh
  have test := branch_trace_decision w ee back face sq miss turn t n d two power R r
    _ base (fun _ f => f) h hh
  refine test.trans ⟨?_,fun le => .inl le⟩
  rintro (room|⟨_,one⟩)
  · exact room
  have all := (branch_sparse_domain w ee back face sq miss turn t n d two power R r).2.2.1
  refine noDepth (small.mp ?_) h hh
  intro A B a b
  have fld := (pairs A a).2.2 B b
  exact all _ (one _ fld.1) A B a b (.inl (fun _ _ => Iff.rfl)) (.inr (fun _ _ => Iff.rfl))

#print axioms branch_trace_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
