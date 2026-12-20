import BranchTraceStart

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

/-- Any reading below the original depth has positive sign
    and the whole domain consists of contact inputs. A fixed cell
    determining the verdict suffices for this conclusion. -/
theorem branch_trace_short (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let flip := fun (A : X → X → Prop) i j => A j i
    let reportsAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (Z : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (Z F i j ↔ finds d R F)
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
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
        ∀ h W, productLayers d R C h W → ∀ i j, readsExistence d R C W i j →
          ro_less Q e o h n →
            reportsAt d R C W i j ∧ (∀ F, C F → oneSource d R F) ∧ ¬ ro_less Q e o h e := by
  intro equal move stage level stable binary finds blank named off
  intro point basic localCells contact appears takes oneSource flip reportsAt productLayers
  intro readsExistence
  intro t n d two power R r C base inputs h W path i j read low
  obtain ⟨hh,zero⟩ := branch_trace_start w ee d R C h W path
  have tree := (branch_trace_height w d R C W).mpr ⟨h,hh,path⟩
  have member := (branch_sparse_domain w ee back face sq miss turn t n d two power R r).2.2.2.2
  have seen : ∀ A, level d R A → ¬ equal (W off) (W (point A)) := by
    intro A a eq
    obtain ⟨_,_,bad⟩ := (read _ _ base.1 (base.2 A a) (eq i j)).mpr ⟨A,a,fun _ _ => Iff.rfl⟩
    exact bad ee
  have dead : ¬ SameViews Q (W off) :=
    fun v => branch_trace_empty w ee t n d two power R r C base h W path v seen low
  have yes : reportsAt d R C W i j := by
    refine (branch_trace_sign w ee d R C base member W tree i j read).resolve_right ?_
    intro empty
    have pos : W off i j := by
      refine (empty _ base.1).mpr ?_
      rintro ⟨_,_,bad⟩
      exact bad ee
    exact dead ((branch_trace_definite w ee d R C W tree off base.1).1.resolve_right
      (fun no => no i j pos))
  have live (A : X → X → Prop) (a : level d R A) : SameViews Q (W (point A)) := by
    have c := base.2 A a
    exact (branch_trace_definite w ee d R C W tree _ c).1.resolve_right
      (fun no => no i j ((yes _ c).mpr ⟨A,a,fun _ _ => Iff.rfl⟩))
  have only := (branch_trace_presence w ee d R C base inputs W tree live).resolve_left dead
  refine ⟨yes,?_,?_⟩
  · intro F f
    have law := branch_sparse_native w ee back face sq miss turn t n d two power R r F (inputs F f)
    exact ⟨inputs F f,law.1.mp (only F f)⟩
  intro he
  have ho := branch_first w hh he
  have small := (branch_trace_zero w ee t n d two power R r C base inputs).mp
    ⟨W,i,j,zero ho,yes⟩
  have po := rpow_zero (o := o) (an_sum_axis w am_unit am_unit two)
  exact small ((branch_depth_order w t o e n d two po power).mp (ro_lt_rows w low ho am_refl))

#print axioms branch_trace_short
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
