import BranchTraceLocal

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

/-- On inputs with a mark, a positive product entry forces both factors
    to be live and pins the whole product. The two factors then agree
    on exactly the same pairs of such inputs. -/
theorem branch_trace_factors (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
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
    let productAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (ReadThrough Q (W F) (Y F) i j ↔ finds d R F)
    ∀ d R C W Y, takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
      ∀ F G, C F → C G → finds d R F → finds d R G →
        SameViews Q (W F) ∧ SameViews Q (Y F) ∧
        equal (ReadThrough Q (W F) (Y F)) (ReadThrough Q (W G) (Y G)) ∧
        (equal (W F) (W G) ↔ equal (Y F) (Y G)) := by
  intro equal move stage level finds blank named localCells takes productAt
  intro d R C W Y left right i j verdict F G f g x y
  have live (H : (X → X → Prop) → Prop) (h : C H) (p : finds d R H) :
      SameViews Q (W H) ∧ SameViews Q (Y H) := by
    obtain ⟨k,z,a,b,_⟩ := branch_product_contact w ee _ _ (left.2 H h) (right.2 H h)
      i j ((verdict H h).mpr p)
    exact ⟨(left.2 H h).resolve_right (fun no => no i k a),
      (right.2 H h).resolve_right (fun no => no z j b)⟩
  obtain ⟨wf,yf⟩ := live F f x
  obtain ⟨wg,yg⟩ := live G g y
  have same := ((branch_identify w ee (views_product w.1 wf yf)).2 i j
    ((verdict F f).mpr x) _ (views_product w.1 wg yg)).mp ((verdict G g).mpr y)
  refine ⟨wf,yf,same,?_⟩
  constructor
  · intro eq
    have through := branch_product_congr (Q:=Q) eq
      (show equal (Y G) (Y G) from fun _ _ => Iff.rfl)
    exact branch_cancel_table w ee wf yf yg
      (fun u v => (same u v).trans (through u v).symm)
  intro eq
  have through := branch_product_congr (Q:=Q) eq
    (show equal (W G) (W G) from fun _ _ => Iff.rfl)
  exact branch_cancel_table w ee yf wf wg (fun u v =>
    (branch_commute w ee yf wf u v).trans ((same u v).trans
      ((branch_commute w ee wg yg u v).trans (through u v).symm)))

#print axioms branch_trace_factors
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
