import BranchLocalScan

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

/-- Record the full collection of parent answers on the level reached
    by remembering each of them once. Both directions of the comparison
    and coverage of the entire level are needed for subsequent tests. -/
theorem branch_local_archive (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
    ∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
      ∀ R, SameViews Q R → ∃ Y, archive d R b Y := by
  intro equal move stage level stable binary sameOn fits reflects outputs archive
  intro t n d b two power count R r
  have hd := (branch_power_cancel w two power).1
  obtain ⟨M,_,_,read⟩ := branch_all_answers w ee t n d two power b count R r
  obtain ⟨Z,chain⟩ := branch_input_chain w ee t n d two power R r
  obtain ⟨W,_,path,eq⟩ := branch_support_prefix w ee back face sq miss d hd R Z chain
    d (branch_bounds w d hd).2.1 M
    (fun F G f g h => (read F G f g).mpr (fun A a => h A a (chain.2.2.1 A a)))
  obtain ⟨c,hc,Y,bound,follow⟩ := branch_history w ee face sq miss turn t two d R d W path
  have cb := rpow_congr w hc count am_refl am_refl
  have fitsY : fits d R b Y := fun F f => (branch_level_move w c b cb Q _).mp (bound F f)
  refine ⟨Y,fitsY,(branch_answer_capacity w ee t n d b two power count R r Y ?_).2 fitsY⟩
  intro F G f g same
  have both := follow F G f g same
  exact (read F G f g).mp (fun i j =>
    (eq F f i j).symm.trans ((both i j).trans (eq G g i j)))

#print axioms branch_local_archive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
