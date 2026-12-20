import BranchExecuteCombine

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

/-- For fixed visible finite readings, common answers are necessary
    and sufficient for returning an answer from just those two values.
    The paths can be grafted with this same decoder at their leaves. -/
theorem branch_execute_direct (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
      (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
      ∀ A, level m S A → H A ∨ ¬ H A
    let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let together := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ U, level m S U ∧ ∀ G, binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → finds m S (V G) → V G U
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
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
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → named (W F)
    let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
    let pathAt := fun d R k h Y => flexible k h (binary d R) (offers d R) Y
    let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let agrees := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → equal (Y F) (W F)
    let respects := fun (H : (X → X → Prop) → (X → X → Prop) → X → X → Prop) =>
      ∀ A B U V, equal A B → equal U V → equal (H A U) (H B V)
    let directAnswer := fun d R m S V (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∃ H, respects H ∧ serves d R m S V (fun F => H (Y F) (W F)) ∧
        ∀ k h, pathAt d R k h W → ∀ l q T, pathAt d R l q T → agrees d R T Y →
          ∀ x y, IntrinsicSum Q l k x → IntrinsicSum Q q h y →
            pathAt d R x y (fun F => H (T F) (W F)) ∧
            serves d R m S V (fun F => H (T F) (W F))
    ∀ t n d z, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d z →
      ∀ R, SameViews Q R → ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
      ∀ V, legal d R m S V → ∀ i b Y, rpow_at Q e o t i b → fits d R b Y → visible d R Y →
      ∀ h c W, rpow_at Q e o t h c → fits d R c W → visible d R W →
        (together d R m S V Y W ↔ directAnswer d R m S V Y W) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro fits visible together derives blank named enlarge mix probe routes
  intro fresh flexible cells supplied offers pathAt serves agrees respects directAnswer
  intro t n d z two power count R r a m pa S base V ok i b Y pi y seeY h c W size fit seen
  constructor
  · intro both
    obtain ⟨s,sum⟩ := (an_group w).reversible.toProbeSum.total i h
    have hs := branch_add w (rpow_count pi) (rpow_count size) sum
    obtain ⟨u,_,ph,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hs
    obtain ⟨_,pack,left,right,rect,_⟩ := branch_span_product w ee back face sq miss turn
      t i b h c s u two pi size sum ph
    obtain ⟨A,book⟩ := branch_span_archive w ee t n d z two power count R r
    have resolve := branch_local_resolve w ee back face sq miss turn t d z two count R A book
    obtain ⟨pick,select⟩ := branch_uniform_choice w ee back face sq miss turn t a m two pa
    obtain ⟨get,keep,good⟩ := branch_execute_decode w ee b c u pack left right rect d R
      resolve m S base pick select V ok Y W y seeY fit seen both
    obtain ⟨H,stableH,same⟩ := branch_execute_extend Q e o b c u pack left right rect get keep
    have answer : serves d R m S V (fun F => H (Y F) (W F)) :=
      branch_execute_change Q e o d R m S V ok _ _ good
        (fun F x i j => (same _ _ (y F x) (fit F x) i j).symm)
    refine ⟨H,stableH,answer,?_⟩
    intro k depthW run l q T path ag x result total add
    exact ⟨branch_execute_graft w l q _ _ T path k depthW W run H stableH x result total add,
      branch_execute_change Q e o d R m S V ok _ _ answer
        (fun F f => stableH _ _ _ _ (fun i j => (ag F f i j).symm) (fun _ _ => Iff.rfl))⟩
  rintro ⟨H,keep,answer,_⟩ F f
  refine ⟨H (Y F) (W F),(answer F f).1,?_⟩
  intro G g eqY eqW hit
  have same := keep _ _ _ _ eqY eqW
  exact ((ok.1 G g).1 _ _ (answer G g).1 (fun i j => (same i j).symm)).mp ((answer G g).2 hit)

#print axioms branch_execute_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
