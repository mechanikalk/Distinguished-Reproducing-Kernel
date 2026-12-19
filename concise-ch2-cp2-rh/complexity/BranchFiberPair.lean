import BranchCarrierTest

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

/-- A paired record admits a common eligible witness on each fiber
    exactly when every two successful inputs with opposite records
    share an eligible hit. The witness must work only on successful
    inputs. An empty fiber of successes allows any eligible table. -/
theorem branch_fiber_pair (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    ∀ d R m S (V : ((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))
        (Y : ((X → X → Prop) → Prop) → X → X → Prop),
      (∃ A, level m S A) →
      (∀ F, binary d R F → SameViews Q (Y F)) →
      (∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → sameOn m S (V F) (V G)) →
      (∀ F, binary d R F → finds m S (V F) ∨ ¬ finds m S (V F)) →
      (∀ F, binary d R F →
        (∃ G, binary d R G ∧ equal (cross (Y F)) (Y G) ∧ finds m S (V G)) ∨
        ¬ (∃ G, binary d R G ∧ equal (cross (Y F)) (Y G) ∧ finds m S (V G))) →
      ((∀ F, binary d R F → ∃ A, level m S A ∧
          ∀ G, binary d R G → equal (across Y F) (across Y G) → finds m S (V G) → V G A) ↔
        ∀ F G, binary d R F → binary d R G → equal (cross (Y F)) (Y G) →
          finds m S (V F) → finds m S (V G) → ∃ A, level m S A ∧ V F A ∧ V G A) := by
  intro equal move stage level stable binary sameOn opposite cross paired across finds
  intro d R m S V Y eligible live respects decideHit decideOpp
  have pair (F G : (X → X → Prop) → Prop) (f : binary d R F) (g : binary d R G) :
      equal (across Y F) (across Y G) ↔ equal (Y F) (Y G) ∨ equal (cross (Y F)) (Y G) :=
    ((branch_paired_reading w ee back face sq miss _ (live F f)).2.2.2 _ (live G g)).2.2
  constructor
  · intro common F G f g opp hitF hitG
    obtain ⟨A,a,works⟩ := common F f
    exact ⟨A,a,works F f (fun _ _ => Iff.rfl) hitF,
      works G g ((pair F G f g).mpr (.inr opp)) hitG⟩
  intro share F f
  have enough (A : X → X → Prop) (a : level m S A) (here : finds m S (V F) → V F A)
      (there : ∀ G, binary d R G → equal (cross (Y F)) (Y G) → finds m S (V G) → V G A) :
      ∀ G, binary d R G → equal (across Y F) (across Y G) → finds m S (V G) → V G A := by
    intro G g eq hit
    rcases (pair F G f g).mp eq with same|opp
    · have agree := respects F G f g same
      obtain ⟨U,u,p⟩ := hit
      exact (agree A a).mp (here ⟨U,u,(agree U u).mpr p⟩)
    exact there G g opp hit
  rcases decideOpp F f with ⟨H,h,flip,hitH⟩|none
  · have both : ∃ A, level m S A ∧ (finds m S (V F) → V F A) ∧ V H A := by
      rcases decideHit F f with hit|miss
      · obtain ⟨A,a,p,q⟩ := share F H f h flip hit hitH
        exact ⟨A,a,fun _ => p,q⟩
      obtain ⟨A,a,q⟩ := hitH
      exact ⟨A,a,fun p => (miss p).elim,q⟩
    obtain ⟨A,a,p,q⟩ := both
    refine ⟨A,a,enough A a p ?_⟩
    intro G g opp _
    have eq : equal (Y H) (Y G) := fun i j => (flip i j).symm.trans (opp i j)
    exact (respects H G h g eq A a).mp q
  have one : ∃ A, level m S A ∧ (finds m S (V F) → V F A) := by
    rcases decideHit F f with ⟨A,a,p⟩|miss
    · exact ⟨A,a,fun _ => p⟩
    obtain ⟨A,a⟩ := eligible
    exact ⟨A,a,fun p => (miss p).elim⟩
  obtain ⟨A,a,p⟩ := one
  exact ⟨A,a,enough A a p (fun G g opp hit => (none ⟨G,g,opp,hit⟩).elim)⟩

#print axioms branch_fiber_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
