import BranchFiberOpposite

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

/-- Compare two duties of one paired record. All checks require
    identical answers on opposites. A witness requires a common hit
    only where both sides succeed. Both tests are exact. -/
theorem branch_fiber_cross (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let verifies := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
        ∀ F, binary d R F → ∀ T, equal (Y F) T → binary m S (check T) ∧
          ∀ A B, level m S A → equal A B → (check T A ↔ V F B)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let resolves := fun d R => ∀ C, clear d R C →
      (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
    let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ R F, SameViews Q R → binary d R F →
        level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
        ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let respectsPair := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (cross (Y F)) (Y G) →
        sameOn m S (V F) (V G)
    let overlap := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (cross (Y F)) (Y G) →
        finds m S (V F) → finds m S (V G) → ∃ A, level m S A ∧ V F A ∧ V G A
    let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let coherent := fun get : (X → X → Prop) → X → X → Prop =>
      ∀ A B, equal A B → equal (get A) (get B)
    let recoversHit := fun d R m S V (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∃ get, coherent get ∧ serves d R m S V (fun F => get (Y F))
    ∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
      ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
      ∀ T V Y, visible d R Y → (∀ F, binary d R F → level c T (Y F)) →
      verifies d R m S V Y →
        (verifies d R m S V (across Y) ↔ respectsPair d R m S V Y) ∧
        (recoversHit d R m S V (across Y) ↔ overlap d R m S V Y) := by
  intro equal move stage level stable binary sameOn visible
  intro verifies finds clear resolves rule opposite cross paired across respectsPair overlap
  intro serves coherent recoversHit
  intro d R resolve m S s pick select b c hb bb T V Y seen bound check
  obtain ⟨live,_,op,seeP,testP⟩ :=
    branch_fiber_compare w ee back face sq miss b c hb bb d R T Y seen bound
  obtain ⟨legalV,hold⟩ := (branch_fiber_verify Q e o d R m S V Y seen).mp check
  constructor
  · have crit := branch_fiber_verify Q e o d R m S V (across Y) seeP
    have pair := branch_paired_reading w ee back face sq miss
    constructor
    · intro ok F G f g same
      exact (crit.mp ok).2 F G f g (((pair _ (live F f)).2.2.2 _ (live G g)).2.2.mpr
        (.inr same))
    intro opLaw
    refine crit.mpr ⟨legalV,?_⟩
    intro F G f g eq
    rcases ((pair _ (live F f)).2.2.2 _ (live G g)).2.2.mp eq with a|a
    · exact hold F G f g a
    exact opLaw F G f g a
  obtain ⟨regularV,hit,_,share,_,recover⟩ := branch_fiber_restrict Q e o d R m S V
  have reg := regularV.mp legalV
  obtain ⟨a,_,clearB⟩ := branch_fiber_boolean Q e o ee d R m S _ reg pick select s
  have clearV : clear d R (fun F => finds m S (V F)) := by
    constructor
    · intro F f
      rcases clearB.1 F f with yes|no
      · exact .inl ((hit F).mpr yes)
      exact .inr (fun y => no ((hit F).mp y))
    exact fun F G f g eq => (hit F).trans ((clearB.2 F G f g eq).trans (hit G).symm)
  have opposite := branch_fiber_opposite Q e o (f := f) d R resolve m S V clearV Y seen op
  have pair := branch_fiber_pair w ee back face sq miss d R m S V Y a live hold clearV.1 opposite
  have law := branch_fiber_common Q e o ee d R resolve m S s pick select _ reg _ seeP testP
  exact (recover _).trans (law.trans ((share _).symm.trans pair))

#print axioms branch_fiber_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
