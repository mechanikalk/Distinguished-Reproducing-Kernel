import BranchResidualStart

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

/-- The full input reading attains the worst requirement
    over the eligible relations after any given first reading.
    This compares the answer to a supplied check after evaluation. -/
theorem branch_residual_all (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let after := fun d R m S V Y c =>
      ∃ Z, fits d R c Z ∧ visible d R Z ∧ together d R m S V Y Z
    let suppliedVia := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b =>
      ∃ W : ((X → X → Prop) → Prop) → (X → X → Prop) → X → X → Prop,
        ∀ F U, binary d R F → level m S U → level b Q (W F U) ∧
          ∀ G T, binary d R G → level m S T →
            (equal (W F U) (W G T) ↔ (V F U ↔ V G T))
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
    let pinned := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal (Y F) A
    let loss := fun t d R m S V Y j =>
      ∀ k u, rpow_at Q e o t k u →
        (after d R m S V Y u ↔ ¬ ro_less Q e o k j)
    let remaining := fun t d R m S V Y j =>
      rc_count Q e o j ∧ loss t d R m S V Y j
    let universalAt := fun t d R Y b =>
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
        ∀ V, legal d R m S V → suppliedVia d R m S V b → after d R m S V Y b
    ∀ t d z, IntrinsicSum Q e e t → rpow_at Q e o t d z →
      ∀ R M, archive d R z M → ∀ Y j, remaining t d R z Q (pinned M) Y j →
      ∀ i b, rpow_at Q e o t i b →
        (universalAt t d R Y b ↔ SameRow Q i o ∨ ¬ ro_less Q e o i j) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro fits visible together after suppliedVia reflects outputs archive pinned loss
  intro remaining universalAt
  intro t d z two size R M book Y j gap i b power
  have ht := an_sum_axis w am_unit am_unit two
  have see : visible d R M := fun F G f g => (book.2.1 F G f g).mpr
  have pin := branch_residual_pin w ee t d z two size d R M book.1 see
  constructor
  · intro all
    rcases rc_cases (rpow_count power) with zero|⟨k,hk,step⟩
    · exact .inl zero
    have give := (branch_span_supplied w ee face sq miss turn t i b two power
      d R z Q (pinned M) pin.1).mpr (.inl (roc_live w hk step))
    exact .inr ((gap.2 i b power).mp (all d z size Q (views_self Q) _ pin.1 give))
  intro bound a m count S s V ok send
  obtain ⟨pick,select⟩ := branch_uniform_choice w ee back face sq miss turn t a m two count
  rcases bound with zero|high
  · have known := (branch_span_supplied w ee face sq miss turn t i b two power
      d R m S V ok).mp send
    rcases known with pos|all
    · exact (pos zero).elim
    have off : binary m S (fun _ => ¬ Q e e) :=
      ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun no => no ee)⟩
    have live := (select S _ s off).1
    refine ⟨fun _ => Q,fun _ _ => branch_unit_return w b (branch_power_cancel w two power).1,
      fun _ _ _ _ _ _ _ => Iff.rfl,?_⟩
    intro F f
    refine ⟨_,live,?_⟩
    rintro G g _ _ ⟨T,y,pass⟩
    exact (all G T G _ g y g live).mp pass
  have change := (branch_residual_replace w ee back face sq miss turn t i b two power
    d R Y d z size M book.1 see).mpr ((gap.2 i b power).mpr high)
  refine change a m count S s V ok o e i b (rpow_zero ht)
    (an_swap w (((an_group w).reversible.toProbeSum.zero (ra_origin w) i).1)) power
    ((branch_span_zero w ee d R m S V M).mpr ?_)
  intro F f
  have law := branch_fiber_restrict Q e o d R m S V
  have chosen := select S _ s ((law.1.mp ok).1 F f)
  refine ⟨_,chosen.1,?_⟩
  intro G g same yes
  have compare := ok.2 F G f g ((book.2.1 F G f g).mp same)
  have hit : finds m S (V F) := by
    obtain ⟨A,u,good⟩ := yes
    exact ⟨A,u,(compare A u).mpr good⟩
  exact (compare _ chosen.1).mp (chosen.2.1.mpr ((law.2.1 F).mp hit)).2

#print axioms branch_residual_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
