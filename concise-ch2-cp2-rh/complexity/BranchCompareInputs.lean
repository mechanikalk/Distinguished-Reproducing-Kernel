import BranchScanReport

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

/-- The pool and the product give the same unit answer. The
    pool keeps its entry dependence and loses the supplied form on
    success. The product keeps that form, but after a split the
    dependence of at least one entry cannot be confined to one parent. -/
theorem branch_compare_inputs (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → named (W F)
    let viaTable := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∃ W, supplied d R W ∧ cells d R W ∧
        ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → (B F ↔ B G)
    let viaUnit := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ W, cells d R W ∧ ∀ F, binary d R F → SameViews Q (W F) ∧ (query Q e e (W F) ↔ B F)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let overlay := fun m R B (T : X → X → Prop) i j =>
      T i j ∨ level m R (target Q i j) ∧ avoids B (target Q i j)
    let cover := fun d m R F => overlay m R (forbid d R F) Q
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let codes := fun t d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F →
        (∃ i, within d i ∧ marks t i (W F)) ∧ (finds d R F ↔ ¬ W F e e)) ∧
      ∀ A, level d R A → marks t e (W (equal A))
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let built := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ T, SameViews Q T → P (fun _ => T)) →
        (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
          P (fun F => choose (F A) U V)) →
        (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
    let emptyOn := fun k S (B : ((X → X → Prop) → Prop) → Prop) =>
      ∀ F, binary k S F → (B F ∨ ¬ B F) ∧
        (B F ↔ ¬ finds k S F) ∧ (¬ B F ↔ finds k S F)
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ A, level d R A →
        cells d R (cover d m R) ∧
        (∀ F, binary d R F →
          (named (cover d m R F) ↔ ¬ finds d R F) ∧
          (query Q e e (cover d m R F) ↔ ¬ finds d R F)) ∧
        (viaTable d R (fun F => ¬ finds d R F) ↔ SameRow Q n o) ∧
        (viaUnit d R (fun F => ¬ finds d R F) ↔ SameRow Q n o) ∧
        ∃ M, built d R M ∧ codes t d R M ∧ supplied d R M ∧
          emptyOn d R (fun F => query Q e e (M F)) ∧ (cells d R M ↔ SameRow Q n o) := by
  intro equal move stage level stable binary blank named query cells supplied viaTable viaUnit
  intro finds target avoids forbid overlay cover within marks codes choose built emptyOn
  intro t n d m two power dd R r A a
  have hd := (branch_power_cancel w two power).1
  obtain ⟨M,tree,code⟩ := branch_live_product w ee face sq miss turn t n d two power R r
  have value := branch_read_empty w ee back face sq miss t two d R M code
  have live (F : (X → X → Prop) → Prop) (f : binary d R F) : SameViews Q (M F) := by
    obtain ⟨_,_,mark⟩ := (code.1 F f).1
    exact mark.1
  let B := fun F => ¬ finds d R F
  have dec (F : (X → X → Prop) → Prop) (f : binary d R F) : B F ∨ ¬ B F := by
    obtain ⟨cases,eq,_⟩ := value F f
    rcases cases with p|p
    · exact .inl (eq.mp p)
    exact .inr (fun h => p (eq.mpr h))
  obtain ⟨whole,unit⟩ := branch_table_read w ee back face sq miss d R B dec
  have fixed := branch_empty_fixed w ee t n d two power R r
  refine ⟨branch_overlay_local_cells w ee back face sq miss turn d m hd dd R r A a,
    ?_,whole.trans fixed,unit.symm.trans fixed,M,tree,code,fun F f => .inl (live F f),value,⟨?_,?_⟩⟩
  · intro F f
    have law := branch_overlay_return w ee back face sq miss turn d m hd dd R
      (forbid d R F) Q (views_self Q)
    have queryQ : query Q e e Q := ⟨e,fun _ => Iff.rfl,e,fun _ => Iff.rfl,ee⟩
    have ex := (branch_exclusions w ee back face sq miss turn d m hd dd R r F f).2.2.2.2
    have absent : ¬ finds m R (avoids (forbid d R F)) ↔ ¬ finds d R F :=
      ⟨fun h p => h (ex.mpr p),fun h p => h (ex.mp p)⟩
    exact ⟨law.1.trans absent,((law.2.2.2 Q (views_self Q) e e).2.trans
      ⟨fun h => absent.mp h.1,fun h => ⟨absent.mpr h,queryQ⟩⟩)⟩
  · intro each
    exact fixed.mp (unit.mpr ⟨M,each,fun F f => ⟨live F f,(value F f).2.1⟩⟩)
  intro zero F f i j
  refine ⟨A,a,?_⟩
  intro G g agree
  have leaf := branch_leaf_row w ee d
    (rpow_congr w power (rpow_zero (an_sum_axis w am_unit am_unit two)) am_refl zero) R r
  have same (U : X → X → Prop) (u : level d R U) : F U ↔ G U := by
    have au : equal A U := fun x y =>
      (((leaf A).mp a x y).symm.trans ((leaf U).mp u x y))
    exact (f.1 A U au).symm.trans (agree.trans (g.1 A U au))
  refine tree (fun Y => equal (Y F) (Y G)) (fun _ _ _ _ => Iff.rfl) ?_ ?_ i j
  · intro U T V u _ _
    exact (branch_gate X (F U) (G U) T V T V).2.2 (same U u)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
  exact fun _ _ p q => branch_product_congr (Q:=Q) p q

#print axioms branch_compare_inputs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
