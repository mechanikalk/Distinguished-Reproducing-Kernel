import BranchAllAnswers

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

/-- A detector must contain a full successor interval of distinct
    outputs. The product of unit and doubling factors has precisely
    that interval as its range. -/
theorem branch_detector_size (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let off := fun _ : X → X → Prop => ¬ Q e e
    let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
    let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → SameViews Q (W F)) ∧
      ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
        shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let built := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ T, SameViews Q T → P (fun _ => T)) →
        (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
          P (fun F => choose (F A) U V)) →
        (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let codes := fun t d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F →
        (∃ i, within d i ∧ marks t i (W F)) ∧ (finds d R F ↔ ¬ W F e e)) ∧
      ∀ A, level d R A → marks t e (W (equal A))
    let fills := fun t d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)) ∧
      ∀ i, rc_count Q e o i → ro_less Q e o i b → ∃ F, binary d R F ∧ marks t i (W F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ p, IntrinsicSum Q d e p → ∀ R, SameViews Q R →
        (∀ W, balanced d R W → detects d R W →
          ∃ H, indexed p H ∧ ∀ T, H T → outputs d R W T) ∧
        ∃ W, built d R W ∧ codes t d R W ∧ fills t d R p W ∧ detects d R W ∧ indexed p (outputs d R W) := by
  intro equal move stage level stable binary finds off shuffle balanced detects choose built outputs indexed
  intro within marks codes fills t n d two power p step R r
  have hd := (branch_power_cancel w two power).1
  have below (i : X) (hi : rc_count Q e o i) : ro_less Q e o i p ↔ within d i := by
    constructor
    · intro lt
      refine ⟨hi,?_⟩
      rcases branch_cut_successor w hd step hi lt with low|eq
      · exact ro_reverse w low
      exact fun h => ro_strict w h (am_rev eq)
    intro b
    rcases ro_total w (rc_self w hi) (rc_self w hd) with eq|low|gt
    · exact ro_lt_rows w (roc_next w step) (am_rev eq) am_refl
    · exact ro_trans w low (roc_next w step)
    exact (b.2 gt).elim
  obtain ⟨Z,path⟩ := branch_input_chain w ee t n d two power R r
  constructor
  · intro W law test
    let I := fun i T => within d i ∧ equal (W (Z i)) T
    have cmp := branch_chain_outputs w ee d R Z path W law test
    refine ⟨fun T => ∃ i, I i T,⟨I,?_,fun _ => Iff.rfl,?_⟩,?_⟩
    · exact fun i hi lt => ⟨W (Z i),(below i hi).mp lt,fun _ _ => Iff.rfl⟩
    · rintro i T ⟨bi,u⟩
      refine ⟨bi.1,(below i bi.1).mpr bi,?_⟩
      rintro j U ⟨bj,v⟩
      exact ⟨fun ij x y => (u x y).symm.trans (((cmp i j bi bj).mpr ij x y).trans (v x y)),
        fun h => (cmp i j bi bj).mp (fun x y => (u x y).trans ((h x y).trans (v x y).symm))⟩
    rintro T ⟨i,bi,u⟩
    exact ⟨_,path.1 i bi,u⟩
  obtain ⟨W,tree,tag⟩ := branch_live_product w ee face sq miss turn t n d two power R r
  obtain ⟨test,all,_⟩ := branch_chain_marks w ee t d two hd R W (branch_shuffle w ee d R W tree) tag
  have range : fills t d R p W := by
    constructor
    · intro F f
      obtain ⟨i,b,u⟩ := (tag.1 F f).1
      exact ⟨i,b.1,(below i b.1).mpr b,u⟩
    intro i hi lt
    have b := (below i hi).mp lt
    exact ⟨_,path.1 i b,all Z path i b⟩
  exact ⟨W,tree,tag,range,test,
    branch_index_output w ee t d p two R W W range.1 range.2 (fun _ _ _ _ => Iff.rfl)⟩

/-- Requiring both answers from a common output fixes its exact
    number of possibilities. A product reaching the bound exists. -/
theorem branch_selector_size (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let off := fun _ : X → X → Prop => ¬ Q e e
    let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
    let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → SameViews Q (W F)) ∧
      ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
        shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let built := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ T, SameViews Q T → P (fun _ => T)) →
        (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
          P (fun F => choose (F A) U V)) →
        (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let fills := fun t d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)) ∧
      ∀ i, rc_count Q e o i → ro_less Q e o i b → ∃ F, binary d R F ∧ marks t i (W F)
    let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level d R (get T) ∧ (finds d R F → F (get T))
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ b, rpow_at Q e o t d b → ∀ R, SameViews Q R →
        (∀ W, balanced d R W → detects d R W → selects d R W → indexed b (outputs d R W)) ∧
        ∃ W, built d R W ∧ fills t d R b W ∧ detects d R W ∧ selects d R W ∧ indexed b (outputs d R W) := by
  intro equal move stage level stable binary finds off shuffle balanced detects choose built outputs indexed
  intro marks fills selects t n d two power b db R r
  obtain ⟨Y,y,range,all⟩ := branch_all_answers w ee t n d two power b db R r
  have law := branch_shuffle w ee d R Y y
  have both := (branch_output_witness w ee back face sq miss turn t n d two power R r Y law).mpr all
  have size (W : ((X → X → Prop) → Prop) → X → X → Prop) (ok : balanced d R W)
      (test : detects d R W) (out : selects d R W) : indexed b (outputs d R W) := by
    have exactW := branch_disjoint_inputs w ee d R W ok test out
    exact branch_index_output w ee t d b two R Y W range.1 range.2
      (fun F G f g => (all F G f g).trans (exactW F G f g).symm)
  exact ⟨size,Y,y,range,both.1,both.2,size Y law both.1 both.2⟩

#print axioms branch_detector_size
#print axioms branch_selector_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
