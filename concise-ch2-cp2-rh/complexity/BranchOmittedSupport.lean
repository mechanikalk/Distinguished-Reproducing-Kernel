import BranchFullCapacity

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

theorem branch_omitted_support (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let supports := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        (∀ U, level d R U → H U → (F U ↔ G U)) → equal (W F) (W G)
    let tracks := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
    let covered := fun d R h W => ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧
      supports d R H W ∧ ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k H
    ∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d → rc_count Q e o p →
      IntrinsicSum Q p e d → ∀ R A, level d R A → ∀ W, tracks d R (fun U => ¬ equal A U) W →
        covered d R p W ∧ supports d R (level d R) W ∧
        (SameRow Q p o → initial d R W) ∧ (SameRow Q p e → initial d R W) := by
  intro equal move stage level stable binary fixedAt initial indexed supports tracks covered
  intro t n d p two power _ step R A a W trace
  obtain ⟨q,hq,next,I,full,onto,faith⟩ := branch_omit w ee t n d two power R A a
  have pq := rc_injective w step next am_refl
  let H := fun U => level d R U ∧ ¬ equal A U
  have one := branch_table_test w ee d R A a
  have test : binary d R H := by
    constructor
    · intro U V uv
      have h := one.1 U V uv
      exact ⟨fun u => ⟨branch_change Q e o d R U V u.1 uv,fun v => u.2 (h.mpr v)⟩,
        fun v => ⟨branch_change Q e o d R V U v.1 (fun i j => (uv i j).symm),
          fun u => v.2 (h.mp u)⟩⟩
    intro U u
    rcases one.2 U u with yes|no
    · exact .inr (fun h => h.2 yes)
    exact .inl ⟨u,no⟩
  have track : supports d R H W :=
    fun F G f g same => (trace F G f g).mpr (fun U u ne => same U u ⟨u,ne⟩)
  refine ⟨⟨H,test,fun _ h => h.1,track,q,hq,fun lt => ro_strict w lt pq,I,full,onto,faith⟩,
    fun F G f g same => (trace F G f g).mpr (fun U u _ => same U u u),?_,?_⟩
  · intro po
    have qo := am_trans (am_rev pq) po
    refine ⟨A,a,?_⟩
    intro F G f g _
    apply track F G f g
    intro U _ h
    obtain ⟨i,z⟩ := (onto U).mp h
    obtain ⟨hi,lt,_⟩ := faith i U z
    exact ((branch_bounds w i hi).1.2 (ro_lt_rows w lt am_refl qo)).elim
  intro pe
  have qe := am_trans (am_rev pq) pe
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  obtain ⟨B,b⟩ := full o (rc_null am_refl) (ro_lt_rows w (roc_next w oe) am_refl (am_rev qe))
  have member := (onto B).mpr ⟨o,b⟩
  refine ⟨B,member.1,?_⟩
  intro F G f g same
  apply track F G f g
  intro U _ h
  obtain ⟨i,z⟩ := (onto U).mp h
  obtain ⟨hi,lt,pin⟩ := faith i U z
  have ub := (pin o B b).mp (branch_first w hi (ro_lt_rows w lt am_refl qe))
  exact (f.1 U B ub).trans (same.trans (g.1 U B ub).symm)

#print axioms branch_omitted_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
