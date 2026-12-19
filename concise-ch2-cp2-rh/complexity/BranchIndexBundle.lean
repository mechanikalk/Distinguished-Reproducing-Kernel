import BranchAppendMark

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

/-- Realize each indexed support by a bundle of initial tables.
    Delete one represented parent at a time. Once no parent remains,
    extra places can repeat the given eligible parent. -/
theorem branch_index_bundle (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let bundle := fun (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) k H =>
      ∀ P : X → (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
        (∀ i j (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) Y,
          rc_count Q e o i → IntrinsicSum Q i e j → L Y → P i D →
          P j (fun F G => D F G ∧ equal (Y F) (Y G))) → P k H
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ d R A, level d R A → ∀ h, rc_count Q e o h →
      ∀ k, rc_count Q e o k → ¬ ro_less Q e o h k →
        ∀ H : (X → X → Prop) → Prop, (∀ U, H U → level d R U) → indexed k H →
          ∃ D, bundle (initial d R) h D ∧
            ∀ F G, binary d R F → binary d R G → D F G → ∀ U, H U → (F U ↔ G U) := by
  intro equal move stage level stable binary fixedAt initial bundle indexed d R A a h hh
  let bit := fun (B : X → X → Prop) (F : (X → X → Prop) → Prop) (_ _ : X) => F B
  have cell (B : X → X → Prop) (b : level d R B) : initial d R (bit B) :=
    ⟨B,b,fun _ _ _ _ same _ _ => same⟩
  refine rc_induct hh (fun i => ∀ k, rc_count Q e o k → ¬ ro_less Q e o i k →
    ∀ H : (X → X → Prop) → Prop, (∀ U, H U → level d R U) → indexed k H →
      ∃ D, bundle (initial d R) i D ∧
        ∀ F G, binary d R F → binary d R G → D F G → ∀ U, H U → (F U ↔ G U)) ?_ ?_
  · intro i io k hk limit H _ idx
    refine ⟨fun _ _ => Q e e,fun _ empty _ => empty i io,?_⟩
    intro F G _ _ _ U u
    obtain ⟨I,_,onto,faith⟩ := idx
    obtain ⟨j,v⟩ := (onto U).mp u
    rcases rc_cases hk with ko|⟨p,hp,step⟩
    · exact ((branch_bounds w j (faith j U v).1).1.2
        (ro_lt_rows w (faith j U v).2.1 am_refl ko)).elim
    exact (limit ((roc_gap w (rc_null io) hk).mpr
      ⟨k,hk,roc_live w hp step,an_swap w ((rc_add_zero w io).mpr am_refl)⟩)).elim
  intro i j hi ih step k hk limit H inside idx
  rcases rc_cases hk with ko|⟨p,hp,pk⟩
  · have zero : ¬ ro_less Q e o i k := fun lt =>
      (branch_bounds w i hi).1.2 (ro_lt_rows w lt am_refl ko)
    obtain ⟨D,prev,read⟩ := ih k hk zero H inside idx
    refine ⟨fun F G => D F G ∧ equal (bit A F) (bit A G),?_,?_⟩
    · exact fun P empty add => add i j D (bit A) hi step (cell A a) (prev P empty add)
    exact fun F G f g same => read F G f g same.1
  have member : ∃ B, H B := by
    obtain ⟨I,full,onto,_⟩ := idx
    obtain ⟨B,b⟩ := full p hp (roc_next w pk)
    exact ⟨B,(onto B).mpr ⟨p,b⟩⟩
  obtain ⟨B,b⟩ := member
  obtain ⟨q,hq,qk,rest⟩ := branch_delete w k hk H idx B b
  have bound : ¬ ro_less Q e o i q := by
    intro low
    rcases ro_total w (rc_self w (rc_succ hi step)) (rc_self w hk) with same|lt|gt
    · exact ro_strict w low (rc_injective w step qk same)
    · exact limit lt
    rcases branch_cut_successor w hi step hq (ro_trans w (roc_next w qk) gt) with qi|qi
    · exact ro_reverse w low qi
    exact ro_strict w low (am_rev qi)
  obtain ⟨D,prev,read⟩ := ih q hq bound (fun U => H U ∧ ¬ equal B U)
    (fun U u => inside U u.1) rest
  have live := inside B b
  refine ⟨fun F G => D F G ∧ equal (bit B F) (bit B G),?_,?_⟩
  · exact fun P empty add => add i j D (bit B) hi step (cell B live) (prev P empty add)
  intro F G f g same U u
  rcases (branch_table_test w ee d R B live).2 U (inside U u) with eq|ne
  · have hit : F B ↔ G B := same.2 e e
    exact (f.1 B U eq).symm.trans (hit.trans (g.1 B U eq))
  exact read F G f g same.1 U ⟨u,ne⟩

#print axioms branch_index_bundle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
