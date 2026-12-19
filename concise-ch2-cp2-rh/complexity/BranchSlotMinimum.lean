import BranchSlotExact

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

/-- A single oriented child of each parent suffices to hit every
    successful exclusion test. Conversely a test accepting just one
    parent forces a child of that parent into every hitting set. -/
theorem branch_slot_minimum (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let exclusions := fun d R F => avoids (forbid d R F)
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let hitsWithin := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b =>
      ∃ T : (X → X → Prop) → Prop, (∀ A, T A → level m S A) ∧
        (∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A) ∧
        ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k T
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ b, rc_count Q e o b →
        (hitsWithin d R m R (exclusions d R) b ↔ ¬ ro_less Q e o b d) := by
  intro equal move stage level stable binary finds query target forbid avoids exclusions indexed hitsWithin
  intro t n d m two power dd R r b hb
  have hd := (branch_power_cancel w two power).1
  have catalogue := branch_index_level w ee t n d two power R r
  have law := branch_exclusions w ee back face sq miss turn d m hd dd R r
  constructor
  · rintro ⟨T,valid,hit,k,hk,le,num⟩
    let link := fun A U => T U ∧ equal A (ReadThrough Q U U)
    have total (A : X → X → Prop) (a : level d R A) : ∃ U, link A U := by
      have test := branch_table_test w ee d R A a
      have yes := (law _ test).2.2.2.2.mpr ⟨A,a,fun _ _ => Iff.rfl⟩
      obtain ⟨U,u,p⟩ := hit _ test yes
      exact ⟨U,u,((law _ test).2.2.1 U (valid U u)).mp p⟩
    have reflect (A B U V : X → X → Prop) (u : link A U) (v : link B V)
        (eq : equal U V) : equal A B :=
      fun i j => (u.2 i j).trans ((branch_product_congr (Q:=Q) eq eq i j).trans (v.2 i j).symm)
    obtain ⟨H,size,image⟩ := branch_image_relation w d hd _ catalogue link total
      (fun A B U V _ _ => reflect A B U V)
    have low : ¬ ro_less Q e o k d := by
      refine branch_size_mono w d k hd hk H _ size (branch_wire_close Q e o k T num) ?_
      intro V v
      obtain ⟨A,U,_,u,eq⟩ := image V v
      exact ⟨U,u.1,fun i j => (eq i j).symm⟩
    intro lt
    rcases ro_total w (rc_self w hk) (rc_self w hb) with same|less|more
    · exact low (ro_lt_rows w lt (am_rev same) am_refl)
    · exact low (ro_trans w less lt)
    exact le more
  intro le
  obtain ⟨lift,up,faith⟩ := branch_orientation w ee face turn
  let T := fun U => ∃ A, level d R A ∧ equal (lift A) U
  have live := branch_last Q e o d R
  have child (A : X → X → Prop) (a : level d R A) : level m R (lift A) :=
    (branch_root_level w d m hd dd R _ _ (up A (live A a))).mpr a
  refine ⟨T,?_,?_,d,hd,le,?_⟩
  · rintro U ⟨A,a,eq⟩
    exact branch_change Q e o m R _ _ (child A a) eq
  · intro F f yes
    obtain ⟨A,a,p⟩ := (law F f).2.2.2.2.mp yes
    refine ⟨lift A,⟨A,a,fun _ _ => Iff.rfl⟩,?_⟩
    exact ((law F f).2.2.1 _ (child A a)).mpr ((f.1 _ _ (up A (live A a)).2).mpr p)
  obtain ⟨I,full,onto,compare⟩ := catalogue
  refine ⟨fun i U => ∃ A, I i A ∧ equal (lift A) U,?_,?_,?_⟩
  · intro i hi lt
    obtain ⟨A,a⟩ := full i hi lt
    exact ⟨lift A,A,a,fun _ _ => Iff.rfl⟩
  · intro U
    constructor
    · rintro ⟨A,a,eq⟩
      obtain ⟨i,x⟩ := (onto A).mp a
      exact ⟨i,A,x,eq⟩
    rintro ⟨i,A,x,eq⟩
    exact ⟨A,(onto A).mpr ⟨i,x⟩,eq⟩
  rintro i U ⟨A,x,eq⟩
  obtain ⟨hi,lt,read⟩ := compare i A x
  refine ⟨hi,lt,?_⟩
  rintro j V ⟨B,y,same⟩
  have a := (onto A).mpr ⟨i,x⟩
  have v := (onto B).mpr ⟨j,y⟩
  refine (read j B y).trans ((faith A B (live A a) (live B v)).symm.trans ?_)
  exact ⟨fun h s t => (eq s t).symm.trans ((h s t).trans (same s t)),
    fun h s t => (eq s t).trans ((h s t).trans (same s t).symm)⟩

#print axioms branch_slot_minimum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
