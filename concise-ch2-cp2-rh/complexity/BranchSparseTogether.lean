import BranchSparseLimits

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

/-- For inputs represented by contacts with one supplied table
    a single crossing both answers every later question and gives
    a child on success. Whichever child represents each parent,
    neither the orientation nor any route is required by the decoder
    to recover the parent. -/
theorem branch_sparse_together (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let unpack := fun (T : X → X → Prop) => cross (paired T)
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let answersAny := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → appears d R F (unpack (W F))
    let saysYes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, C F → C G → equal (unpack (W F)) (unpack (W G)) → (finds d R F ↔ finds d R G)
    let reserve := fun (A T : X → X → Prop) i j => T i j ∨ blank T ∧ A i j
    let sendsChild := fun d m R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop)
        (get : (X → X → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ T, equal (unpack (W F)) T → level m R (get T) ∧
        (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      IntrinsicSum Q d d m → ∀ R, SameViews Q R → ∀ lift, orients lift →
        takes d R (oneSource d R) (stream d R lift) ∧
        answersAny d R (oneSource d R) (stream d R lift) ∧
        saysYes d R (oneSource d R) (stream d R lift) ∧
        ∀ A, level d R A →
          sendsChild d m R (oneSource d R) (stream d R lift) (fun T => lift (reserve A T)) := by
  intro equal move stage level stable binary finds opposite cross paired
  intro query target forbid avoids blank named root orients stream localCells
  intro unpack contact appears takes answersAny saysYes reserve sendsChild oneSource
  intro t n d m two power dd R r lift up
  have hd := (branch_power_cancel w two power).1
  obtain ⟨_,base,thin,_⟩ := branch_sparse_domain w ee back face sq miss turn t n d two power R r
  have control := branch_sparse_decision w ee back face sq miss turn t n d two power R r
    (oneSource d R) base (fun _ f => f.1)
  obtain ⟨route,checks,report⟩ := control.2.2 thin lift up
  refine ⟨route,checks,report,?_⟩
  intro A a F h T eq
  have one := thin F h
  have via := branch_sparse_read w ee back face sq miss d R lift up F
  have data := branch_sparse_native w ee back face sq miss turn t n d two power R r F h.1
  obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
  obtain ⟨b,found,_⟩ := rule R F r h.1
  have chosen : level d R (reserve A T) ∧ (finds d R F → F (reserve A T)) := by
    rcases h.1.2 _ b with x|no
    · have atB := (via.1 _ b x one).2
      have same : equal (pick R F) T :=
        fun i j => (atB i j).symm.trans (eq i j)
      obtain ⟨j,hit⟩ := (branch_identify w ee (branch_last Q e o d R _ b)).1
      have backTo : equal (pick R F) (reserve A T) := by
        intro i k
        refine ⟨fun z => .inl ((same i k).mp z),?_⟩
        rintro (z|z)
        · exact (same i k).mpr z
        exact (z.1 e j ((same e j).mp hit)).elim
      exact ⟨branch_change Q e o d R _ _ b backTo,fun _ => (h.1.1 _ _ backTo).mp x⟩
    have empty := data.2.2.1.mpr (fun yes => no (found.mpr yes))
    have z : ∀ i j, ¬ T i j := fun i j v =>
      empty i j (((via.2 i j).mp ((eq i j).mpr v)).2)
    have same : equal A (reserve A T) := by
      intro i j
      refine ⟨fun p => .inr ⟨z,p⟩,?_⟩
      rintro (p|p)
      · exact (z i j p).elim
      exact p.2
    exact ⟨branch_change Q e o d R _ _ a same,fun y => (no (found.mpr y)).elim⟩
  have child := up.1 _ (branch_last Q e o d R _ chosen.1)
  have u := (branch_root_level w d m hd dd R _ _ child).mpr chosen.1
  have test := branch_exclusions w ee back face sq miss turn d m hd dd R r F h.1
  exact ⟨u,fun yes => (test.2.2.1 _ u).mpr
    ((h.1.1 _ _ child.2).mpr (chosen.2 (test.2.2.2.2.mp yes)))⟩

#print axioms branch_sparse_together
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
