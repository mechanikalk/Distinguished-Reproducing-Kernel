import BranchImageRelation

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

/-- One predicate of the output and a proposed terminal can test
    whether all prohibitions hold exactly when the output retains
    every parent answer. -/
theorem branch_common_check (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let checksAll := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T → ∀ U, level m R U →
          (check T U ↔ avoids (forbid d R F) U)
    let retains := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → sameOn d R F G
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ W, checksAll d m R W ↔ retains d R W := by
  intro equal move stage level stable binary sameOn query target forbid avoids checksAll retains
  intro d m hd dd R r W
  have law := branch_exclusions w ee back face sq miss turn d m hd dd R r
  constructor
  · rintro ⟨check,test⟩ F G f g eq A a
    obtain ⟨lift,up,_⟩ := branch_orientation w ee face turn
    have rt := up A (branch_last Q e o d R A a)
    have u := (branch_root_level w d m hd dd R _ _ rt).mpr a
    have read (H : (X → X → Prop) → Prop) (h : binary d R H)
        (out : equal (W H) (W G)) : check (W G) (lift A) ↔ H A :=
      ((test H h _ out _ u).trans ((law H h).2.2.1 _ u)).trans (h.1 _ _ rt.2)
    exact (read F f eq).symm.trans (read G g (fun _ _ => Iff.rfl))
  intro keep
  refine ⟨fun T U => ∃ G, binary d R G ∧ equal (W G) T ∧ G (ReadThrough Q U U),?_⟩
  intro F f T ft U u
  have read := (law F f).2.2.1 U u
  constructor
  · rintro ⟨G,g,gt,p⟩
    have eq : equal (W G) (W F) := fun i j => (gt i j).trans (ft i j).symm
    have a := ((branch_project w d m hd dd R U).mp u).2
    exact read.mpr ((keep G F g f eq _ a).mp p)
  exact fun p => ⟨F,f,ft,read.mp p⟩

#print axioms branch_common_check
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
