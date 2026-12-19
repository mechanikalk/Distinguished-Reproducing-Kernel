import BranchAnswerImage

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

/-- The same two tables suffice for every supplied terminal on every
    base and level. The paired readings agree precisely when the two
    checks give the same answer, even for different terminals. -/
theorem branch_uniform_check (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let signal := fun D (U : X → X → Prop) (F : (X → X → Prop) → Prop) =>
      choose (F (ReadThrough Q U U)) Q D
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    ∃ D, SameViews Q D ∧ ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R →
        ∀ U, level m R U → cells d R (signal D U) ∧
          ∀ F, binary d R F → SameViews Q (signal D U F) ∧
            (cross (paired (signal D U F)) e e ↔ avoids (forbid d R F) U) ∧
            ∀ V, level m R V → ∀ G, binary d R G →
              (equal (paired (signal D U F)) (paired (signal D V G)) ↔
                (avoids (forbid d R F) U ↔ avoids (forbid d R G) V)) := by
  intro equal move stage level stable binary choose signal query target forbid avoids cells
  intro opposite cross paired
  obtain ⟨D,v,bit⟩ := branch_unit_bit w ee back face sq miss
  refine ⟨D,v,?_⟩
  intro d m hd dd R r
  have law := branch_exclusions w ee back face sq miss turn d m hd dd R r
  have faceOf (U : X → X → Prop) (u : level m R U) :=
    ((branch_project w d m hd dd R U).mp u).2
  have read (U : X → X → Prop) (u : level m R U) (F : (X → X → Prop) → Prop)
      (bf : binary d R F) : SameViews Q (signal D U F) ∧
      (cross (paired (signal D U F)) e e ↔ avoids (forbid d R F) U) := by
    have tag := bit _ (bf.2 _ (faceOf U u))
    have pin := (branch_paired_unit w ee back face sq miss d R
      (fun G => G (ReadThrough Q U U)) (fun _ g => g.2 _ (faceOf U u))).2 _ tag.1
    exact ⟨tag.1,pin.2.2.trans (tag.2.1.trans ((law F bf).2.2.1 U u).symm)⟩
  intro U u
  constructor
  · intro F bf i j
    refine ⟨_,faceOf U u,?_⟩
    intro G g same
    exact ((bit _ (bf.2 _ (faceOf U u))).2.2 _ (g.2 _ (faceOf U u))).mpr same i j
  intro F bf
  have a := read U u F bf
  refine ⟨a.1,a.2,?_⟩
  intro V y G g
  have b := read V y G g
  constructor
  · intro eq
    have contact := branch_cross_congr Q e o f _ _ eq e e
    exact a.2.symm.trans (contact.trans b.2)
  intro same
  have uv := ((law F bf).2.2.1 U u).symm.trans (same.trans ((law G g).2.2.1 V y))
  have out := ((bit _ (bf.2 _ (faceOf U u))).2.2 _ (g.2 _ (faceOf V y))).mpr uv
  exact ((branch_paired_reading w ee back face sq miss _ a.1).2.2.2 _ b.1).2.2.mpr (.inl out)

#print axioms branch_uniform_check
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
