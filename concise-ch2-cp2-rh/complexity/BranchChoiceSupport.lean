import BranchRestrictedChoice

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

/-- At most one unseen parent is both sufficient and necessary for
    constructing an accepted witness on every positive input. Even
    the weaker demand that two indistinguishable positive inputs
    merely share a candidate has the same sharp threshold. -/
theorem branch_choice_support (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let seen := fun d R (H : (X → X → Prop) → Prop) (B C : X → Prop) =>
      ∀ j, level d R (target Q e j) → H (target Q e j) → (B j ↔ C j)
    let thin := fun d R (H : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → ¬ H A → ¬ H B → equal A B
    let constructs := fun d m R H =>
      ∃ W : (X → Prop) → X → X → Prop,
        ∀ B, binary m R (avoids B) →
          level m R (W B) ∧ (finds m R (avoids B) → avoids B (W B)) ∧
          ∀ C, binary m R (avoids C) → seen d R H B C → equal (W B) (W C)
    let single := fun m R (B : X → Prop) =>
      binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
      ∀ U, level m R U → (∃ j, query Q e j U) ∧
        ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
    let compatible := fun d m R H =>
      ∀ B C, single m R B → single m R C →
        finds m R (avoids B) → finds m R (avoids C) → seen d R H B C →
          ∃ U, level m R U ∧ avoids B U ∧ avoids C U
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ H, binary d R H →
        (constructs d m R H ↔ thin d R H) ∧
        (compatible d m R H ↔ thin d R H) := by
  intro equal move stage level stable binary finds query target avoids seen thin constructs single compatible
  intro t n d m two power dd R r H ok
  have hd := (branch_power_cancel w two power).1
  have force : compatible d m R H → thin d R H := by
    intro both A Z a z noA noZ
    obtain ⟨_,_,_,release⟩ := branch_one_survivor w ee back face sq miss turn d m hd dd R r
    obtain ⟨B,b,x,p,left⟩ := release A a
    obtain ⟨C,c,y,q,right⟩ := release Z z
    have same : seen d R H B C := fun j v h =>
      (left H ok.1 noA j v h).symm.trans (right H ok.1 noZ j v h)
    obtain ⟨U,u,bh,ch⟩ := both B C b c x y same
    exact fun i j => ((p U u).mp bh i j).trans ((q U u).mp ch i j).symm
  have share : constructs d m R H → compatible d m R H := by
    rintro ⟨W,sel⟩ B C b c x y cmp
    have eq := (sel B b.1).2.2 C c.1 cmp
    exact ⟨_,(sel B b.1).1,(sel B b.1).2.1 x,(c.1.1 _ _ eq).mpr ((sel C c.1).2.1 y)⟩
  have build : thin d R H → constructs d m R H := by
    intro small
    let free := fun (B : X → Prop) (A : X → X → Prop) => ∀ j, B j → ¬ A e j
    obtain ⟨select,pick⟩ := branch_restricted_choice w ee back face sq miss turn t n d two power
      R r H ok small
    obtain ⟨lift,up,name⟩ := branch_orientation w ee face turn
    obtain ⟨read,all⟩ := branch_earlier_answers w ee back face sq miss turn
    have law := all d m hd dd R
    refine ⟨fun B => lift (select (free B)),?_⟩
    intro B b
    obtain ⟨a,win,cmp⟩ := pick (free B) ((law B).1.mp b)
    have ha := branch_last Q e o d R _ a
    have z := up _ ha
    refine ⟨(branch_root_level w d m hd dd R _ _ z).mpr a,?_,?_⟩
    · intro good
      have p := win ((law B).2.1.mp good)
      exact ((read B).2.2 _ z.1).mpr (((read B).1 _ _ z.2).mpr p)
    intro C c same
    have hc := (law C).1.mp c
    exact (name _ _ ha (branch_last Q e o d R _ (pick _ hc).1)).mpr
      (cmp _ hc ((law B).2.2 C H ok.1 same))
  exact ⟨⟨fun sel => force (share sel),build⟩,force,fun small => share (build small)⟩

#print axioms branch_choice_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
