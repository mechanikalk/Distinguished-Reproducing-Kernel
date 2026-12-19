import BranchDirectPair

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

/-- A run with local tests admits a question tree of the same
    question budget agreeing on the given context. A test is extended
    by rejection outside the context in which it is asked. -/
theorem branch_local_history (Q : X → X → Prop) (e o : X) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
    let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, C F → B F ∨ ¬ B F) ∧
      ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
    let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
    let adaptive := fun k h C L W =>
      ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
        (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
        (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e b →
          S M → probe D M B →
          P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
          routes D B Y Z V → P j b D S V) → P k h C L W
    let asks := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, SameRow Q j o → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    ∀ d R k h C L W, adaptive k h C L W →
      (∀ F, binary d R F → C F ∨ ¬ C F) →
      ∃ V, asks d R h V ∧ ∀ F, binary d R F → C F → equal (V F) (W F) := by
  intro equal move stage level stable binary enlarge mix probe routes adaptive asks
  intro d R k h C L W run
  refine run (fun _ a D _ U => (∀ F, binary d R F → D F ∨ ¬ D F) →
    ∃ V, asks d R a V ∧ ∀ F, binary d R F → D F → equal (V F) (U F)) ?_ ?_ ?_
  · intro i a D S T _ ha _
    refine ⟨fun _ => T,?_,fun _ _ _ _ _ => Iff.rfl⟩
    refine rc_induct ha (fun b => asks d R b (fun _ => T)) ?_ ?_
    · exact fun b bo _ leaf _ => leaf b T bo
    intro b c hb prev step P leaf ask
    have shorter := prev P leaf ask
    exact ask b c (fun _ => Q e e) _ _ (fun _ => T) hb step
      (fun _ _ => .inl ee) shorter shorter (fun _ _ =>
        ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩)
  · intro i j a D S Y Z V U _ _ _ _ _ ih
    exact ih
  intro i j a b D S M B Y Z V _ _ ha step _ test left right law dec
  let B' := fun F => D F ∧ B F
  have yes : ∀ F, binary d R F → B' F ∨ ¬ B' F := by
    intro F f
    rcases dec F f with hit|miss
    · rcases test.1 F hit with p|q
      · exact .inl ⟨hit,p⟩
      exact .inr (fun h => q h.2)
    exact .inr (fun h => miss h.1)
  have no : ∀ F, binary d R F → (D F ∧ ¬ B F) ∨ ¬ (D F ∧ ¬ B F) := by
    intro F f
    rcases dec F f with hit|miss
    · rcases test.1 F hit with p|q
      · exact .inr (fun h => h.2 p)
      exact .inl ⟨hit,q⟩
    exact .inr (fun h => miss h.1)
  obtain ⟨Y',yl,ye⟩ := left yes
  obtain ⟨Z',zr,ze⟩ := right no
  let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
  let V' := fun F => choose (B' F) (Y' F) (Z' F)
  have gate (F : (X → X → Prop) → Prop) :
      (B' F → equal (V' F) (Y' F)) ∧ (¬ B' F → equal (V' F) (Z' F)) := by
    have cmp := branch_gate X (B' F) (B' F) (Y' F) (Z' F) Q Q
    exact ⟨cmp.1,cmp.2.1⟩
  refine ⟨V',fun P leaf ask => ask a b B' Y' Z' V' ha step yes (yl P leaf ask)
    (zr P leaf ask) (fun F _ => gate F),?_⟩
  intro F f hit u v
  rcases test.1 F hit with p|q
  · exact ((gate F).1 ⟨hit,p⟩ u v).trans
      ((ye F f ⟨hit,p⟩ u v).trans ((law F hit).1 p u v).symm)
  exact ((gate F).2 (fun h => q h.2) u v).trans
    ((ze F f ⟨hit,q⟩ u v).trans ((law F hit).2 q u v).symm)

#print axioms branch_local_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
