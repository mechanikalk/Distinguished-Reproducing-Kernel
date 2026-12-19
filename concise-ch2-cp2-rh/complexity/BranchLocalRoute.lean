import BranchLocalSides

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

/-- Combine the extensions at a question. The selected continuation
    need only agree on its own inputs. When all inputs reach the
    current question we can return the requested table itself. -/
theorem branch_local_route (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let protects := fun d R b (W Z : ((X → X → Prop) → Prop) → X → X → Prop) =>
      fits d R b Z ∧ (∀ F, binary d R F → root (W F) (Z F) ∧ equal (cross (across Z F)) (W F)) ∧
        ∀ F G, binary d R F → binary d R G →
          (equal (across Z F) (across Z G) ↔ equal (W F) (W G))
    let tracks := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
    let stored := fun d R b H V => binary d R H ∧ fits d R b V ∧ tracks d R H V
    let recorded := fun d R b V => ∃ H, stored d R b H V
    let transmitted := fun (lift : ((X → X → Prop) → X → X → Prop)) (V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      across (fun F => lift (V F))
    let clean := fun d R b c (lift : ((X → X → Prop) → X → X → Prop)) (V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      recorded d R b V ∧ protects d R c V (fun F => lift (V F))
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
      L W ∨ derives d R V W
    let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let transit := fun d R b c lift k h L W =>
      ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a S T, rc_count Q e o i → rc_count Q e o a → P i a S (fun _ => T)) →
        (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → clean d R b c lift Y → clean d R b c lift Z → clean d R b c lift V →
          combines d R (transmitted lift Y) (transmitted lift Z) V →
          P i a (put d R S V) U → P j a S U) →
        (∀ i j a x (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e x →
          S M → clean d R b c lift M → reads d R (transmitted lift M) B →
          P i a S Y → P i a S Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j x S V) → P k h L W
    let extendsOn := fun d R b c lift k h (C : (((X → X → Prop) → Prop) → Prop)) T (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      (∃ V, transit d R b c lift k h T V ∧ ∀ F, C F → equal (W F) (V F)) ∧
      ((∀ F, binary d R F → C F) → transit d R b c lift k h T W)
    let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
    ∀ d R b c lift i j a x (C : (((X → X → Prop) → Prop) → Prop)) (T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M (B : (((X → X → Prop) → Prop) → Prop)) E Y Z W,
      rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o a → IntrinsicSum Q a e x →
      (∀ F, C F → binary d R F) → T M → clean d R b c lift M →
      reads d R (transmitted lift M) E → (∀ F, C F → (B F ↔ E F)) →
      extendsOn d R b c lift i a (fun F => C F ∧ B F) T Y →
      extendsOn d R b c lift i a (fun F => C F ∧ ¬ B F) T Z → routes C B Y Z W →
      extendsOn d R b c lift j x C T W := by
  intro equal move stage level stable binary fits root opposite cross paired across protects
  intro tracks stored recorded transmitted clean derives put combines reads transit extendsOn
  intro routes
  intro d R b c lift i j a x C T M B E Y Z W hi step ha next sub m carry test cmp left right law
  obtain ⟨U,u,l⟩ := left.1
  obtain ⟨V,v,r⟩ := right.1
  have key (F : (X → X → Prop) → Prop) (f : C F) :
      (E F → equal (W F) (U F)) ∧ (¬ E F → equal (W F) (V F)) := by
    constructor
    · intro yes
      have p := (cmp F f).mpr yes
      exact fun s t => ((law F f).1 p s t).trans (l F ⟨f,p⟩ s t)
    intro no
    have q : ¬ B F := fun y => no ((cmp F f).mp y)
    exact fun s t => ((law F f).2 q s t).trans (r F ⟨f,q⟩ s t)
  have build (A : ((X → X → Prop) → Prop) → X → X → Prop)
      (rules : ∀ F, binary d R F →
        (E F → equal (A F) (U F)) ∧ (¬ E F → equal (A F) (V F))) :
      transit d R b c lift j x T A :=
    fun P leaf join ask => ask i j a x T M E U V A hi step ha next m carry test
      (u P leaf join ask) (v P leaf join ask) rules
  let choose := fun (p : Prop) (A B : X → X → Prop) s t => (p ∧ A s t) ∨ (¬ p ∧ B s t)
  have gate (F : (X → X → Prop) → Prop) :=
    branch_gate X (E F) (E F) (U F) (V F) (U F) (V F)
  refine ⟨⟨fun F => choose (E F) (U F) (V F),build _ (fun F _ =>
    ⟨(gate F).1,(gate F).2.1⟩),?_⟩,fun all => build W (fun F f => key F (all F f))⟩
  intro F f
  rcases test.1 F (sub F f) with yes|no
  · exact fun s t => ((key F f).1 yes s t).trans ((gate F).1 yes s t).symm
  exact fun s t => ((key F f).2 no s t).trans ((gate F).2.1 no s t).symm

#print axioms branch_local_route
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
