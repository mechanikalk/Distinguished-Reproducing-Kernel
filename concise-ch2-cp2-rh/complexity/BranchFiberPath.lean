import BranchFiberTransfer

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

/-- For any answer relation on the two levels, witness paths are
    exactly paths whose signal admits a common hit at every fiber.
    Record the answers and protect them without changing either count. -/
theorem branch_fiber_path (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → named (W F)
    let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
    let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
    let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, C F → B F ∨ ¬ B F) ∧
      ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
    let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
    let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      (∀ F, C F → named (W F)) ∧
      ∀ F, C F → ∀ i j, ∃ M, S M ∧
        ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
    let flexible := fun k h C L W =>
      ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
        (∀ i a D S V U, fresh D S V → P i a D (enlarge D S V) U → P i a D S U) →
        (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
        (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e b →
          S M → probe D M B →
          P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
          routes D B Y Z V → P j b D S V) → P k h C L W
    let pathAt := fun d R k h Y => flexible k h (binary d R) (offers d R) Y
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let resolves := fun d R => ∀ C, clear d R C →
      (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ R F, SameViews Q R → binary d R F →
        level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
        ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
    let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
      (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
      ∀ A, level m S A → H A ∨ ¬ H A
    let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let common := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A =>
      ∀ G, binary d R G → equal (Y F) (Y G) → finds m S (V G) → V G A
    let shared := fun d R m S V Y =>
      ∀ F, binary d R F → ∃ A, level m S A ∧ common d R m S V Y F A
    let solvesAt := fun d R m S k h V =>
      ∃ W, pathAt d R k h W ∧ serves d R m S V W
    let hasCommon := fun d R m S k h V =>
      ∃ Y, pathAt d R k h Y ∧ shared d R m S V Y
    let hasRecord := fun d R m S k h b V =>
      ∃ Y, pathAt d R k h Y ∧ fits d R b Y ∧ shared d R m S V Y
    let hasReturn := fun d R m S k h c V =>
      ∃ Z, pathAt d R k h Z ∧ fits d R c Z ∧ shared d R m S V (across Z)
    ∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
      ∀ lift, orients lift → ∀ t h b c, IntrinsicSum Q e e t →
        rpow_at Q e o t h b → IntrinsicSum Q b b c → ∀ k V, legal d R m S V →
        (solvesAt d R m S k h V ↔ hasCommon d R m S k h V) ∧
        (hasCommon d R m S k h V ↔ hasRecord d R m S k h b V) ∧
        (hasRecord d R m S k h b V ↔ hasReturn d R m S k h c V) := by
  intro equal move stage level stable binary derives cells blank named supplied offers enlarge mix
  intro probe routes fresh flexible pathAt fits root orients opposite cross paired across sameOn
  intro clear resolves finds rule admissibleAnswers legal serves common shared solvesAt hasCommon
  intro hasRecord hasReturn
  intro d R resolve m S s pick select lift up t h b c two power bb k V legalV
  have one : solvesAt d R m S k h V → hasCommon d R m S k h V := by
    rintro ⟨W,path,ok⟩
    refine ⟨W,path,?_⟩
    intro F f
    refine ⟨_,(ok F f).1,?_⟩
    intro G g eq hit
    exact ((legalV.1 G g).1 _ _ (ok G g).1 (fun i j => (eq i j).symm)).mp ((ok G g).2 hit)
  have twoAt : hasCommon d R m S k h V → hasRecord d R m S k h b V := by
    rintro ⟨W,path,ok⟩
    obtain ⟨Y,run,fit,read⟩ :=
      branch_fiber_trace w ee face sq miss turn t two k h _ _ W path b power
    refine ⟨Y,run,fit,?_⟩
    intro F f
    obtain ⟨A,a,answer⟩ := ok F f
    exact ⟨A,a,fun G g eq => answer G g (read F G f g eq)⟩
  have three : hasRecord d R m S k h b V → hasReturn d R m S k h c V := by
    rintro ⟨Y,path,fit,ok⟩
    obtain ⟨Z,run,room,_,_,faith⟩ := branch_fiber_protect w ee back face sq miss lift up b c
      (branch_power_cancel w two power).1 bb d R k h Y path fit
    refine ⟨Z,run,room,?_⟩
    intro F f
    obtain ⟨A,a,answer⟩ := ok F f
    exact ⟨A,a,fun G g eq => answer G g ((faith F G f g).mp eq)⟩
  have close : hasReturn d R m S k h c V → solvesAt d R m S k h V := by
    rintro ⟨Z,path,room,ok⟩
    have seen := (branch_wire_necessary w ee back face sq miss d R h Z
      ⟨k,Z,path,fun _ _ _ _ => Iff.rfl⟩).1
    obtain ⟨_,_,_,after,test⟩ := branch_fiber_compare w ee back face sq miss b c
      (branch_power_cancel w two power).1 bb d R Q Z seen room
    obtain ⟨get,keep,done⟩ :=
      ((branch_fiber_indexed w ee d R resolve m S s pick select V legalV _ after).1 test).mpr ok
    have run := branch_fiber_post Q e o k h _ _ Z path paired
      (fun A B eq => branch_product_congr (Q:=Q) eq (branch_cross_congr Q e o f A B eq))
    exact ⟨_,branch_fiber_post Q e o k h _ _ _ run get keep,done⟩
  exact ⟨⟨one,fun a => close (three (twoAt a))⟩,
    ⟨twoAt,fun a => one (close (three a))⟩,⟨three,fun a => twoAt (one (close a))⟩⟩

#print axioms branch_fiber_path
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
