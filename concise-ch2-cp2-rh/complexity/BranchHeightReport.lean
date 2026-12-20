import BranchHeightBit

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

/-- Reading a bit and returning its corresponding child
    have the same height cut. The value of the bit alone controls
    the child. No record of the previous questions is required. -/
theorem branch_height_report (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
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
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → named (W F)
    let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
    let pathAt := fun d R k h Y => flexible k h (binary d R) (offers d R) Y
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let direct := fun d R k W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → P i Y → P i Z →
          (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
          P j V) → P k W
    let accepted := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (C : (((X → X → Prop) → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → C F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let canGive := fun d R m S V C k => ∃ W, direct d R k W ∧ accepted d R m S V C W
    let allInputs := fun (_ : (X → X → Prop) → Prop) => Q e e
    let tagTask := fun (U Z : X → X → Prop)
        (B : (((X → X → Prop) → Prop) → Prop)) F A =>
      (B F ∧ equal U A) ∨ (¬ B F ∧ equal Z A)
    let reports := fun d R B k => ∃ Y, direct d R k Y ∧ reads d R Y B
    ∀ t U Z, level t Q U → level t Q Z → ¬ equal U Z →
      ∀ d R A, level d R A → ∀ B, clear d R B → ∀ k,
        (reports d R B k ↔ canGive d R t Q (tagTask U Z B) allInputs k) ∧
        (reports d R B k ↔ ∃ Y, pathAt d R k k Y ∧ reads d R Y B) := by
  intro equal move stage level stable binary sameOn finds derives clear
  intro blank named enlarge mix probe routes fresh flexible cells supplied
  intro offers pathAt reads direct accepted canGive allInputs tagTask reports
  intro t U Z u z distinct d R A a B test k
  have task := (branch_height_bit w ee t U Z u z distinct d R B test).2
  have paths := branch_height_normalize w ee back face sq miss d R A a k
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨Y,run,read⟩
    let hit := fun T => ∃ F, binary d R F ∧ equal (Y F) T ∧ B F
    let get := fun T x y => (hit T ∧ U x y) ∨ (¬ hit T ∧ Z x y)
    have transfer (T D : X → X → Prop) (eq : equal T D) : hit T → hit D := by
      rintro ⟨F,f,p,yes⟩
      exact ⟨F,f,fun x y => (p x y).trans (eq x y),yes⟩
    have send (T D : X → X → Prop) (eq : equal T D) (x y : X) : get T x y → get D x y := by
      rintro (⟨yes,p⟩|⟨no,q⟩)
      · exact .inl ⟨transfer T D eq yes,p⟩
      exact .inr ⟨fun pos => no (transfer D T (fun i j => (eq i j).symm) pos),q⟩
    have path := branch_fiber_post Q e o k k _ _ Y ((paths Y).2.1.mp run) get
      (fun T D eq x y => ⟨send T D eq x y,send D T (fun i j => (eq i j).symm) x y⟩)
    refine ⟨_,(paths _).2.1.mpr path,?_⟩
    intro F f _
    rcases test.1 F f with yes|no
    · have h : hit (Y F) := ⟨F,f,fun _ _ => Iff.rfl,yes⟩
      have eq : equal U (get (Y F)) := fun _ _ =>
        ⟨fun p => .inl ⟨h,p⟩,fun p => (p.resolve_right (fun q => q.1 h)).2⟩
      exact ⟨branch_change Q e o t Q _ _ u eq,fun _ => .inl ⟨yes,eq⟩⟩
    have neg : ¬ hit (Y F) := by
      rintro ⟨G,g,eq,p⟩
      exact no ((read.2 G F g f eq).mp p)
    have eq : equal Z (get (Y F)) := fun _ _ =>
      ⟨fun q => .inr ⟨neg,q⟩,fun q => (q.resolve_left (fun p => neg p.1)).2⟩
    exact ⟨branch_change Q e o t Q _ _ z eq,fun _ => .inr ⟨no,eq⟩⟩
  · rintro ⟨Y,run,out⟩
    refine ⟨Y,run,test.1,?_⟩
    intro F G f g eq
    have first := (task F f).2 _ ((out F f ee).2 (task F f).1)
    have second := (task G g).2 _ ((out G g ee).2 (task G g).1)
    exact first.trans (Iff.trans
      ⟨fun y x j => (y x j).trans (eq x j),fun y x j => (y x j).trans (eq x j).symm⟩ second.symm)
  · rintro ⟨Y,run,read⟩
    exact ⟨Y,(paths Y).2.1.mp run,read⟩
  rintro ⟨Y,run,read⟩
  exact ⟨Y,(paths Y).2.1.mpr run,read⟩

#print axioms branch_height_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
