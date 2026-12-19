import BranchWireRecode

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

/-- Distinct singleton inputs need distinct records to supply a
    witness. Detecting failure as well requires another record.
    Checking every terminal requires all parent answer patterns. -/
theorem branch_wire_lower (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
    let sends := fun d R (S : ((X → X → Prop) → Prop)) W =>
      ∃ Y : (((X → X → Prop) → Prop) → X → X → Prop), (∀ F, binary d R F → represented S (Y F)) ∧
        derives d R Y W
    let fitsSize := fun d R k W => ∃ S, indexed k S ∧ sends d R S W
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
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
    let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level m R (get T) ∧
          (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
    ∀ t n d m j b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      IntrinsicSum Q d d m → IntrinsicSum Q d e j → rpow_at Q e o t d b →
      ∀ R, SameViews Q R → ∀ k W, rc_count Q e o k → fitsSize d R k W →
        (produces d m R W → ¬ ro_less Q e o k d ∧
          (separates d R W → ¬ ro_less Q e o k j)) ∧
        (checksAll d m R W → ¬ ro_less Q e o k b) := by
  intro equal move stage level stable binary indexed derives represented sends fitsSize
  intro finds off separates query target forbid avoids checksAll produces
  intro t n d m j b two power dd step count R r k W hk
  rintro ⟨S,idx,Y,bound,read⟩
  have hd := (branch_power_cancel w two power).1
  have room := branch_wire_close Q e o k S idx
  have place (F : (X → X → Prop) → Prop) (f : binary d R F)
      (T : X → X → Prop) (eq : equal (Y F) T) : represented S T := by
    obtain ⟨U,u,hit⟩ := bound F f
    exact ⟨U,u,fun i j => (eq i j).symm.trans (hit i j)⟩
  constructor
  · intro out
    obtain ⟨get,rule⟩ := (branch_lift_output w ee back face sq miss turn d m hd dd R r W).mp out
    have single (A : X → X → Prop) (a : level d R A) := branch_table_test w ee d R A a
    have found (A : X → X → Prop) (a : level d R A) : finds d R (equal A) :=
      ⟨A,a,fun _ _ => Iff.rfl⟩
    have distinct (A B : X → X → Prop) (a : level d R A) (v : level d R B)
        (eq : equal (Y (equal A)) (Y (equal B))) : equal A B := by
      have same := read _ _ (single A a) (single B v) eq
      have x := (rule _ (single A a) _ same).2 (found A a)
      have y := (rule _ (single B v) (W (equal B)) (fun _ _ => Iff.rfl)).2 (found B v)
      exact fun i j => (x i j).trans (y i j).symm
    have catalogue := branch_index_level w ee t n d two power R r
    obtain ⟨H,size,hit⟩ := branch_distinct_images w d hd _ catalogue (fun A => Y (equal A)) distinct
    have sub (T : X → X → Prop) (u : H T) : represented S T := by
      obtain ⟨A,a,eq⟩ := hit T u
      exact place _ (single A a) T eq
    refine ⟨branch_size_mono w d k hd hk H _ size room sub,?_⟩
    intro sep
    have blank : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
    have fresh (T : X → X → Prop) (u : H T) (z : equal (Y off) T) : False := by
      obtain ⟨A,a,eq⟩ := hit T u
      have test := single A a
      exact sep _ test (read _ _ blank test (fun i j => (z i j).trans (eq i j).symm)) (found A a)
    have extra := branch_insert w d j hd step H size (Y off) fresh
    refine branch_size_mono w j k (rc_succ hd step) hk _ _ extra room ?_
    rintro T (u|eq)
    · exact sub T u
    exact place off blank T eq
  intro all
  have keep := (branch_common_check w ee back face sq miss turn d m hd dd R r W).mp all
  obtain ⟨H,size,used⟩ := branch_answer_image w ee t n d b two power count R r Y
    (fun F G f g eq => keep F G f g (read F G f g eq)) (represented S)
    (fun F f => ⟨F,f,fun _ _ => Iff.rfl,bound F f⟩)
  refine branch_size_mono w b k (branch_power_cancel w two count).1 hk H _ size room ?_
  intro T u
  obtain ⟨F,f,_,eq⟩ := used T u
  exact place F f T eq

#print axioms branch_wire_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
