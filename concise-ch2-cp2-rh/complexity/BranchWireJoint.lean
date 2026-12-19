import BranchWireNecessary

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

/-- Preparing a single table before asking questions has two
    independent bounds. Whenever the result meets the preparation
    bound and the question bound separately, one protected record
    attains both together. -/
theorem branch_wire_joint (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
      L W ∨ derives d R V W
    let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let joins := fun d R k L W =>
      ∀ P : X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V, SameRow Q i o → S V → P i S V) →
        (∀ i j (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → combines d R Y Z V → P i (put d R S V) U → P j S U) →
        P k L W
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let formed := fun d R p b W => ∃ Y, joins d R p (initial d R) Y ∧ fits d R b Y ∧ derives d R Y W
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let readings := fun d R M h D =>
      ∀ P : X → (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
        (∀ i j C B, rc_count Q e o i → IntrinsicSum Q i e j → reads d R M B →
          P i C → P j (fun F G => C F G ∧ (B F ↔ B G))) → P h D
    let resolvesOn := fun d R (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → D F G → equal (W F) (W G)
    let staged := fun d R p h W => ∃ M D, joins d R p (initial d R) M ∧
      readings d R M h D ∧ resolvesOn d R D W
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
    let agrees := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → equal (Y F) (W F)
    let asks := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, SameRow Q j o → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    let answered := fun d R h W => ∃ V, asks d R h V ∧ agrees d R V W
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
    let passed := fun d R p c W => ∃ Z, joins d R p (initial d R) Z ∧ fits d R c Z ∧
      derives d R (across Z) W
    ∀ lift, orients lift → ∀ t d z, IntrinsicSum Q e e t → rpow_at Q e o t d z →
      ∀ R A, level d R A → ∀ M, archive d R z M →
        ∀ h b c, rpow_at Q e o t h b → IntrinsicSum Q b b c →
          ∀ p, rc_count Q e o p → ∀ W,
            (staged d R p h W ↔ joins d R p (initial d R) W ∧ answered d R h W) ∧
            (staged d R p h W ↔ formed d R p b W) ∧
            (formed d R p b W ↔ passed d R p c W) := by
  intro equal move stage level stable binary fixedAt initial derives put combines joins fits
  intro formed reads readings resolvesOn staged sameOn reflects outputs archive agrees
  intro asks answered root orients opposite cross paired across passed
  intro lift up t d z two count R A a M book h b c size bb p hp W
  obtain ⟨q,step⟩ := (an_group w).reversible.toProbeSum.total p e
  obtain ⟨r,_,scale,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) (rc_succ hp step)
  have joinsAt := branch_join_exact w ee back face sq miss t two d R A a p q r hp step scale
  have both : joins d R p (initial d R) W ∧ answered d R h W → formed d R p b W := by
    rintro ⟨make,ask⟩
    have cover := (joinsAt W).1.mp make
    have seen : ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G) := by
      obtain ⟨H,_,_,law,_⟩ := cover
      exact fun F G f g eq => law F G f g (fun U u _ => eq U u)
    have record := branch_wire_history w ee face sq miss turn t h b two size d R W ask
    have clean := (branch_wire_stable w ee t d z two count R M book b W).mp ⟨seen,record⟩
    obtain ⟨Y,sub,fit,read⟩ := branch_wire_mask Q e o d R q b W cover clean
    exact ⟨Y,(joinsAt Y).1.mpr sub,fit,read⟩
  have use : formed d R p b W → staged d R p h W := by
    rintro ⟨Y,path,fit,read⟩
    obtain ⟨D,_,cmp,tests⟩ :=
      branch_wire_digits w ee back face sq miss lift up t h b two size
    refine ⟨Y,_,path,tests d R Y Y fit (fun _ _ _ _ y => y),?_⟩
    intro F G f g agree
    exact read F G f g ((cmp _ _ (fit F f) (fit G g)).mp agree)
  have need := fun path => (branch_wire_execute w ee d R p h W path).1
  exact ⟨⟨need,fun s => use (both s)⟩,⟨fun s => both (need s),use⟩,
    branch_wire_joined w ee back face sq miss lift up b c (branch_power_cancel w two size).1
      bb d R p W⟩

#print axioms branch_wire_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
