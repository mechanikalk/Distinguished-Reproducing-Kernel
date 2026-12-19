import BranchCheckRecord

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

/-- A known terminal needs a single paired reading. To answer all
    terminals from a common record requires depth d. If the record
    over the unit is itself paired before use, the least geometric
    depth is the successor of d. The extra split uses no new answer. -/
theorem branch_verification_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let built := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ T, SameViews Q T → P (fun _ => T)) →
        (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
          P (fun F => choose (F A) U V)) →
        (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
    let fills := fun t d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)) ∧
      ∀ i, rc_count Q e o i → ro_less Q e o i b → ∃ F, binary d R F ∧ marks t i (W F)
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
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
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let viaPair := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ W, cells d R W ∧ ∀ F, binary d R F →
        SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
    let returnsViaPair := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          (∀ F, binary d R F → B F ∨ ¬ B F) → viaPair d R B → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    let asks := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, SameRow Q j o → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let traces := fun d R m (Y W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → level m Q (Y F)) ∧
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (W F) (W G)
    let off := fun _ : X → X → Prop => ¬ Q e e
    let conflict := fun d m R (F G : (X → X → Prop) → Prop) =>
      ∃ U, level m R U ∧
        ((avoids (forbid d R F) U ∧ ¬ avoids (forbid d R G) U) ∨
         (avoids (forbid d R G) U ∧ ¬ avoids (forbid d R F) U))
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let protects := fun d R b (W Z : ((X → X → Prop) → Prop) → X → X → Prop) =>
      fits d R b Z ∧ (∀ F, binary d R F → root (W F) (Z F) ∧ equal (cross (across Z F)) (W F)) ∧
        ∀ F G, binary d R F → binary d R G →
          (equal (across Z F) (across Z G) ↔ equal (W F) (W G))
    ∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
      ∀ n, rc_count Q e o n → ∃ d m b j c,
        rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧ rpow_at Q e o t d b ∧
        IntrinsicSum Q d e j ∧ IntrinsicSum Q b b c ∧ rpow_at Q e o t j c ∧ level d Q Q ∧
        ∀ R, SameViews Q R →
          (∀ U, level m R U →
            viaPair d R (fun F => avoids (forbid d R F) U) ∧
            (∃ F, binary d R F ∧ avoids (forbid d R F) U) ∧
            (∃ F, binary d R F ∧ ¬ avoids (forbid d R F) U)) ∧
          (∀ h W, asks d R h W → checksAll d m R W →
            ¬ ro_less Q e o h d ∧
            (SameRow Q h d → ∃ Y, traces d R b Y W ∧ checksAll d m R Y)) ∧
          (∀ h k, rpow_at Q e o t h k → ∀ Y, fits d R k Y →
            checksAll d m R (across Y) → ro_less Q e o d h) ∧
          (∀ Y, fits d R b Y → checksAll d m R Y →
            reflects d R Y ∧ (∀ T, outputs d R Y T ↔ level b Q T) ∧
            ¬ checksAll d m R (across Y) ∧
            (¬ finds m R (avoids (forbid d R off)) ∧
              ∃ G, binary d R G ∧ finds m R (avoids (forbid d R G)) ∧
                equal (across Y off) (across Y G)) ∧
            (∀ F, binary d R F → ∃ G, binary d R G ∧ conflict d m R F G ∧
              equal (cross (Y F)) (Y G) ∧ equal (across Y F) (across Y G)) ∧
            ∃ Z, protects d R c Y Z ∧ checksAll d m R (across Z)) ∧
          ∃ M W, built d R M ∧ fills t d R b M ∧ indexed b (outputs d R (across M)) ∧
            checksAll d m R (across M) ∧ produces d m R (across M) ∧
            (∀ F, binary d R F → equal (W F) (across M F)) ∧
            returnsViaPair d R d W ∧ asks d R d W ∧ checksAll d m R W := by
  intro equal move stage level stable binary marks choose built fills indexed outputs finds query
  intro target forbid avoids checksAll produces cells opposite cross paired across viaPair
  intro returnsViaPair asks sameOn fits reflects traces off conflict root protects
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have ht := an_sum_axis w am_unit am_unit two
  refine ⟨t,two,rc_null am_refl,?_⟩
  intro n hn
  obtain ⟨d,_,power,_⟩ := rpow_total w ht hn
  have hd := (branch_power_cancel w two power).1
  obtain ⟨m,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  obtain ⟨b,_,count,_⟩ := rpow_total w ht hd
  obtain ⟨j,c,dj,bb,next⟩ := branch_double_depth w t d b two count
  refine ⟨d,m,b,j,c,power,dd,count,dj,bb,next,branch_unit_return w d hd,?_⟩
  intro R r
  refine ⟨branch_known_check w ee back face sq miss turn d m hd dd R r,
    branch_check_depth w ee back face sq miss turn t n d m b two power dd count R r,?_,
    branch_check_record w ee back face sq miss turn t n d m b c two power dd count bb R r,
    branch_check_path w ee back face sq miss turn t n d m b two power dd count R r⟩
  intro h k hc Y bound after
  exact branch_paired_capacity w ee back face sq miss t n d b two power count R r h k hc Y
    bound ((branch_common_check w ee back face sq miss turn d m hd dd R r _).mp after)

#print axioms branch_verification_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
