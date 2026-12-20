import BranchPrefixLoss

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

/-- At a least positive depth, pairing any sufficient reading
    loses something the task needs. One further binary distinction
    always suffices. At depth zero nothing is lost. -/
theorem branch_prefix_pair (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let hitsWithin := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b =>
      ∃ T : (X → X → Prop) → Prop, (∀ A, T A → level m S A) ∧
        (∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A) ∧
        ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k T
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let common := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A =>
      ∀ G, binary d R G → equal (Y F) (Y G) → finds m S (V G) → V G A
    let shared := fun d R m S V Y =>
      ∀ F, binary d R F → ∃ A, level m S A ∧ common d R m S V Y F A
    let via := fun d R m S V b =>
      ∃ Y, fits d R b Y ∧ visible d R Y ∧ shared d R m S V Y
    let together := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ U, level m S U ∧ ∀ G, binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → finds m S (V G) → V G U
    let after := fun d R m S V Y c =>
      ∃ Z, fits d R c Z ∧ visible d R Z ∧ together d R m S V Y Z
    let joint := fun d R m S V b c =>
      ∃ Y, fits d R b Y ∧ visible d R Y ∧ after d R m S V Y c
    let restricted := fun (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y : (((X → X → Prop) → Prop) → X → X → Prop)) A F U =>
      equal A (Y F) ∧ V F U
    let perValue := fun d R m S V b Y c =>
      ∀ A, level b Q A → hitsWithin d R m S (restricted V Y A) c
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let serial := fun d R m S V b c =>
      ∃ Y Z, fits d R b Y ∧ visible d R Y ∧ fits d R c Z ∧
        derives d R Y Z ∧ shared d R m S V Z
    let interfaces := fun t d R m S V r =>
      (∀ i b, rpow_at Q e o t i b →
        (via d R m S V b ↔ ¬ ro_less Q e o i r)) ∧
      ∀ i b j c, rpow_at Q e o t i b → rpow_at Q e o t j c →
        (serial d R m S V b c ↔ ¬ ro_less Q e o i r ∧ ¬ ro_less Q e o j r) ∧
        (∀ Y, fits d R b Y → visible d R Y →
          (after d R m S V Y c ↔ perValue d R m S V b Y c)) ∧
        ∀ h, IntrinsicSum Q i j h →
          (joint d R m S V b c ↔ ¬ ro_less Q e o h r) ∧
          (¬ ro_less Q e o h r ↔
            ∃ Y, fits d R b Y ∧ visible d R Y ∧ perValue d R m S V b Y c)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    ∀ t r a, IntrinsicSum Q e e t → rpow_at Q e o t r a →
      ∀ d R m S V, interfaces t d R m S V r → ∀ Y,
        fits d R a Y → visible d R Y → shared d R m S V Y →
          (after d R m S V (across Y) e ↔ SameRow Q r o) ∧
          after d R m S V (across Y) t := by
  intro equal move stage level stable binary sameOn finds indexed hitsWithin
  intro fits visible common shared via together after joint restricted perValue
  intro derives serial interfaces opposite cross paired across
  intro t r a two power d R m S V measure Y fit seen pass
  have ht := an_sum_axis w am_unit am_unit two
  have zero := branch_span_zero w ee d R m S V (across Y)
  rcases rc_cases (rpow_count power) with blank|⟨i,hi,step⟩
  · have leaf := branch_leaf_row w ee a (rpow_congr w power (rpow_zero ht) am_refl blank)
      Q (views_self Q)
    have commonAll : shared d R m S V (across Y) := by
      intro F f
      obtain ⟨U,u,ok⟩ := pass F f
      have l := (leaf _).mp (fit F f)
      refine ⟨U,u,?_⟩
      intro G g _
      have h := (leaf _).mp (fit G g)
      exact ok G g (fun x y => (l x y).symm.trans (h x y))
    have he := rc_succ (rc_null am_refl)
      (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
    refine ⟨⟨fun _ => blank,fun _ => zero.mpr commonAll⟩,fun _ => Q,
      fun _ _ => branch_unit_return w t (branch_add w he he two),
      fun _ _ _ _ _ _ _ => Iff.rfl,?_⟩
    intro F f
    obtain ⟨U,u,ok⟩ := commonAll F f
    exact ⟨U,u,fun G g same _ => ok G g same⟩
  obtain ⟨b,_,prior,_⟩ := rpow_total w ht hi
  obtain ⟨l,prod,_⟩ := am_total w ht b
  have same := rpow_congr w (rpow_succ prior step prod) power am_refl am_refl
  have twice := ad_right w (an_group w) two am_one_left am_one_left
    (am_move w prod am_refl am_refl same)
  have hb := (branch_power_cancel w two prior).1
  obtain ⟨Z,z,vis,_,repair⟩ := branch_span_repair w ee back face sq miss turn
    t b a two hb twice d R Y fit seen
  refine ⟨⟨?_,fun h => (roc_live w hi step h).elim⟩,Z,z,vis,repair m S V pass⟩
  intro noExtra
  have later := zero.mp noExtra
  have smaller : via d R m S V b := by
    refine ⟨fun F => ReadThrough Q (Y F) (Y F),
      fun F f => ((branch_project w b a hb twice Q _).mp (fit F f)).2,
      fun F G f g eq => branch_product_congr (Q:=Q) (seen F G f g eq) (seen F G f g eq),?_⟩
    intro F f
    obtain ⟨U,u,ok⟩ := later F f
    refine ⟨U,u,?_⟩
    intro G g eq
    have live := branch_last Q e o a Q
    have cmp := ((branch_paired_reading w ee back face sq miss _
      (live _ (fit F f))).2.2.2 _ (live _ (fit G g))).2.1
    exact ok G g (cmp.mpr eq)
  exact ((measure.1 i b prior).mp smaller (roc_next w step)).elim

#print axioms branch_prefix_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
