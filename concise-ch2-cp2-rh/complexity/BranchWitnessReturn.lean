import BranchSignOutput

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

/-- With only a witness required, one answer completes the whole
    reading. A product that keeps that answer on the two faces shows
    exactly how much the paired reading can lose. -/
theorem branch_witness_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let off := fun _ : X → X → Prop => ¬ Q e e
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let built := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ T, SameViews Q T → P (fun _ => T)) →
        (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
          P (fun F => choose (F A) U V)) →
        (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
    let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
    let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → SameViews Q (W F)) ∧
      ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
        shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let tracks := fun d R (H : (X → X → Prop) → Prop) (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G →
        (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level m R (get T) ∧
          (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
    ∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
      ∀ n, rc_count Q e o n → ∃ d m p b,
        rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧
        rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ rpow_at Q e o t p b ∧ level d Q Q ∧
        ∀ R, SameViews Q R →
          (∀ W, balanced d R W → produces d m R (across W) →
            ∃ A, level d R A ∧
              (∀ F G, binary d R F → binary d R G →
                (sameOn d R F G ↔ equal (across W F) (across W G) ∧ (F A ↔ G A))) ∧
              ∃ H, indexed b H ∧ ∀ T, H T → outputs d R (across W) T) ∧
          ∀ A, level d R A →
            ∃ W, built d R W ∧ reflects d R W ∧ detects d R W ∧ produces d m R W ∧
              tracks d R (fun U => ¬ equal A U) (across W) ∧
              indexed b (outputs d R (across W)) ∧ produces d m R (across W) ∧
              equal (across W off) (across W (equal A)) ∧ ¬ detects d R (across W) := by
  intro equal move stage level stable binary finds sameOn off choose built shuffle balanced
  intro detects reflects tracks outputs indexed opposite cross paired across query target avoids forbid produces
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have ht := an_sum_axis w am_unit am_unit two
  refine ⟨t,two,rc_null am_refl,?_⟩
  intro n hn
  obtain ⟨d,_,power,_⟩ := rpow_total w ht hn
  have hd := (branch_power_cancel w two power).1
  have unit := branch_unit_return w d hd
  obtain ⟨m,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  obtain ⟨p,hp,step,_⟩ := branch_omit w ee t n d two power Q Q unit
  obtain ⟨b,_,count,_⟩ := rpow_total w ht hp
  refine ⟨d,m,p,b,power,dd,hp,step,count,unit,?_⟩
  intro R r
  have lift := branch_lift_output w ee back face sq miss turn d m hd dd R r
  have rest (A : X → X → Prop) (a : level d R A) :=
    branch_negate Q e o d R (equal A) (branch_table_test w ee d R A a)
  let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
  let fills := fun t d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)) ∧
      ∀ i, rc_count Q e o i → ro_less Q e o i b → ∃ F, binary d R F ∧ marks t i (W F)
  have encode (A : X → X → Prop) (a : level d R A) :
      ∃ Y, built d R Y ∧ fills t d R b Y ∧ tracks d R (fun U => ¬ equal A U) Y := by
    obtain ⟨q,hq,next,index⟩ := branch_omit w ee t n d two power R A a
    have pq := (an_group w).cancel (an_swap w step) (an_swap w next) am_refl
    exact branch_local_interval w ee t d q two hq R _ (rest A a) index b
      (rpow_move w count am_refl pq am_refl)
  constructor
  · intro W law witness
    have after := (branch_across_product w ee back face sq miss t n d two power R r W law).1
    obtain ⟨A,a,cmp⟩ := branch_one_bit w ee d R (across W) after ((lift _).mp witness)
    obtain ⟨Y,_,range,read⟩ := encode A a
    exact ⟨A,a,cmp,branch_fixed_bit w ee t d b two R A a Y range read _ cmp⟩
  intro A a
  obtain ⟨Y,y,range,read⟩ := encode A a
  obtain ⟨W,tree,full,keep,_,_⟩ := branch_sign_output w ee back face sq miss
    t n d two power R A a b Y y range read
  have before := (branch_output_witness w ee back face sq miss turn t n d two power R r W
    (branch_shuffle w ee d R W tree)).mpr full
  have size := branch_index_output w ee t d b two R Y (across W) range.1 range.2
    (fun F G h g => (read F G h g).trans (keep F G h g).symm)
  have pin := branch_table_test w ee d R A a
  have small (U V : X → X → Prop) (u : level d R U) (v : level d R V)
      (nu : ¬ ¬ equal A U) (nv : ¬ ¬ equal A V) : equal U V :=
    fun i j => ((pin.2 U u).resolve_right nu i j).symm.trans ((pin.2 V v).resolve_right nv i j)
  have after := branch_partial_witness w ee back face sq miss turn t n d two power R r _
    (rest A a) small (across W) keep
  have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
  have collapse := (keep off (equal A) zero pin).mpr
    (fun _ _ ne => ⟨fun h => (h ee).elim,fun h => (ne h).elim⟩)
  exact ⟨W,tree,full,before.1,(lift W).mpr before.2,keep,size,(lift _).mpr after,collapse,
    fun test => (test _ pin).mp collapse ⟨A,a,fun _ _ => Iff.rfl⟩⟩

#print axioms branch_witness_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
