import BranchAcrossSize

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

/-- Compare detection and witness recovery from the very same
    paired reading. All counts, depths, example inputs and both
    operations are obtained from the original return. -/
theorem branch_reversible (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let off := fun _ : X → X → Prop => ¬ Q e e
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let single := fun m R (B : X → Prop) =>
      binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
      ∀ U, level m R U → (∃ j, query Q e j U) ∧
        ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
    let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level m R (get T) ∧
          (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
    ∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
      ∀ n, rc_count Q e o n → ∃ d m p b,
        rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧ IntrinsicSum Q d e p ∧
        rpow_at Q e o t d b ∧ level m Q Q ∧
        ∀ R, SameViews Q R →
          (∀ W, balanced d R W → detects d R (across W) →
            (∃ H, indexed p H ∧ ∀ T, H T → outputs d R (across W) T) ∧
            (produces d m R (across W) ↔ reflects d R (across W)) ∧
            (produces d m R (across W) → indexed b (outputs d R (across W)))) ∧
          (∃ W, built d R W ∧ detects d R (across W) ∧ indexed p (outputs d R (across W)) ∧
            (∀ F, binary d R F → single m R (forbid d R F) ∧
              (query Q e e (W F) ↔ ¬ finds m R (avoids (forbid d R F))) ∧
              (¬ query Q e e (W F) ↔ finds m R (avoids (forbid d R F)))) ∧
            ∀ A B, level d R A → level d R B → ¬ equal A B →
              equal (across W (equal A)) (across W (equal B)) ∧ ¬ produces d m R (across W)) ∧
          ∃ Y, built d R Y ∧ detects d R (across Y) ∧ produces d m R (across Y) ∧
            indexed b (outputs d R (across Y)) := by
  intro equal move stage level stable binary choose built shuffle balanced opposite cross paired across
  intro finds sameOn off detects reflects outputs indexed query target avoids forbid single produces
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have ht := an_sum_axis w am_unit am_unit two
  refine ⟨t,two,rc_null am_refl,?_⟩
  intro n hn
  obtain ⟨d,_,power,_⟩ := rpow_total w ht hn
  have hd := (branch_power_cancel w two power).1
  obtain ⟨m,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  obtain ⟨p,step⟩ := (an_group w).reversible.toProbeSum.total d e
  obtain ⟨b,_,db,_⟩ := rpow_total w ht hd
  refine ⟨d,m,p,b,power,dd,step,db,branch_unit_return w m (branch_add w hd hd dd),?_⟩
  intro R r
  obtain ⟨minimum,W,tree,tag,range,test,_⟩ :=
    branch_detector_size w ee face sq miss turn t n d two power p step R r
  obtain ⟨size,Y,y,full,dy,sy,_⟩ :=
    branch_selector_size w ee back face sq miss turn t n d two power b db R r
  have pairedLaw := branch_across_product w ee back face sq miss t n d two power R r
  have via := branch_across_size w ee back face sq miss t n d two power R r
  have obtainW := branch_output_witness w ee back face sq miss turn t n d two power R r
  have convert := branch_lift_output w ee back face sq miss turn d m hd dd R r
  have law := branch_shuffle w ee d R W tree
  obtain ⟨iw,dw,_,cmp⟩ := via p W law range
  have dw' := dw.mpr test
  have lawY := branch_shuffle w ee d R Y y
  obtain ⟨iy,hit,each,_⟩ := via b Y lawY full
  have allY := each.mpr ((obtainW Y lawY).mp ⟨dy,sy⟩)
  have out := ((obtainW _ (pairedLaw Y lawY).1).mpr allY).2
  refine ⟨?_,⟨W,tree,dw',iw,?_,?_⟩,Y,y,hit.mpr dy,(convert _).mpr out,iy⟩
  · intro V v detect
    have a := (pairedLaw V v).1
    have h := obtainW _ a
    exact ⟨minimum _ a detect,
      ⟨fun s => h.mp ⟨detect,(convert _).mp s⟩,fun k => (convert _).mpr (h.mpr k).2⟩,
      fun s => size _ a detect ((convert _).mp s)⟩
  · intro F f
    have one := branch_single_answer w ee back face sq miss turn d m hd dd R r F f
    have transfer := (branch_exclusions w ee back face sq miss turn d m hd dd R r F f).2.2.2.2
    have u := law.1 F f
    have pin := (branch_target_cover w ee back face sq miss _ (views_product w.1 u u)).2 e
    have hitW := ((branch_query w ee back face sq miss Q (views_self Q) e e).2.2 _ u).trans pin.symm
    have no := hitW.trans ((branch_chain_marks w ee t d two hd R W law tag).2.2 F f).2
    obtain ⟨⟨i,_,mark⟩,yes⟩ := tag.1 F f
    have entry := hitW.trans ((branch_marks w ee t two).2.2.1 i _ mark).2.2.2.1
    exact ⟨one,⟨fun q h => no.mp q (transfer.mp h),fun a => no.mpr (fun h => a (transfer.mpr h))⟩,
      ⟨fun bad => transfer.mpr (yes.mpr (fun z => bad (entry.mpr z))),
        fun h q => no.mp q (transfer.mp h)⟩⟩
  intro A B a u apart
  have sa := branch_table_test w ee d R A a
  have sb := branch_table_test w ee d R B u
  have same := (cmp _ _ sa sb).mpr
    (((branch_marks w ee t two).2.2.2 e e _ _ (tag.2 A a) (tag.2 B u)).1.mpr am_refl)
  refine ⟨same,?_⟩
  intro pick
  have recover := (obtainW _ (pairedLaw W law).1).mp ⟨dw',(convert _).mp pick⟩
  exact apart (((recover _ _ sa sb).mp same B u).mpr (fun _ _ => Iff.rfl))

#print axioms branch_reversible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
