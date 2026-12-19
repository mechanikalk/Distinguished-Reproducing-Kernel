import BranchAppendBit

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

/-- Release one new parent. Every old result can be obtained with
    either answer at that parent, giving both halves of the doubled
    range. The product now records exactly the enlarged set. -/
theorem branch_double_range (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let tracks := fun d R (H : (X → X → Prop) → Prop) (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G →
        (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
    ∀ t d b m, IntrinsicSum Q e e t → rc_count Q e o b → ¬ SameRow Q b o → IntrinsicSum Q b b m →
      ∀ R A H J, level d R A → stable H → ¬ H A →
        (∀ U, level d R U → (J U ↔ H U ∨ equal A U)) →
        ∀ W, built d R W → fills t d R b W → tracks d R H W →
          ∃ Y, built d R Y ∧ fills t d R m Y ∧ tracks d R J Y := by
  intro equal move stage level stable binary marks choose built fills tracks t d b m two hb nz bb
  intro R A H J a h no next W tree range old
  have ht := an_sum_axis w am_unit am_unit two
  have pos := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨x,hx,p,_⟩ := rpow_total w ht hb
  obtain ⟨D,v,ed⟩ := branch_realize w (am_one_live w) (branch_positive_power w pos p).2 hx (rpow_one w hx)
  have tag : marks t b D := ⟨v,x,ed,p⟩
  obtain ⟨change,split⟩ := branch_append_bit w ee t b D two tag
  let Y := fun F : (X → X → Prop) → Prop => ReadThrough Q (W F) (choose (F A) D Q)
  have bm := (roc_gap w hb (branch_add w hb hb bb)).mpr ⟨b,hb,nz,bb⟩
  have lift (k : X) (hk : rc_count Q e o k) (lt : ro_less Q e o k b) :
      (∃ F, binary d R F ∧ marks t k (W F) ∧ ¬ F A) ∧
      (∃ F, binary d R F ∧ marks t k (W F) ∧ F A) := by
    obtain ⟨F,f,r⟩ := range.2 k hk lt
    obtain ⟨U,V,u,z,yes,off,same⟩ := branch_set_answer w ee d R A a F f
    have apart (B : X → X → Prop) (hit : H B) : ¬ equal A B := fun eq => no ((h A B eq).mpr hit)
    have eu := (old F U f u).mpr (fun B g hit => ((same B g (apart B hit)).1).symm)
    have ev := (old F V f z).mpr (fun B g hit => ((same B g (apart B hit)).2).symm)
    exact ⟨⟨V,z,branch_marks_move Q e o _ _ _ _ r ev,off⟩,
      ⟨U,u,branch_marks_move Q e o _ _ _ _ r eu,yes⟩⟩
  refine ⟨Y,?_,⟨?_,?_⟩,?_⟩
  · intro P fixed cell prod
    exact prod _ _ (tree P fixed cell prod) (cell A D Q a v (views_self Q))
  · intro F f
    obtain ⟨i,hi,lt,r⟩ := range.1 F f
    rcases f.2 A a with yes|off
    · obtain ⟨k,bk⟩ := (an_group w).reversible.toProbeSum.total b i
      exact ⟨k,branch_add w hb hi bk,(branch_shift w hb bb hi bk).mp lt,(change i _ r _).2 yes k bk⟩
    exact ⟨i,hi,ro_trans w lt bm,(change i _ r _).1 off⟩
  · intro i hi lt
    rcases branch_cut w hb bb hi lt with low|⟨j,hj,low,bj⟩
    · obtain ⟨F,f,r,off⟩ := (lift i hi low).1
      exact ⟨F,f,(change i _ r _).1 off⟩
    obtain ⟨F,f,r,yes⟩ := (lift j hj low).2
    exact ⟨F,f,(change j _ r _).2 yes i bj⟩
  intro F G f g
  obtain ⟨i,_,ib,r⟩ := range.1 F f
  obtain ⟨j,_,jb,s⟩ := range.1 G g
  refine (split i j _ _ r s ib jb _ _ (f.2 A a) (g.2 A a)).trans ?_
  constructor
  · rintro ⟨bit,eq⟩ U u hit
    rcases (next U u).mp hit with prev|au
    · exact (old F G f g).mp eq U u prev
    exact (f.1 A U au).symm.trans (bit.trans (g.1 A U au))
  exact fun all => ⟨all A a ((next A a).mpr (.inr (fun _ _ => Iff.rfl))),
    (old F G f g).mpr (fun U u hit => all U u ((next U u).mpr (.inl hit)))⟩

#print axioms branch_double_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
