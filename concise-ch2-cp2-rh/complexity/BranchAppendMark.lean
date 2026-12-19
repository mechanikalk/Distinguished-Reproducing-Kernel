import BranchJoinRead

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

/-- Extend any bounded family of marks by the answer at one parent.
    The product retains precisely that answer and the old reading,
    whether or not the old family fills its interval. -/
theorem branch_append_mark (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let small := fun t d R b (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    ∀ t d b m, IntrinsicSum Q e e t → rc_count Q e o b → ¬ SameRow Q b o → IntrinsicSum Q b b m →
      ∀ R A, level d R A → ∀ W, small t d R b W →
        ∃ D, SameViews Q D ∧ small t d R m (fun F => ReadThrough Q (W F) (choose (F A) D Q)) ∧
          ∀ F G, binary d R F → binary d R G →
            (equal (ReadThrough Q (W F) (choose (F A) D Q))
              (ReadThrough Q (W G) (choose (G A) D Q)) ↔ (F A ↔ G A) ∧ equal (W F) (W G)) := by
  intro equal move stage level stable binary marks small choose t d b m two hb nz bb
  intro R A a W bound
  have ht := an_sum_axis w am_unit am_unit two
  have pos := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨x,hx,p,_⟩ := rpow_total w ht hb
  obtain ⟨D,v,ed⟩ := branch_realize w (am_one_live w) (branch_positive_power w pos p).2 hx (rpow_one w hx)
  have tag : marks t b D := ⟨v,x,ed,p⟩
  obtain ⟨change,split⟩ := branch_append_bit w ee t b D two tag
  have bm := (roc_gap w hb (branch_add w hb hb bb)).mpr ⟨b,hb,nz,bb⟩
  refine ⟨D,v,?_,?_⟩
  · intro F f
    obtain ⟨i,hi,lt,r⟩ := bound F f
    rcases f.2 A a with yes|no
    · obtain ⟨k,bk⟩ := (an_group w).reversible.toProbeSum.total b i
      exact ⟨k,branch_add w hb hi bk,(branch_shift w hb bb hi bk).mp lt,(change i _ r _).2 yes k bk⟩
    exact ⟨i,hi,ro_trans w lt bm,(change i _ r _).1 no⟩
  intro F G f g
  obtain ⟨i,_,ib,r⟩ := bound F f
  obtain ⟨j,_,jb,s⟩ := bound G g
  exact split i j _ _ r s ib jb _ _ (f.2 A a) (g.2 A a)

#print axioms branch_append_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
