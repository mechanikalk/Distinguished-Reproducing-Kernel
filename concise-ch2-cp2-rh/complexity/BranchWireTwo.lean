import BranchWireLower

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

/-- A definite question taking both answers can be read from the
    two roots over the unit. Any indexed family carrying its answer
    needs at least two distinct rows, even with several names per row. -/
theorem branch_wire_two (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    ∀ t, IntrinsicSum Q e e t → ∀ d R (B : ((X → X → Prop) → Prop) → Prop),
      (∀ F, binary d R F → B F ∨ ¬ B F) →
      (∃ F, binary d R F ∧ B F) → (∃ F, binary d R F ∧ ¬ B F) →
      (∃ W, fitsSize d R t W ∧ reads d R W B) ∧
      ∀ k W, rc_count Q e o k → fitsSize d R k W → reads d R W B → ¬ ro_less Q e o k t := by
  intro equal move stage level stable binary indexed derives represented sends fitsSize reads
  intro t two d R B bit yes no
  constructor
  · obtain ⟨name,root,tag⟩ := branch_report w ee face sq miss turn
    have he : rc_count Q e o e :=
      rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
    have idx := branch_index_level w ee t e t two
      (rpow_one w (an_sum_axis w am_unit am_unit two)) Q (views_self Q)
    let W := fun F => name Q (B F)
    have fit (F : (X → X → Prop) → Prop) (f : binary d R F) : level t Q (W F) :=
      (branch_root_level w e t he two Q _ _ (root Q (views_self Q) _ (bit F f))).mpr
        (branch_unit_return w e he)
    refine ⟨W,⟨level t Q,idx,W,fun F f => ⟨W F,fit F f,fun _ _ => Iff.rfl⟩,
      fun _ _ _ _ eq => eq⟩,bit,?_⟩
    intro F G f g eq
    exact ((tag Q Q (views_self Q) (views_self Q) _ _ (bit F f) (bit G g)).mp eq).2
  rintro k W hk ⟨S,⟨I,_,onto,faith⟩,Y,inside,send⟩ read lt
  obtain ⟨F,f,y⟩ := yes
  obtain ⟨G,g,n⟩ := no
  obtain ⟨U,u,fu⟩ := inside F f
  obtain ⟨V,v,gv⟩ := inside G g
  obtain ⟨i,iu⟩ := (onto U).mp u
  obtain ⟨j,jv⟩ := (onto V).mp v
  obtain ⟨hi,ik,pin⟩ := faith i U iu
  obtain ⟨hj,jk,_⟩ := faith j V jv
  rcases ((branch_binary w two).2 k).mp ⟨hk,lt⟩ with ko|ke
  · exact (branch_bounds w i hi).1.2 (ro_lt_rows w ik am_refl ko)
  have io := branch_first w hi (ro_lt_rows w ik am_refl ke)
  have jo := branch_first w hj (ro_lt_rows w jk am_refl ke)
  have uv := (pin j V jv).mp (am_trans io (am_rev jo))
  have eq : equal (Y F) (Y G) :=
    fun x z => (fu x z).trans ((uv x z).trans (gv x z).symm)
  exact n ((read.2 F G f g (send F G f g eq)).mp y)

#print axioms branch_wire_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
