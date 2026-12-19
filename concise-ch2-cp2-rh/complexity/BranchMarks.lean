import BranchCombineReturn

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

/-- A power reading only depends on the entries of the table. -/
theorem branch_marks_move (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    ∀ t i A B, marks t i A → equal A B → marks t i B := by
  intro equal move marks t i A B
  rintro ⟨r,a,ea,p⟩ eq
  exact ⟨views_congr r eq,a,fun j => (eq e j).symm.trans (ea j),p⟩

/-- Use the same doubling that measures the splits as the unit-row
    action. Every product can be reversed. Its contact with the unit
    survives exactly when each input has that contact, and even the
    squares distinguish all recovered counts. -/
theorem branch_marks (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    ∀ t, IntrinsicSum Q e e t →
      marks t o Q ∧ (∃ D, marks t e D) ∧
      (∀ i A, marks t i A → rc_count Q e o i ∧ (∃ x, A x x) ∧
        (A e e ↔ SameRow Q i o) ∧
        (ReadThrough Q A A e e ↔ A e e) ∧
        ∃ Z, SameViews Q Z ∧ equal (ReadThrough Q A Z) Q ∧ equal (ReadThrough Q Z A) Q) ∧
      ∀ i j A B, marks t i A → marks t j B →
        (equal A B ↔ SameRow Q i j) ∧
        (equal (ReadThrough Q A A) (ReadThrough Q B B) ↔ equal A B) ∧
        (∀ k, IntrinsicSum Q i j k → marks t k (ReadThrough Q A B)) ∧
        (ReadThrough Q A B e e ↔ A e e ∧ B e e) := by
  intro equal move marks t two
  have ht := an_sum_axis w am_unit am_unit two
  have pos := ro_rise w (ro_unit w).1 (ro_unit w) two
  have q : marks t o Q := ⟨views_self Q,e,fun _ => Iff.rfl,rpow_zero ht⟩
  obtain ⟨D,v,ed⟩ := branch_realize w (am_one_live w) pos.2 ht (rpow_one w ht)
  have same {i j : X} {A B : X → X → Prop} (u : marks t i A) (v : marks t j B) :
      equal A B ↔ SameRow Q i j := by
    obtain ⟨r,a,ea,pa⟩ := u
    obtain ⟨s,b,eb,pb⟩ := v
    exact (branch_same_scale w r s ea eb).trans (rpow_faithful w two pa pb)
  have zero {i : X} {A : X → X → Prop} (u : marks t i A) : A e e ↔ SameRow Q i o := by
    have test := ((branch_identify w ee q.1).2 e e ee A u.1).trans (same q u)
    exact test.trans ⟨am_rev,am_rev⟩
  have diag {i : X} {A : X → X → Prop} (u : marks t i A) : ∃ x, A x x := by
    obtain ⟨r,a,ea,pa⟩ := u
    exact (branch_hit w ee r ea).mpr (branch_positive_power w pos pa).1
  have step {i j : X} {A B : X → X → Prop} (u : marks t i A) (v : marks t j B) :
      (∀ k, IntrinsicSum Q i j k → marks t k (ReadThrough Q A B)) ∧
      (ReadThrough Q A B e e ↔ A e e ∧ B e e) := by
    obtain ⟨r,a,ea,pa⟩ := u
    obtain ⟨s,b,eb,pb⟩ := v
    obtain ⟨c,ba,_⟩ := am_total w (rpow_axis w pb) a
    have line (k : X) (ij : IntrinsicSum Q i j k) : marks t k (ReadThrough Q A B) :=
      ⟨views_product w.1 r s,c,branch_product w s ea eb ba,rpow_add w pb pa (an_swap w ij) ba⟩
    obtain ⟨k,ij⟩ := (an_group w).reversible.toProbeSum.total i j
    have za := zero (i:=i) (A:=A) ⟨r,a,ea,pa⟩
    have zb := zero (i:=j) (A:=B) ⟨s,b,eb,pb⟩
    refine ⟨line,(zero (line k ij)).trans ?_⟩
    constructor
    · intro ko
      have no := ro_proper w (roc_nonnegative w (rpow_count pa)) (roc_nonnegative w (rpow_count pb))
        ((ag_rows w am_refl am_refl ko).mp ij)
      exact ⟨za.mpr no.1,zb.mpr no.2⟩
    exact fun h => am_trans (am_rev ((rc_add_zero w (zb.mp h.2)).mp ij)) (za.mp h.1)
  refine ⟨q,⟨D,v,t,ed,rpow_one w ht⟩,?_,?_⟩
  · intro i A u
    obtain ⟨_,_,pa⟩ := u.2
    exact ⟨rpow_count pa,diag u,zero u,((step u u).2.trans ⟨fun h => h.1,fun p => ⟨p,p⟩⟩),
      views_inverse w.1 u.1⟩
  intro i j A B u v
  exact ⟨same u v,⟨branch_positive_cancel w ee u.1 v.1 (diag u) (diag v),
    fun eq => branch_product_congr eq eq⟩,step u v⟩

#print axioms branch_marks_move
#print axioms branch_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
