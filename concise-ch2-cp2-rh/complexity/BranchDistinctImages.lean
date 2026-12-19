import BranchInsert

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

/-- Reflection of agreement supplies a full interval of distinct
    images. Remove one source table up to agreement and insert
    the image of one of its names. Other names may have different images. -/
theorem branch_distinct_images (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ d, rc_count Q e o d → ∀ F, indexed d F →
      ∀ Y : (X → X → Prop) → X → X → Prop,
        (∀ A B, F A → F B → equal (Y A) (Y B) → equal A B) →
        ∃ H, indexed d H ∧ ∀ T, H T → ∃ A, F A ∧ equal (Y A) T := by
  intro equal indexed d hd
  refine rc_induct hd (fun i => ∀ j, SameRow Q i j → ∀ F, indexed j F →
    ∀ Y : (X → X → Prop) → X → X → Prop,
      (∀ A B, F A → F B → equal (Y A) (Y B) → equal A B) →
      ∃ H, indexed j H ∧ ∀ T, H T → ∃ A, F A ∧ equal (Y A) T)
    ?_ ?_ d am_refl
  · intro i io j ij F f Y _
    refine ⟨F,f,?_⟩
    intro T t
    obtain ⟨I,_,onto,faith⟩ := f
    obtain ⟨k,h⟩ := (onto T).mp t
    obtain ⟨hk,lt,_⟩ := faith k T h
    exact (branch_lower w (rc_null am_refl) hk
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) k).1
      (ro_lt_rows w lt am_refl (am_trans (am_rev ij) io))).elim
  intro i k hi prev step j kj F f Y reflect
  have hj := branch_count_row w (rc_succ hi step) kj
  have member : ∃ A, F A := by
    obtain ⟨I,full,onto,_⟩ := f
    obtain ⟨A,a⟩ := full i hi (ro_lt_rows w (roc_next w step) am_refl kj)
    exact ⟨A,(onto A).mpr ⟨i,a⟩⟩
  obtain ⟨A,a⟩ := member
  obtain ⟨p,hp,pj,small⟩ := branch_delete w j hj F f A a
  obtain ⟨H,h,image⟩ := prev p (rc_injective w step pj kj)
    (fun U => F U ∧ ¬ equal A U) small Y
    (fun U V u v => reflect U V u.1 v.1)
  have fresh : ∀ T, H T → ¬ equal (Y A) T := by
    intro T t eq
    obtain ⟨U,u,ut⟩ := image T t
    exact u.2 (reflect A U a u.1 (fun x y => (eq x y).trans (ut x y).symm))
  refine ⟨fun T => H T ∨ equal (Y A) T,branch_insert w p j hp pj H h (Y A) fresh,?_⟩
  rintro T (t|eq)
  · obtain ⟨U,u,ut⟩ := image T t
    exact ⟨U,u.1,ut⟩
  exact ⟨A,a,eq⟩

#print axioms branch_distinct_images
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
