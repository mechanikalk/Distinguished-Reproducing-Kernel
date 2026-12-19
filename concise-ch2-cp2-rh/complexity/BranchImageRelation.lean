import BranchSharedReturn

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

/-- A total relation reflecting agreement contains a full interval
    of distinct images. At each successor take one image of the
    removed parent. No common selection function is required. -/
theorem branch_image_relation (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ d, rc_count Q e o d → ∀ F, indexed d F →
      ∀ Y : (X → X → Prop) → (X → X → Prop) → Prop,
        (∀ A, F A → ∃ U, Y A U) →
        (∀ A B U V, F A → F B → Y A U → Y B V → equal U V → equal A B) →
        ∃ H, indexed d H ∧ ∀ T, H T → ∃ A U, F A ∧ Y A U ∧ equal U T := by
  intro equal indexed d hd
  refine rc_induct hd (fun i => ∀ j, SameRow Q i j → ∀ F, indexed j F →
    ∀ Y : (X → X → Prop) → (X → X → Prop) → Prop,
      (∀ A, F A → ∃ U, Y A U) →
      (∀ A B U V, F A → F B → Y A U → Y B V → equal U V → equal A B) →
      ∃ H, indexed j H ∧ ∀ T, H T → ∃ A U, F A ∧ Y A U ∧ equal U T)
    ?_ ?_ d am_refl
  · intro i io j ij F f Y _ _
    refine ⟨F,f,?_⟩
    intro T t
    obtain ⟨I,_,onto,faith⟩ := f
    obtain ⟨k,h⟩ := (onto T).mp t
    obtain ⟨hk,lt,_⟩ := faith k T h
    exact (branch_lower w (rc_null am_refl) hk
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) k).1
      (ro_lt_rows w lt am_refl (am_trans (am_rev ij) io))).elim
  intro i k hi prev step j kj F f Y total reflect
  have hj := branch_count_row w (rc_succ hi step) kj
  have member : ∃ A, F A := by
    obtain ⟨I,full,onto,_⟩ := f
    obtain ⟨A,a⟩ := full i hi (ro_lt_rows w (roc_next w step) am_refl kj)
    exact ⟨A,(onto A).mpr ⟨i,a⟩⟩
  obtain ⟨A,a⟩ := member
  obtain ⟨U,u⟩ := total A a
  obtain ⟨p,hp,pj,small⟩ := branch_delete w j hj F f A a
  obtain ⟨H,h,image⟩ := prev p (rc_injective w step pj kj)
    (fun B => F B ∧ ¬ equal A B) small Y
    (fun B b => total B b.1)
    (fun B C V W b c => reflect B C V W b.1 c.1)
  have fresh : ∀ T, H T → ¬ equal U T := by
    intro T t eq
    obtain ⟨B,V,b,v,vt⟩ := image T t
    exact b.2 (reflect A B U V a b.1 u v (fun x y => (eq x y).trans (vt x y).symm))
  refine ⟨fun T => H T ∨ equal U T,branch_insert w p j hp pj H h U fresh,?_⟩
  rintro T (t|eq)
  · obtain ⟨B,V,b,v,vt⟩ := image T t
    exact ⟨B,V,b.1,v,vt⟩
  exact ⟨A,U,a,u,eq⟩

#print axioms branch_image_relation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
