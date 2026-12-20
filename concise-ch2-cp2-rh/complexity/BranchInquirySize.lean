import BranchInquiryNext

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

/-- The least depth naming one contact input, including
    the empty marking, is exactly the successor of the depth
    naming a parent. Both directions compare every proposed code. -/
theorem branch_inquiry_size (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let injects := fun (T : (X → X → Prop) → Prop) b =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        (∀ A, T A → level b Q (get A)) ∧
        ∀ A B, T A → T B → (equal (get A) (get B) ↔ equal A B)
    let width := fun t (test : X → Prop) r => rc_count Q e o r ∧
      ∀ h b, rpow_at Q e o t h b → (test b ↔ ¬ ro_less Q e o h r)
    let contactRecords := fun d R T => level d R T ∨ equal (fun _ _ => ¬ Q e e) T
    let contactSize := fun t R n r =>
      ∃ d, rpow_at Q e o t n d ∧ width t (injects (contactRecords d R)) r
    ∀ t n d j, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q n e j →
      ∀ R, SameViews Q R → ∀ r, contactSize t R n r ↔ SameRow Q r j := by
  intro equal move stage level injects width contactRecords contactSize
  intro t n d j two power step R base r
  have threshold (z : X) (count : rpow_at Q e o t n z) :
      width t (injects (contactRecords z R)) j := by
    have hz := (branch_count w two count).1
    obtain ⟨m,up⟩ := (an_group w).reversible.toProbeSum.total z e
    have hm := rc_succ hz up
    have idx := (branch_inquiry_records w ee back face sq miss turn t n z two count R base).2.2 m up
    refine ⟨rc_succ (rpow_count count) step,?_⟩
    intro h b size
    have hb := (branch_count w two size).1
    have room := branch_index_level w ee t h b two size Q (views_self Q)
    have compare := ((branch_inquiry_next w n j h (rpow_count count) step (rpow_count size)).trans
      (branch_depth_order w t n z h b two count size)).trans (branch_inquiry_next w z m b hz up hb).symm
    refine Iff.trans ?_ compare.symm
    constructor
    · rintro ⟨get,fit,law⟩
      obtain ⟨H,entries,used⟩ := branch_distinct_images w m hm _ idx get
        (fun A B a v => (law A B a v).mp)
      refine branch_size_mono w m b hm hb H _ entries room ?_
      intro U u
      obtain ⟨A,a,eq⟩ := used U u
      exact branch_change Q e o b Q _ U (fit A a) eq
    intro enough
    obtain ⟨get,fit,law⟩ := branch_wire_recode w m b hm hb enough _ _ idx room
    refine ⟨get,?_,fun A B a v =>
      law A B ⟨A,a,fun _ _ => Iff.rfl⟩ ⟨B,v,fun _ _ => Iff.rfl⟩⟩
    intro A a
    obtain ⟨U,u,eq⟩ := fit A ⟨A,a,fun _ _ => Iff.rfl⟩
    exact branch_change Q e o b Q U _ u (fun i k => (eq i k).symm)
  refine ⟨?_,fun eq => ⟨d,power,(branch_scale_unique w t two _ _ (threshold d power) r).mpr eq⟩⟩
  rintro ⟨z,count,bound⟩
  exact (branch_scale_unique w t two _ _ (threshold z count) r).mp bound

#print axioms branch_inquiry_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
