import BranchDifferent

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

/-- The recovered counts below the doubled unit have precisely the
    two rows of the origin and the unit. -/
theorem branch_binary (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e t) :
    ¬ SameRow Q e o ∧ ∀ b,
      (rc_count Q e o b ∧ ro_less Q e o b t) ↔ SameRow Q b o ∨ SameRow Q b e := by
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  have ot := (ro_pos_iff w).mp
    (show ro_positive Q e o t from ⟨ro_add w (ro_unit w).1 (ro_unit w).1 two,roc_live w he two⟩)
  refine ⟨am_one_live w,?_⟩
  intro b
  constructor
  · rintro ⟨hb,lt⟩
    rcases branch_cut w he two hb lt with low|⟨j,hj,je,ej⟩
    · exact .inl (branch_first w hb low)
    exact .inr (am_rev ((rc_add_zero w (branch_first w hj je)).mp ej))
  rintro (bo|be)
  · exact ⟨rc_null bo,ro_lt_rows w ot (am_rev bo) am_refl⟩
  exact ⟨branch_count_row w he (am_rev be),ro_lt_rows w (roc_next w two) (am_rev be) am_refl⟩

/-- At zero remaining depth there is just one table up to agreement.
    At every depth the terminal table determines its ancestor. -/
theorem branch_leaf (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    (∀ R, SameViews Q R → ∀ T, level e R T ↔ equal R T) ∧
    ∀ d R S T U, level d R T → level d S U → equal T U → equal R S := by
  intro equal move stage level
  constructor
  · intro R r T
    constructor
    · rintro ⟨_,x,ex,s,a,ea,ax⟩
      have ha := (branch_action w ee s ea).1
      exact (branch_same_scale w r s ex ea).mpr (rpow_unique w ax (rpow_one w ha))
    intro eq
    obtain ⟨x,ex,_⟩ := branch_scale w r
    exact ⟨r,x,ex,views_congr r eq,x,fun j => (eq e j).symm.trans (ex j),
      rpow_one w (branch_action w ee r ex).1⟩
  intro d R S T U
  rintro ⟨r,x,ex,h,a,ea,ax⟩ ⟨s,y,ey,k,b,eb,by'⟩ eq
  have ab := (branch_same_scale w h k ea eb).mp eq
  exact (branch_same_scale w r s ex ey).mpr (rpow_congr w ax by' ab am_refl)

/-- Decompose from the first return toward the leaves. This is the
    opposite end from the terminal square in branch_feedback. -/
theorem branch_front (w : rw_marked Q e o f M D P) (ee : Q e e)
    (hd : rc_count Q e o d) (dd : IntrinsicSum Q d d m) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    ∀ R, SameViews Q R → ∀ T,
      level m R T ↔ ∃ S, root R S ∧ level d S T := by
  intro equal move stage level root R r T
  constructor
  · rintro ⟨_,x,ex,s,a,ea,ax⟩
    obtain ⟨b,hb,pw,_⟩ := rpow_total w (branch_action w ee s ea).1 hd
    have bb := (rpow_add_iff w pw pw dd).mp ax
    have nz : ¬ SameRow Q b o :=
      fun z => (branch_action w ee r ex).2.1 ((am_zero w bb).mpr (.inl z))
    obtain ⟨H,J,pair,unit⟩ := (ra_axis w hb).resolve_left nz
    obtain ⟨S,h,map,_⟩ := views_table w.1 (repeat_paired.mpr pair)
    have eb := map e b unit
    exact ⟨S,⟨h,(branch_root_scale w ee r ex h eb).mpr bb⟩,h,b,eb,s,a,ea,pw⟩
  rintro ⟨S,rt,_,b,eb,s,a,ea,pw⟩
  obtain ⟨x,ex,_⟩ := branch_scale w r
  have bb := (branch_root_scale w ee r ex rt.1 eb).mp rt.2
  exact ⟨r,x,ex,s,a,ea,rpow_add w pw pw dd bb⟩

#print axioms branch_binary
#print axioms branch_leaf
#print axioms branch_front
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
