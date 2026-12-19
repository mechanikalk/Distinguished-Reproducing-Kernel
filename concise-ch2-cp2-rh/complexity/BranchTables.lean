import BranchFeedback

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

/-- A live positive-depth power cannot come from the blank row. Every
    scale in the count therefore has a table with the original views. -/
theorem branch_realize (w : rw_marked Q e o f M D P)
    (nz : ¬ SameRow Q d o) (live : ¬ SameRow Q x o)
    (ha : Aligned Q e a) (ax : rpow_at Q e o a d x) :
    ∃ T, SameViews Q T ∧ ∀ i, T e i ↔ Q a i := by
  have la : ¬ SameRow Q a o := by
    intro z
    rcases rpow_cases ax with h|⟨_,_,_,_,prod⟩
    · exact nz h.1
    exact live ((am_zero w prod).mpr (.inl z))
  obtain ⟨H,J,pair,ea⟩ := (ra_axis w ha).resolve_left la
  obtain ⟨T,r,map,_⟩ := views_table w.1 (repeat_paired.mpr pair)
  exact ⟨T,r,map e a ea⟩

/-- Carry the count to whole tables, with no choice of representatives
    for either the indices or the terminal tables. -/
theorem branch_tables (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (power : rpow_at Q e o t n d)
    (axis : Contact.A Q e x) (live : ¬ Origin Q x) :
    let stage := fun d x (T : X → X → Prop) =>
      SameViews Q T ∧ ∃ a, (∀ i, T e i ↔ Q a i) ∧ rpow_at Q e o a d x
    ∃ I : X → (X → X → Prop) → Prop,
      (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ T, I i T) ∧
      (∀ T, stage d x T ↔ ∃ i, I i T) ∧
      ∀ i T, I i T → rc_count Q e o i ∧ ro_less Q e o i d ∧
        ∀ j U, I j U → (SameRow Q i j ↔ ∀ s t, T s t ↔ U s t) := by
  intro stage
  have nz : ¬ SameRow Q x o := fun h => live ((am_is_zero w).mpr h)
  obtain ⟨_,nd,all⟩ := branch_count w two power
  obtain ⟨R,full,onto,faithful⟩ := all x (frame_direction.mp axis) nz
  let I := fun i (T : X → X → Prop) => SameViews Q T ∧ ∃ a, R i a ∧ ∀ s, T e s ↔ Q a s
  refine ⟨I,?_,?_,?_⟩
  · intro i hi lt
    obtain ⟨a,h⟩ := full i hi lt
    obtain ⟨ha,ax⟩ := (onto a).mpr ⟨i,h⟩
    obtain ⟨T,r,ea⟩ := branch_realize w nd nz ha ax
    exact ⟨T,r,a,h,ea⟩
  · intro T
    constructor
    · rintro ⟨r,a,ea,ax⟩
      have ha := ad_axis w (am_of (e:=e) (o:=o) (repeat_paired.mp (views_paired w.1 r)) ea ea)
      obtain ⟨i,h⟩ := (onto a).mp ⟨ha,ax⟩
      exact ⟨i,r,a,h,ea⟩
    rintro ⟨i,r,a,h,ea⟩
    exact ⟨r,a,ea,((onto a).mpr ⟨i,h⟩).2⟩
  rintro i T ⟨r,a,h,ea⟩
  obtain ⟨hi,lt,eq⟩ := faithful i a h
  refine ⟨hi,lt,?_⟩
  rintro j U ⟨s,b,k,eb⟩
  exact (eq j b k).trans (branch_same_scale w r s ea eb).symm

/-- Comparison with the unit gives the precise self-contact test at
    every depth, on and off the unit diagonal. -/
theorem branch_self (w : rw_marked Q e o f M D P) (ee : Q e e)
    (two : IntrinsicSum Q e e t) (power : rpow_at Q e o t n d)
    (ha : Aligned Q e a) (ax : rpow_at Q e o a d x) : Q a a ↔ Q x x := by
  have unit : rpow_at Q e o e d e :=
    rc_induct (rpow_count ax) (fun i => rpow_at Q e o e i e)
      (fun _ z => rpow_null am_unit z am_refl)
      (fun _ _ _ prev step => rpow_succ prev step am_one_left)
  obtain ⟨p,hp,_⟩ := ap_total w a a
  obtain ⟨u,hu,_⟩ := ap_total w x x
  have he := (branch_entry w ee e e).mp ee
  have diag := branch_diagonal w two power a e x e p e u e ha am_unit ax unit hp he hu he
  exact ⟨fun h => (branch_entry w ee _ _).mpr (ap_compat w hu am_refl am_refl
      (diag.mp (ap_unique w hp ((branch_entry w ee _ _).mp h)))),
    fun h => (branch_entry w ee _ _).mpr (ap_compat w hp am_refl am_refl
      (diag.mpr (ap_unique w hu ((branch_entry w ee _ _).mp h))))⟩

#print axioms branch_realize
#print axioms branch_tables
#print axioms branch_self
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
