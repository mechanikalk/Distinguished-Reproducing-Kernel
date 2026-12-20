import BranchSourceSign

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

/-- When the input is the source itself, a single
    fixed cell can decide presence at exactly one return count.
    The unit chain attains that count at a single axis column. -/
theorem branch_source_height (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
    let cycles := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i A S, SameViews Q S → P i A → P i (fun U => ReadThrough Q S (A U))) →
        (∀ i j A S, rc_count Q e o i → IntrinsicSum Q i e j → SameViews Q S →
          P i A → P j (fun U => tie S (A U))) → P h J
    let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
    let observes := fun d R (J : (X → X → Prop) → X → X → Prop) i j
        (B : ((X → X → Prop) → Prop) → Prop) =>
      ∀ F T, appears d R F T → (J T i j ↔ B F)
    let settles := fun d R (J : (X → X → Prop) → X → X → Prop) i j =>
      ∀ U V, named U → named V → (J U i j ↔ J V i j) → (level d R U ↔ level d R V)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        (∃ j, Contact.A Q e j ∧ observes d R (atStage t n) e j (finds d R)) ∧
        ∀ h, (∃ J i j, cycles h J ∧ settles d R J i j) ↔ SameRow Q h n := by
  intro move stage level finds blank named contact appears tie cycles
  intro atStage observes settles
  intro t n d two power R r
  obtain ⟨j,axis,_,read⟩ := branch_source_axis w ee R r
  refine ⟨⟨j,axis,?_⟩,?_⟩
  · intro F T input
    have law := (read t n d power T).trans
      (branch_source_part w ee d R d R (fun _ a => a) F T input)
    refine law.trans ⟨?_,?_⟩
    · rintro ⟨A,a,_,x⟩
      exact ⟨A,a,x⟩
    rintro ⟨A,a,x⟩
    exact ⟨A,a,a,x⟩
  intro h
  constructor
  · rintro ⟨J,i,k,route,decide⟩
    have law := (branch_source_sign w ee t n d two power R r h J route i k).mp decide
    have hh := (branch_repeat_normal w ee t two h J route).1
    obtain ⟨b,_,size,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hh
    have a := branch_index_level w ee t n d two power R r
    obtain ⟨hd,nz,_⟩ := branch_count w two power
    obtain ⟨I,full,onto,_⟩ := a
    obtain ⟨A,idx⟩ := full o (rc_null am_refl) ((roc_gap w (rc_null am_refl) hd).mpr
      ⟨d,hd,nz,((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1⟩)
    have member := (onto A).mpr ⟨o,idx⟩
    rcases branch_source_probe w ee t h b two size J route i k with no|⟨S,s,part⟩
    · have u : named A := .inl (branch_last Q e o _ _ _ member)
      exact (no A u ((law A u).mpr member)).elim
    have both (U : X → X → Prop) (u : SameViews Q U) :=
      (law U (.inl u)).symm.trans (part U (.inl u))
    have hd' := branch_index_level w ee t n d two power R r
    have hb := (branch_count w two size).1
    have hb' := branch_index_level w ee t h b two size S s
    rcases ro_total w (rc_self w hh) (rc_self w (rpow_count power)) with eq|lt|gt
    · exact eq
    · exact (branch_size_mono w d b hd hb _ _ hd' hb'
        (fun V v => (both V (branch_last Q e o _ _ _ v)).mp v)
        ((branch_depth_order w t h b n d two size power).mp lt)).elim
    exact (branch_size_mono w b d hb hd _ _ hb' hd'
      (fun V v => (both V (branch_last Q e o _ _ _ v)).mpr v)
      ((branch_depth_order w t n d h b two power size).mp gt)).elim
  intro same
  have size := rpow_move w power am_refl (am_rev same) am_refl
  obtain ⟨_,J,route,law⟩ := branch_source_normal w ee t h d two size
  exact ⟨J,e,j,route,(branch_source_sign w ee t n d two power R r h J route e j).mpr
    (fun U u => (law U u e j).trans (read t h d size U))⟩

#print axioms branch_source_height
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
